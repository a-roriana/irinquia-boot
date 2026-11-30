//! Safe cross-function tail-call optimisation.
//!
//! A call in tail position must reuse the caller's frame instead of growing
//! the stack, so unbounded self- and mutual recursion runs in constant space:
//! every program here recurses a million deep and has to finish under an 8 MB
//! stack (`ulimit -s 8192`), the limit a fresh shell starts with.
//!
//! The calls that must *not* become tail calls are the ones whose caller frame
//! the runtime can jump back into.  A `call/alg` perform site and a `with-alg`
//! both own a `_setjmp` context plus the continuation-context record it is
//! taken on; dismantling that frame would leave `irq_resume` / `irq_escape`
//! longjmp-ing into a dead stack.  Stage 1 therefore marks tail calls only in
//! functions free of both, which the IR assertions pin down.

#![cfg(feature = "native")]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use irinquia_boot::{
    driver::{Options, compile_file},
    runtime,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Run {
    stdout: String,
    stderr: String,
    status: i32,
}

fn scratch(name: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("irq-tco-{}-{id}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

/// Run `exe` under a fixed 8 MB stack.  `ulimit` only lives in a shell, so the
/// program is `exec`-ed from one; exit 99 means the limit itself was refused.
fn run_small_stack(exe: &Path, args: &[&str]) -> Run {
    let output = Command::new("sh")
        .arg("-c")
        .arg("ulimit -s 8192 2>/dev/null || exit 99; exec \"$0\" \"$@\"")
        .arg(exe)
        .args(args)
        .output()
        .unwrap_or_else(|err| panic!("cannot run {exe:?}: {err}"));
    Run {
        stdout: String::from_utf8_lossy(&output.stdout).to_string(),
        stderr: String::from_utf8_lossy(&output.stderr).to_string(),
        status: output.status.code().unwrap_or(-1),
    }
}

/// Compile `source` (written as `name.irq` in a fresh dir) with Stage 0 and
/// run it under the small stack.
fn stage0_runs(name: &str, source: &str) -> Run {
    let dir = scratch(name);
    let src = dir.join("program.irq");
    fs::write(&src, source).expect("write source");
    let exe = dir.join("program");
    compile_file(&src, &exe, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed on {name}: {err}"));
    let run = run_small_stack(&exe, &[]);
    let _ = fs::remove_dir_all(&dir);
    run
}

/// Stage 0 compiling `selfhost/main.irq`: the `selfhost` binary the Stage 1
/// tests drive.
fn build_stage1(dir: &Path) -> PathBuf {
    let entry = repo_root().join("selfhost/main.irq");
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed to build stage1: {err}"));
    stage1
}

/// `selfhost --build`: emit an object, link it against the C runtime (plus the
/// LLVM-C shim the self-hosted compiler itself needs) and leave an executable.
fn stage1_build(stage1: &Path, dir: &Path, name: &str, source: &str) -> PathBuf {
    let runtime_obj = runtime::build_runtime(dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let src = dir.join(format!("{name}.irq"));
    fs::write(&src, source).expect("write source");
    let exe = dir.join(name);
    let output = Command::new(stage1)
        .arg(&src)
        .arg("--build")
        .arg("-o")
        .arg(&exe)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .env("IRQ_LD_EXTRA", extra.join(" "))
        .output()
        .expect("run selfhost --build");
    assert!(
        output.status.success(),
        "stage1 --build {name} failed: stderr={} stdout={}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    exe
}

/// Stage 1's `--emit-llvm` for `source` (written as `name.irq` in `dir`).
fn stage1_emit_ir(stage1: &Path, dir: &Path, name: &str, source: &str) -> String {
    let src = dir.join(format!("{name}.irq"));
    fs::write(&src, source).expect("write source");
    let output = Command::new(stage1)
        .arg(&src)
        .arg("--emit-llvm")
        .output()
        .expect("run selfhost --emit-llvm");
    assert!(
        output.status.success(),
        "stage1 --emit-llvm {name} failed: stderr={} stdout={}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8_lossy(&output.stdout).to_string()
}

/// The top-level `define`d functions of an LLVM module, each as its text from
/// its `define` line to the closing brace.
fn functions(ir: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut current: Option<String> = None;
    for line in ir.lines() {
        if line.starts_with("define ") {
            if let Some(done) = current.take() {
                out.push(done);
            }
            current = Some(line.to_string());
        } else if let Some(body) = current.as_mut() {
            body.push('\n');
            body.push_str(line);
        }
    }
    if let Some(done) = current {
        out.push(done);
    }
    out
}

/// One million tail-recursive calls, each returning `n` unchanged at 0.
const COUNTDOWN: &str = r#"
(define [(countdown [n Int]) Int]
  (if (= n 0) 0 (countdown (- n 1))))

(define [(main) Int]
  (begin
    (println (int->str (countdown 1000000)))
    (exit 0)))
"#;

/// One million mutually recursive tail calls across two top-level defines.
const MUTUAL: &str = r#"
(define [(even? [n Int]) Bool]
  (if (= n 0) #t (odd? (- n 1))))

(define [(odd? [n Int]) Bool]
  (if (= n 0) #f (even? (- n 1))))

(define [(main) Int]
  (begin
    (println (if (even? 1000000) "even" "odd"))
    (println (if (odd? 999999) "odd" "even"))
    (exit 0)))
"#;

/// The `call/alg` / `with-alg` program: it owns `_setjmp` frames, so none of
/// its calls may be marked as tail calls.
const EFFECTS: &str = include_str!("programs/effects.irq");

#[test]
fn stage0_tail_recursion_runs_on_a_small_stack() {
    let run = stage0_runs("stage0-countdown", COUNTDOWN);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "0\n", "stderr: {}", run.stderr);

    let run = stage0_runs("stage0-mutual", MUTUAL);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "even\nodd\n", "stderr: {}", run.stderr);
}

#[test]
fn stage1_tail_recursion_runs_on_a_small_stack() {
    let dir = scratch("stage1");
    let stage1 = build_stage1(&dir);

    let exe = stage1_build(&stage1, &dir, "countdown", COUNTDOWN);
    let run = run_small_stack(&exe, &[]);
    assert_eq!(run.status, 0, "stage1-countdown under 8 MB: {}", run.stderr);
    assert_eq!(run.stdout, "0\n", "stderr: {}", run.stderr);

    let exe = stage1_build(&stage1, &dir, "mutual", MUTUAL);
    let run = run_small_stack(&exe, &[]);
    assert_eq!(run.status, 0, "stage1-mutual under 8 MB: {}", run.stderr);
    assert_eq!(run.stdout, "even\nodd\n", "stderr: {}", run.stderr);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage1_marks_tail_calls_only_outside_setjmp_frames() {
    let dir = scratch("stage1-ir");
    let stage1 = build_stage1(&dir);

    // A tail call is what makes the million-deep countdown fit: it must be
    // marked as such in the emitted module.
    let ir = stage1_emit_ir(&stage1, &dir, "countdown", COUNTDOWN);
    assert!(
        functions(&ir)
            .iter()
            .any(|f| f.contains("define i64 @countdown") && f.contains("tail call i64 @countdown")),
        "countdown's recursive call is not a tail call:\n{ir}"
    );

    // ... but never inside a frame the effect runtime jumps back into: the
    // `call/alg` perform site and the `with-alg` both `_setjmp` on a context
    // record of their own frame.
    let ir = stage1_emit_ir(&stage1, &dir, "effects", EFFECTS);
    let effects_fns = functions(&ir);
    let setjmp_frames: Vec<&String> = effects_fns.iter().filter(|f| f.contains("_setjmp")).collect();
    assert!(
        !setjmp_frames.is_empty(),
        "no perform site in the effects module:\n{ir}"
    );
    for frame in setjmp_frames {
        assert!(
            !frame.contains("tail call"),
            "a `_setjmp` frame was tail-optimised:\n{frame}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
