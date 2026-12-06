//! End-to-end tests for the self-hosted compiler (`selfhost/`) driving LLVM-C
//! through `runtime/irq_llvm.c`.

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

/// Recursively copy `src` into `dst` (directories included).
fn copy_tree(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap_or_else(|err| panic!("create {}: {err}", dst.display()));
    for entry in fs::read_dir(src).unwrap_or_else(|err| panic!("read {}: {err}", src.display())) {
        let entry = entry.expect("dir entry");
        let to = dst.join(entry.file_name());
        if entry.file_type().expect("file type").is_dir() {
            copy_tree(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), &to)
                .unwrap_or_else(|err| panic!("copy {}: {err}", entry.path().display()));
        }
    }
}

/// The bootstrap tests that build a whole selfhost tree (`stage2`, and `stage3`
/// for the self-hosting one) are the memory peaks of this file.  They take this
/// lock so they never run at the same time; one more concurrent bootstrap
/// build can otherwise push a no-swap host into the OOM killer.
fn heavy_bootstrap_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn scratch(name: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("irq-selfhost-{}-{id}-{name}", std::process::id()))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

#[test]
fn selfhost_roundtrip_and_llvm_c_codegen_match_stage0() {
    let dir = scratch("e2e");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    // 1. Compile `compiler.irq` with Stage 0 (`irq` + LLVM-C shim).
    let selfhost_entry = repo_root().join("compiler.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile compiler.irq: {err}"));

    // 2. Verify `--roundtrip` on `compiler.irq`.
    let rt = Command::new(&selfhost_bin)
        .arg(&selfhost_entry)
        .arg("--roundtrip")
        .output()
        .expect("run selfhost --roundtrip");
    assert!(
        rt.status.success(),
        "roundtrip failed (status {:?}): stdout={} stderr={}",
        rt.status.code(),
        String::from_utf8_lossy(&rt.stdout),
        String::from_utf8_lossy(&rt.stderr)
    );
    assert!(
        String::from_utf8_lossy(&rt.stdout).contains("roundtrip ok:"),
        "unexpected roundtrip stdout: {}",
        String::from_utf8_lossy(&rt.stdout)
    );

    // 2b. A `[...]`-only source round-trips as well: the arena keeps the
    //     delimiter pair it read so that the printer writes it back unchanged
    //     (`print-node`), while nothing else in the compiler looks at the shape.
    let bracket_src = dir.join("bracket_only.irq");
    fs::write(
        &bracket_src,
        r#"
[define answer #:of Int 42]
[define [(main) Int]
  [begin
    [println [int->str answer]]
    [exit 0]]]
"#,
    )
    .expect("write bracket-only source");

    let rt_bracket = Command::new(&selfhost_bin)
        .arg(&bracket_src)
        .arg("--roundtrip")
        .output()
        .expect("run selfhost --roundtrip on a bracket-only file");
    assert!(
        rt_bracket.status.success(),
        "bracket roundtrip failed (status {:?}): stdout={}",
        rt_bracket.status.code(),
        String::from_utf8_lossy(&rt_bracket.stdout)
    );
    assert!(
        String::from_utf8_lossy(&rt_bracket.stdout).contains("roundtrip ok:"),
        "unexpected bracket roundtrip stdout: {}",
        String::from_utf8_lossy(&rt_bracket.stdout)
    );

    let parsed = Command::new(&selfhost_bin)
        .arg(&bracket_src)
        .arg("--parse")
        .output()
        .expect("run selfhost --parse on a bracket-only file");
    assert!(parsed.status.success(), "selfhost --parse failed");
    let parsed_text = String::from_utf8_lossy(&parsed.stdout);
    assert!(
        parsed_text.contains("[define") && !parsed_text.contains("(define"),
        "the printer must keep `[...]` for a bracket-only source:\n{parsed_text}"
    );

    // 2c. An unbalanced or mismatched delimiter is a syntax error on the
    //     self-hosted side too.  `selfhost/sexp.irq` stays total (it recovers so
    //     that every problem is reported at once) but records diagnostics, and
    //     the driver aborts before elaborating -- exactly like Stage 0.
    let bad_cases = [
        ("mismatch-open", "(define (main) Int (exit 0]\n", "mismatched delimiter: expected ')'"),
        // A `)` that tries to close a `[...]` list: the bracket list expects `]`.
        ("mismatch-close", "[define (main) Int 0)\n", "mismatched delimiter: expected ']'"),
        ("unclosed", "(define (main) Int (exit 0)\n", "unclosed delimiter"),
        ("stray-closer", ")\n", "unexpected closing delimiter"),
    ];
    for (name, bad_source, needle) in bad_cases {
        let bad = dir.join(format!("bad-{name}.irq"));
        fs::write(&bad, bad_source).expect("write bad source");
        let out = Command::new(&selfhost_bin)
            .arg(&bad)
            .arg("--check")
            .output()
            .unwrap_or_else(|err| panic!("run selfhost --check on {name}: {err}"));
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(1), "{name}: expected exit 1, stdout={text}");
        assert!(text.contains(needle), "{name}: expected {needle:?}, got: {text}");
    }

    // 2d. `#:of` in a parameter list is diagnosed by the self-hosted elaborator
    //     too; it is never read as the parameter's type.
    let bad_of = dir.join("bad-of-param.irq");
    fs::write(&bad_of, "(define [(f [x #:of Int]) Int] x)\n(define [(main) Int] (f 1))\n")
        .expect("write #:of source");
    let out_of = Command::new(&selfhost_bin)
        .arg(&bad_of)
        .arg("--check")
        .output()
        .expect("run selfhost --check on a #:of parameter");
    let text_of = String::from_utf8_lossy(&out_of.stdout);
    assert_eq!(out_of.status.code(), Some(1), "expected exit 1, stdout={text_of}");
    assert!(
        text_of.contains("not a parameter annotation"),
        "expected the `#:of` parameter diagnostic, got: {text_of}"
    );

    // 3. Verify `--emit-llvm` on `tests/programs/hello.irq` (runs LLVMVerifyModule!).
    let hello_src = repo_root().join("tests/programs/hello.irq");
    let ir_out = Command::new(&selfhost_bin)
        .arg(&hello_src)
        .arg("--emit-llvm")
        .output()
        .expect("run selfhost --emit-llvm");
    assert!(
        ir_out.status.success(),
        "selfhost --emit-llvm failed: stderr={}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_text = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_text.contains("define i64 @irq_root_entry()"),
        "missing @irq_root_entry in IR:\n{ir_text}"
    );
    assert!(ir_text.contains("define ptr @greet(i64"), "missing @greet in IR:\n{ir_text}");

    // 4. Emit native `.o` via LLVM-C (`LLVMTargetMachineEmitToFile`), link with
    //    `runtime/irq_runtime.c`, execute, and compare against Stage 0 output.
    let hello_obj = dir.join("hello.o");
    let emit_obj = Command::new(&selfhost_bin)
        .arg(&hello_src)
        .arg("--emit-obj")
        .arg("-o")
        .arg(&hello_obj)
        .output()
        .expect("run selfhost --emit-obj");
    assert!(
        emit_obj.status.success(),
        "selfhost --emit-obj failed: stderr={}",
        String::from_utf8_lossy(&emit_obj.stderr)
    );

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let hello_bin = dir.join("hello");
    runtime::link_executable(&hello_obj, &runtime_obj, &hello_bin)
        .expect("link selfhost hello.o with runtime");

    let run = Command::new(&hello_bin).output().expect("run selfhost hello");
    assert_eq!(
        run.status.code(),
        Some(0),
        "hello exited with {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "hello, n=41\ndone\n");

    // 5. Compile and run classic recursive `fib`, `fac`, and `let loop`
    //    via both Stage 0 (`irq`) and Stage 1 (`selfhost`), verifying identical output.
    let bench_src = dir.join("fib_fac_loop.irq");
    fs::write(
        &bench_src,
        r#"
(define [(fib-rec [n Int]) Int]
  (if (<= n 1) n (+ (fib-rec (- n 1)) (fib-rec (- n 2)))))

(define [(fac-rec [n Int]) Int]
  (if (<= n 1) 1 (* n (fac-rec (- n 1)))))

(define [(fib-loop [n Int]) Int]
  (let loop ((i #:of Int 0) (a #:of Int 0) (b #:of Int 1))
    (if (= i n) a (loop (+ i 1) b (+ a b)))))

(define [(fac-loop [n Int]) Int]
  (let loop ((i #:of Int n) (acc #:of Int 1))
    (if (<= i 1) acc (loop (- i 1) (* acc i)))))

(define [(main) Int]
  (begin
    (println (int->str (fib-rec 10)))
    (println (int->str (fib-loop 10)))
    (println (int->str (fac-rec 10)))
    (println (int->str (fac-loop 10)))
    (exit 0)))
"#,
    )
    .expect("write bench source");

    let stage0_bench = dir.join("bench_stage0");
    compile_file(&bench_src, &stage0_bench, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed on fib_fac_loop: {err}"));
    let out0 = Command::new(&stage0_bench).output().expect("run stage0 bench");
    assert_eq!(out0.status.code(), Some(0));

    let bench_obj = dir.join("bench.o");
    let emit_bench = Command::new(&selfhost_bin)
        .arg(&bench_src)
        .arg("--emit-obj")
        .arg("-o")
        .arg(&bench_obj)
        .output()
        .expect("run selfhost --emit-obj on bench");
    assert!(
        emit_bench.status.success(),
        "selfhost --emit-obj failed on bench: stderr={}",
        String::from_utf8_lossy(&emit_bench.stderr)
    );
    let stage1_bench = dir.join("bench_stage1");
    runtime::link_executable(&bench_obj, &runtime_obj, &stage1_bench)
        .expect("link selfhost bench.o");
    let out1 = Command::new(&stage1_bench).output().expect("run stage1 bench");
    assert_eq!(out1.status.code(), Some(0));

    let expected = "55\n55\n3628800\n3628800\n";
    assert_eq!(String::from_utf8_lossy(&out0.stdout), expected);
    assert_eq!(String::from_utf8_lossy(&out1.stdout), expected);

    let _ = fs::remove_dir_all(&dir);
}

/// Stage-2 bootstrap: the Stage-1 `selfhost` binary compiles the whole
/// `selfhost/` tree (lex + sexp + codegen + main) into a working Stage-2
/// binary, which must compile and run real programs exactly like Stage 0.
#[test]
fn selfhost_stage2_compiles_itself_and_runs_real_programs() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("stage2");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    // Link inputs for anything the self-hosted compiler produces: the C
    // runtime, the LLVM-C shim and LLVM's own link flags.
    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (Rust `irq`) -> Stage 1 (selfhost) -> Stage 2 (selfhost).
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);
    let stage3 = dir.join("stage3");
    build(&stage2, &entry, &stage3);

    // Stage 2 must accept the entire self-hosted compiler on its own.
    for compiler in [&stage2, &stage3] {
        let check = Command::new(compiler)
            .arg(&entry)
            .arg("--check")
            .output()
            .expect("run selfhost --check on compiler.irq");
        assert!(
            check.status.success(),
            "{} --check compiler.irq failed: {}",
            compiler.display(),
            String::from_utf8_lossy(&check.stderr)
        );
        assert!(
            String::from_utf8_lossy(&check.stdout).contains("selfhost: ok"),
            "unexpected --check output: {}",
            String::from_utf8_lossy(&check.stdout)
        );
    }

    // Codegen fixpoint: all three stages emit byte-identical IR, for the
    // self-hosted compiler itself and for ordinary programs.
    let emit = |compiler: &Path, source: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--emit-llvm")
            .output()
            .expect("run selfhost --emit-llvm");
        assert!(
            output.status.success(),
            "{} --emit-llvm {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    };
    for source in [
        entry.clone(),
        root.join("tests/programs/hello.irq"),
        root.join("tests/programs/shapes.irq"),
    ] {
        let ir1 = emit(&stage1, &source);
        let ir2 = emit(&stage2, &source);
        let ir3 = emit(&stage3, &source);
        assert_eq!(ir1, ir2, "stage1/stage2 disagree on {}", source.display());
        assert_eq!(ir2, ir3, "stage2/stage3 disagree on {}", source.display());
    }

    // Real programs compiled by Stage 0 and by Stage 2 must behave identically.
    // `delims_{paren,bracket}.irq` are the same program in the two delimiter
    // styles; their outputs are compared against each other below, which is what
    // makes `()`/`[]` interchangeability an end-to-end property.
    let cases = [
        ("tests/programs/hello.irq", ""),
        ("tests/programs/shapes.irq", ""),
        ("tests/programs/calculator.irq", ""),
        ("tests/programs/modules/main.irq", ""),
        ("tests/programs/pipeline/main.irq", ""),
        ("tests/programs/delims_paren.irq", ""),
        ("tests/programs/delims_bracket.irq", ""),
    ];
    let mut outputs: Vec<(String, String)> = Vec::new();
    for (index, (relative, _)) in cases.iter().enumerate() {
        let source = root.join(relative);
        let stage0_bin = dir.join(format!("stage0-{index}"));
        compile_file(&source, &stage0_bin, Options::default())
            .unwrap_or_else(|err| panic!("stage0 failed on {relative}: {err}"));
        let stage2_bin = dir.join(format!("stage2-{index}"));
        build(&stage2, &source, &stage2_bin);

        // Real programs may write relative paths (`modules/main.irq` does), so
        // keep each run inside the scratch directory.
        let run0 = Command::new(&stage0_bin).current_dir(&dir).output().expect("run stage0 binary");
        let run2 = Command::new(&stage2_bin).current_dir(&dir).output().expect("run stage2 binary");
        assert_eq!(
            run0.status.code(),
            run2.status.code(),
            "{relative}: exit status differs (stage0 stderr={} stage2 stderr={})",
            String::from_utf8_lossy(&run0.stderr),
            String::from_utf8_lossy(&run2.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run0.stdout),
            String::from_utf8_lossy(&run2.stdout),
            "{relative}: stdout differs between stage0 and the self-hosted stage2"
        );
        assert!(!run0.stdout.is_empty(), "{relative}: program printed nothing");
        outputs.push((relative.to_string(), String::from_utf8_lossy(&run0.stdout).to_string()));
    }

    let output_of = |name: &str| {
        outputs
            .iter()
            .find(|(path, _)| path == name)
            .map(|(_, out)| out.clone())
            .unwrap_or_else(|| panic!("no output recorded for {name}"))
    };
    assert_eq!(
        output_of("tests/programs/delims_paren.irq"),
        output_of("tests/programs/delims_bracket.irq"),
        "the `()` and `[]` spellings of one program must behave identically"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// Stage 2A: single-constructor `define-type` structs with `.` projection,
/// host builtins (`Vec`, `String`, `read-file`/`write-file`, `argc`/`argv`),
/// short-circuiting n-ary `and`/`or`, and `let loop` — compiled by Stage 0
/// (`irq`) and Stage 1 (`selfhost --emit-obj`) must produce identical output.
///
/// The `and`/`or` operands are chosen so eager evaluation would abort:
/// `has-seven?` probes `(vec-at v i)` behind `(< i (vec-len v))`, and
/// `tag-ok?` tails an `or` with `(vec-at v 99)` after an early-true arm.
const STAGE2A_PROGRAM: &str = r#"
(define-type Cell (Cell [tag Int] [name String] [nums (Vec Int)]))

(define [(make-cell [tag Int]) Cell]
  (Cell tag (str-concat "cell-" (int->str tag)) (vec-new)))

(define [(fill! [c Cell] [n Int]) Cell]
  (begin
    (vec-push! (. c nums) n)
    (vec-push! (. c nums) (* n 2))
    (vec-push! (. c nums) (+ n 5))
    (vec-set! (. c nums) 2 (+ (vec-at (. c nums) 2) 1))
    c))

(define [(describe [c Cell]) String]
  (str-concat (str-concat (. c name) ":") (int->str (vec-len (. c nums)))))

(define [(has-seven? [c Cell]) Bool]
  (let loop ((i #:of Int 0))
    (if (and (< i (vec-len (. c nums))) (= (vec-at (. c nums) i) 7))
        #t
        (if (< i (vec-len (. c nums))) (loop (+ i 1)) #f))))

(define [(tag-ok? [c Cell]) Bool]
  (or (>= (. c tag) 900)
      (= (. c tag) 7)
      (< (vec-at (. c nums) 99) 0)))

(define [(sum-nums [c Cell]) Int]
  (let loop ((i #:of Int 0) (acc #:of Int 0))
    (if (>= i (vec-len (. c nums)))
        acc
        (loop (+ i 1) (+ acc (vec-at (. c nums) i))))))

(define [(file-roundtrip [text String]) String]
  (begin
    (if (write-file "stage2a-out.txt" text) 0 (exit 1))
    (read-file "stage2a-out.txt")))

(define [(main) Int]
  (begin
    (println (describe (fill! (make-cell 7) 7)))
    (println (if (has-seven? (fill! (make-cell 7) 7)) "seven" "missing"))
    (println (if (has-seven? (fill! (make-cell 1) 10)) "seven" "missing"))
    (println (if (tag-ok? (fill! (make-cell 7) 7)) "tag-ok" "tag-bad"))
    (println (str-concat "sum=" (int->str (sum-nums (fill! (make-cell 3) 4)))))
    (println (if (str= (str-sub "cell-7" 5 1) "7") "sub-ok" "sub-bad"))
    (println (if (str-has? "cell-7" "ll-7") "has-ok" "has-bad"))
    (println (file-roundtrip (str-concat "rt-" (int->str (argc)))))
    (println (if (> (str-len (argv 0)) 0) "argv-ok" "argv-bad"))
    (exit 0)))
"#;

const STAGE2A_EXPECTED: &str =
    "cell-7:3\nseven\nmissing\ntag-ok\nsum=22\nsub-ok\nhas-ok\nrt-1\nargv-ok\n";

#[test]
fn stage2a_structs_builtins_and_short_circuit_match_stage0() {
    let dir = scratch("stage2a");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    // The program writes `stage2a-out.txt` relative to its cwd; run both
    // stages inside the scratch directory so cleanup is automatic.
    let prog = dir.join("stage2a.irq");
    fs::write(&prog, STAGE2A_PROGRAM).expect("write stage2a source");

    // --- Stage 0 (`irq`) reference run -----------------------------------
    let s0_bin = dir.join("stage2a-s0");
    compile_file(&prog, &s0_bin, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed to compile stage2a: {err}"));
    let out0 = Command::new(&s0_bin).current_dir(&dir).output().expect("run stage0 stage2a");
    assert_eq!(
        out0.status.code(),
        Some(0),
        "stage0 exited {:?}, stderr={}",
        out0.status.code(),
        String::from_utf8_lossy(&out0.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out0.stdout), STAGE2A_EXPECTED);

    // --- Stage 1 (`selfhost`) ---------------------------------------------
    let selfhost_entry = repo_root().join("compiler.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile compiler.irq: {err}"));

    // `--emit-llvm` runs LLVMVerifyModule: exit 0 proves the module (with
    // records, coercions and n-ary boolean control flow) verifies.
    let ir = Command::new(&selfhost_bin)
        .current_dir(&dir)
        .arg(&prog)
        .arg("--emit-llvm")
        .output()
        .expect("run selfhost --emit-llvm");
    assert!(
        ir.status.success(),
        "selfhost --emit-llvm failed: stderr={}",
        String::from_utf8_lossy(&ir.stderr)
    );
    let ir_text = String::from_utf8_lossy(&ir.stdout);
    assert!(
        ir_text.contains("call i64 @irq_record_new("),
        "missing record allocation call in IR:\n{ir_text}"
    );
    assert!(
        ir_text.contains("call i64 @irq_record_get("),
        "missing record field projection call in IR:\n{ir_text}"
    );

    // Native object, linked with the C runtime, must match Stage 0 exactly.
    let obj = dir.join("stage2a-s1.o");
    let emit = Command::new(&selfhost_bin)
        .current_dir(&dir)
        .arg(&prog)
        .arg("--emit-obj")
        .arg("-o")
        .arg(&obj)
        .output()
        .expect("run selfhost --emit-obj");
    assert!(
        emit.status.success(),
        "selfhost --emit-obj failed: stderr={}",
        String::from_utf8_lossy(&emit.stderr)
    );

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let s1_bin = dir.join("stage2a-s1");
    runtime::link_executable(&obj, &runtime_obj, &s1_bin).expect("link stage2a-s1.o with runtime");

    let out1 = Command::new(&s1_bin).current_dir(&dir).output().expect("run stage1 stage2a");
    assert_eq!(
        out1.status.code(),
        Some(0),
        "stage1 exited {:?}, stderr={}",
        out1.status.code(),
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out1.stdout),
        STAGE2A_EXPECTED,
        "stage1 stdout diverged from stage0"
    );
    assert_eq!(
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out0.stdout),
        "stage0 and stage1 stdout differ"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// `selfhost --check` must run the real elaborator: a program with a type
/// error exits non-zero, prints a diagnostic, and never reports `selfhost: ok`.
#[test]
fn selfhost_check_rejects_ill_typed_program() {
    let dir = scratch("illtyped");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    let bad = dir.join("ill-typed.irq");
    fs::write(
        &bad,
        r#"
(define [(main) Int]
  (begin
    (println (+ 1 "not-an-int"))
    (exit 0)))
"#,
    )
    .expect("write ill-typed source");

    let selfhost_entry = repo_root().join("compiler.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile compiler.irq: {err}"));

    let check = Command::new(&selfhost_bin)
        .current_dir(&dir)
        .arg(&bad)
        .arg("--check")
        .output()
        .expect("run selfhost --check on an ill-typed program");

    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        !check.status.success(),
        "--check accepted an ill-typed program (status {:?}); stdout:\n{stdout}",
        check.status.code()
    );
    assert!(
        stdout.contains("error:"),
        "--check printed no diagnostic for the type error; stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("ill-typed.irq"),
        "--check diagnostic does not name the file; stdout:\n{stdout}"
    );
    assert!(
        !stdout.contains("selfhost: ok"),
        "--check reported ok for an ill-typed program; stdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// `selfhost --check` must reject every disagreement the elaborator used to
/// swallow silently: `if`/`cond`/`elim` branches whose concrete types differ
/// (they are unified instead of keeping the first branch, `Bot` aside), and
/// calls / constructor applications with too few *or* too many arguments
/// (both directions are checked before codegen ever runs).
#[test]
fn selfhost_check_rejects_branch_and_arity_errors() {
    let dir = scratch("diagnostics");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    let selfhost_entry = repo_root().join("compiler.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile compiler.irq: {err}"));

    // (case, source, expected fragment of the diagnostic)
    let cases: [(&str, &str, &str); 7] = [
        (
            "if-branch",
            r#"
(define [(main) Int]
  (begin
    (if #t 1 "two")
    (exit 0)))
"#,
            "expected String, found Int",
        ),
        (
            "cond-branch",
            r#"
(define [(main) Int]
  (begin
    (cond (#t 1) (#f "two"))
    (exit 0)))
"#,
            "expected String, found Int",
        ),
        (
            "elim-branch",
            r#"
(define-type Color (Red) (Blue))
(define [(main) Int]
  (begin
    (elim (Red) ((Red) 1) ((Blue) "two"))
    (exit 0)))
"#,
            "expected String, found Int",
        ),
        (
            "call-too-many",
            r#"
(define [(double [x Int]) Int] (* x 2))
(define [(main) Int]
  (begin
    (println (int->str (double 1 2)))
    (exit 0)))
"#,
            "wrong number of arguments: expected 1, got 2",
        ),
        (
            "call-too-few",
            r#"
(define [(add2 [a Int] [b Int]) Int] (+ a b))
(define [(main) Int]
  (begin
    (println (int->str (add2 1)))
    (exit 0)))
"#,
            "wrong number of arguments: expected 2, got 1",
        ),
        (
            "ctor-too-few",
            r#"
(define-type Pair2 (Pair2 [a Int] [b Int]))
(define [(main) Int]
  (begin
    (Pair2 1)
    (exit 0)))
"#,
            "wrong number of arguments: expected 2, got 1",
        ),
        (
            "ctor-too-many",
            r#"
(define-type Pair2 (Pair2 [a Int] [b Int]))
(define [(main) Int]
  (begin
    (Pair2 1 2 3)
    (exit 0)))
"#,
            "wrong number of arguments: expected 2, got 3",
        ),
    ];

    for (name, source, needle) in cases {
        let path = dir.join(format!("{name}.irq"));
        fs::write(&path, source).expect("write case source");
        let check = Command::new(&selfhost_bin)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run selfhost --check");
        let stdout = String::from_utf8_lossy(&check.stdout);
        assert!(
            !check.status.success(),
            "{name}: --check accepted a broken program; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains("error:"),
            "{name}: --check printed no diagnostic; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(&format!("{name}.irq")),
            "{name}: diagnostic does not name the file; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(needle),
            "{name}: expected diagnostic containing {needle:?}; stdout:\n{stdout}"
        );
        assert!(!stdout.contains("selfhost: ok"), "{name}: --check reported ok; stdout:\n{stdout}");
    }

    let _ = fs::remove_dir_all(&dir);
}

/// `gv-find` resolves top-level names **by text**, not by arena node id, so a
/// global function can be passed as a value (it used to report `unbound
/// identifier` for every such reference).
#[test]
fn selfhost_check_accepts_global_function_as_value() {
    let dir = scratch("fn-as-value");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    let prog = dir.join("fn-as-value.irq");
    fs::write(
        &prog,
        r#"
(define [(double [x Int]) Int] (* x 2))
(define [(main) Int]
  (begin
    (let ((g double))
      (println (int->str (g 21))))
    (exit 0)))
"#,
    )
    .expect("write fn-as-value source");

    let selfhost_entry = repo_root().join("compiler.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile compiler.irq: {err}"));

    let check = Command::new(&selfhost_bin)
        .current_dir(&dir)
        .arg(&prog)
        .arg("--check")
        .output()
        .expect("run selfhost --check");

    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "--check rejected a global function used as a value (status {:?}); stdout:\n{stdout}",
        check.status.code()
    );
    assert!(stdout.contains("selfhost: ok"), "unexpected --check output:\n{stdout}");
    assert!(
        !stdout.contains("unbound identifier"),
        "--check still reports the function value as unbound; stdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}
/// SH-3: the fine-grained substructural Core passes of `selfhost/passes.irq`
/// must reject real violations through `stage2 --check` — an unused or twice
/// used `lin` binding, a borrowed (`dep`) binding moved while the borrow is
/// live, a twice transferred 1-shot `Cont`, code after a `Bot` statement, a
/// local `Ref` escaping its region, a use of a value whose region an `end-reg`
/// cut, a `#:no-drop` node that never uses its `k`, and a `call/alg #:start`
/// that misses a primal node.
///
/// The same bootstrap also proves the `pass-drop-insert` rewrite: a `#:mod rel`
/// binding (l1) is transferred to `std:Drop` at scope exit, while a `(drop/auto
/// …)` of an l0 value folds to `Unit`, and `--passes` reports the five read-only
/// checks as one fused traversal.
#[test]
fn selfhost_substructural_passes_reject_violations() {
    let dir = scratch("sh3");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 (selfhost) -> Stage 2 (selfhost).
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // (case, source, fragment of the diagnostic the check must produce)
    let cases: [(&str, &str, &str); 9] = [
        (
            "lin-unused",
            r#"
(define [(main) Int]
  (let ((#:mod lin x 42))
    (exit 0)))
"#,
            "linear binding is never used",
        ),
        (
            "lin-twice",
            r#"
(define [(main) Int]
  (let ((#:mod lin x 42))
    (+ x x)))
"#,
            "linear binding is used more than once",
        ),
        (
            "dep-move",
            r#"
(define [(main) Int]
  (let ((#:mod dep x 41))
    (+ x 1)))
"#,
            "borrowed binding is used while deprived",
        ),
        (
            "cont-twice",
            r#"
(define-sig P
  (primal ready [(go) done])
  (dual done))

(define-alg (P) #:as p-alg
  (node ready
    ((go #:cont k)
      (if #t (continue k #:fin 1) (continue k #:fin 2)))))

(define [(main) Int]
  (with-alg (p-alg)
    (call/alg P #:start (ready 1)
      (node (ready [n Int]) n)))
  (exit 0))
"#,
            "single-shot continuation is transferred more than once",
        ),
        (
            "bot-dead",
            r#"
(define-sig P
  (primal ready [(go) done])
  (dual done))

(define-alg (P) #:as p-alg
  (node ready
    ((go #:cont k)
      (begin
        (continue k #:fin 0)
        42))))

(define [(main) Int]
  (with-alg (p-alg)
    (call/alg P #:start (ready 1)
      (node (ready [n Int]) n)))
  (exit 0))
"#,
            "unreachable code after a Bot expression",
        ),
        (
            "ref-escape",
            r#"
(define [(make) (Ref Int)]
  (let ((p #:of (Ref Int) (.&! 41)))
    p))

(define [(main) Int]
  (get (make)))
"#,
            "a local reference/closure escapes its lexical region",
        ),
        (
            "end-reg-use",
            r#"
(define [(main) Int]
  (let ((p #:of (Ref Int) (.&! 41)))
    (end-reg (min-reg)
      (get p))))
"#,
            "use of a reference/closure from a region cut by end-reg",
        ),
        (
            "no-drop-unused",
            r#"
(define-sig P
  (primal ready [(go) done])
  (dual done))

(define-alg (P) #:as p-alg
  (node ready
    ((go #:cont k #:no-drop)
      0)))

(define [(main) Int]
  (with-alg (p-alg)
    (call/alg P #:start (ready 1)
      (node (ready [n Int]) n)))
  (exit 0))
"#,
            "a #:no-drop node must use its continuation k explicitly",
        ),
        (
            "proto-missing",
            r#"
(define-sig P
  (primal ready [(go [n Int]) mid])
  (primal later [(next [n Int]) mid])
  (dual mid))

(define-alg (P) #:as p-alg
  (node mid ((go [n Int] #:cont k) (continue k #:fin n))))

(define [(main) Int]
  (with-alg (p-alg)
    (call/alg P #:start (ready 1)
      (node (ready [n Int]) n)))
  (exit 0))
"#,
            "call/alg #:start is missing the node of primal state later",
        ),
    ];

    for (name, source, needle) in cases {
        let path = dir.join(format!("{name}.irq"));
        fs::write(&path, source).expect("write case source");
        let check = Command::new(&stage2)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let stdout = String::from_utf8_lossy(&check.stdout);
        assert!(
            !check.status.success(),
            "{name}: --check accepted a substructural violation; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains("error:"),
            "{name}: --check printed no diagnostic; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(&format!("{name}.irq")),
            "{name}: diagnostic does not name the file; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(needle),
            "{name}: expected diagnostic containing {needle:?}; stdout:\n{stdout}"
        );
        assert!(!stdout.contains("selfhost: ok"), "{name}: --check reported ok; stdout:\n{stdout}");
    }

    // `pass-drop-insert`: the `rel` (l1) binding is transferred to `std:Drop`
    // *after* the block's value is computed, and the `(drop/auto 7)` of an l0
    // value folds to `Unit` (so no "drop 7" line ever runs).
    let drop_src = dir.join("drop.irq");
    fs::write(
        &drop_src,
        r#"
(define-sig #:pub #:forall (T) #:lang drop std:Drop
  [(drop [val T]) Unit])

(define-alg (std:Drop Int) #:as int-drop
  (define [(drop [v Int]) Unit]
    (println (str-concat "drop " (int->str v)))))

(define [(main) Int]
  (begin
    (let ((#:mod rel x 42))
      (println (str-concat "keep " (int->str x))))
    (drop/auto 7)
    (println "done")
    (exit 0)))
"#,
    )
    .expect("write drop source");
    let drop_bin = dir.join("drop");
    build(&stage2, &drop_src, &drop_bin);
    let run = Command::new(&drop_bin).current_dir(&dir).output().expect("run drop program");
    assert_eq!(
        run.status.code(),
        Some(0),
        "drop program exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "keep 42\ndrop 42\ndone\n",
        "the cleanup inserted for an l1 binding (and only there) must run"
    );

    // `--passes`: five read-only checks registered as one fused traversal.
    let passes = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&entry)
        .arg("--passes")
        .output()
        .expect("run stage2 --passes");
    let report = String::from_utf8_lossy(&passes.stdout);
    assert!(
        passes.status.success(),
        "--passes failed: {}",
        String::from_utf8_lossy(&passes.stderr)
    );
    assert!(
        report.contains("registered=31") && report.contains("traversals=9"),
        "unexpected fusion report:\n{report}"
    );
    assert!(
        report.contains("check-passes=13") && report.contains("check-traversals=3"),
        "the read-only checks are not fused:\n{report}"
    );
    assert!(
        report.contains(
            "group 0 [check] pass-post-bot-check, pass-usage-check, pass-borrow-cut, \
             pass-region-wf, pass-proto-verify, pass-type-complete"
        ),
        "the substructural checks are not one traversal:\n{report}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// SH-4: the elaborator is aligned with the current surface syntax of
/// `docs/syntax.md` — `#:id` namespaced algebra slots (`(my-id:op ...)` and the
/// explicit `(#:id my-id op ...)` form), anonymous `(alg ...)` values, `#:partial`
/// functor templates with repeatable `#:from` composition, `#:with` signature
/// refinements, `(opaque ...)`/`(sig ...)`/`#:as-type` type forms, downward
/// `#:return` early returns (lowered to join points, with `std:Drop` cleanup of
/// live linear resources), and `BotCoerce` in both branch orders.
#[test]
fn selfhost_sh4_surface_forms_compile_and_run() {
    let dir = scratch("sh4");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 (selfhost) -> Stage 2 (selfhost): every case
    // below is compiled by the *self-hosted* stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // One `(name, source, expected stdout)` case per SH-4 feature group.
    let cases: [(&str, &str, &str); 6] = [
        (
            "id-namespace",
            r#"
(define-sig Counter
  [#:effect (next [step Int]) Int])

;; two algebras over one signature, addressed through their `#:id` keys
(define-alg (Counter) #:as ten-alg #:id ten
  (define #:effect (next [step Int] #:cont k)
    (continue k (* step 10))))

(define-alg (Counter) #:as dbl-alg #:id dbl
  (define #:effect (next [step Int] #:cont k)
    (continue k (* step 2))))

;; `#:ambient` additionally fills the default `(Sig, Type*)` slot
(define-alg (Counter) #:as amb-alg #:id amb #:ambient
  (define #:effect (next [step Int] #:cont k)
    (continue k (+ step 1000))))

(define [(use [which Int] [n Int]) Int]
  (if (= which 0)
      (with-alg (ten-alg) (call/alg (ten:next n) ((v) v)))
      (with-alg (dbl-alg) (call/alg (dbl:next n) ((v) v)))))

(define [(main) Int]
  (begin
    (println (int->str (use 0 3)))
    (println (int->str (use 1 3)))
    ;; the explicit form of the same namespaced call
    (println (int->str (with-alg (ten-alg)
                         (call/alg (#:id ten next 4) ((v) v)))))
    ;; `#:id` + `#:ambient`: reachable through the key and under the plain name
    (println (int->str (with-alg (amb-alg)
                         (call/alg (amb:next 1) ((v) v)))))
    (println (int->str (with-alg (amb-alg)
                         (call/alg (next 2) ((v) v)))))
    (exit 0)))
"#,
            "30\n6\n40\n1001\n1002\n",
        ),
        (
            "anon-alg-partial-from",
            r#"
(define-sig Trace
  [#:effect (trace [msg String]) Unit]
  [#:effect (sink [msg String]) Unit])

(define-alg (Trace) #:as sink-alg
  (define #:effect (sink [msg String] #:cont k)
    (begin (println (str-concat "sink " msg)) (continue k (Unit)))))

(define-alg (Trace) #:as trace-alg
  (define #:effect (trace [msg String] #:cont k)
    (begin (println (str-concat "trace " msg)) (continue k (Unit)))))

;; a `#:partial` template: provides `trace`, takes the rest algebra as its tail
(define-alg #:partial (Trace) #:as trace-base
  (define #:effect (trace [msg String] #:cont k)
    (begin (println (str-concat "partial " msg)) (continue k (Unit)))))

(define [(partial-run) Unit]
  (with-alg (trace-base sink-alg)
    (begin
      (call/alg (trace "a") ((k) (Unit)))
      (call/alg (sink "a") ((k) (Unit))))))

;; an anonymous `(alg ...)` with `#:from`, which installs the named algebra too
(define [(from-run) Unit]
  (with-alg (((alg (Trace)
                (define #:effect (sink [msg String] #:cont k)
                  (begin (println (str-concat "local " msg)) (continue k (Unit))))
                #:from trace-alg)))
    (begin
      (call/alg (trace "b") ((k) (Unit)))
      (call/alg (sink "b") ((k) (Unit))))))

;; an anonymous `(alg ...)` bound by a plain `define` is an algebra value
(define bound-alg
  (alg (Trace)
    (define #:effect (sink [msg String] #:cont k)
      (begin (println (str-concat "bound " msg)) (continue k (Unit))))))

(define [(value-run) Unit]
  (with-alg (bound-alg)
    (call/alg (sink "c") ((k) (Unit)))))

(define [(main) Int]
  (begin
    (partial-run)
    (from-run)
    (value-run)
    (exit 0)))
"#,
            "partial a\nsink a\ntrace b\nlocal b\nbound c\n",
        ),
        (
            "early-return",
            r#"
;; `(define #:return ret ...)`: a downward, non-escaping early return
(define #:return ret [(clamp [n Int]) Int]
  (begin
    (if (< n 0) (ret 0) 0)
    (if (> n 100) (ret 100) 0)
    n))

;; `(begin #:return out ...)` binds its own frame
(define [(sign* [n Int]) Int]
  (begin #:return out
    (if (= n 0) (out 0) 0)
    (if (< n 0) (out (- 0 1)) 1)))

(define [(main) Int]
  (begin
    (println (int->str (clamp -5)))
    (println (int->str (clamp 50)))
    (println (int->str (clamp 500)))
    (println (int->str (sign* (- 0 3))))
    (println (int->str (sign* 0)))
    (println (int->str (sign* 7)))
    (exit 0)))
"#,
            "0\n50\n100\n-1\n0\n1\n",
        ),
        (
            "return-drops-linear",
            r#"
;; SH-8: `std:Drop` is a passive signature, so the instance of the binding's
;; own type is resolved statically at the cleanup site (no handler is installed)
(define-sig #:pub #:forall (T) #:lang drop std:Drop
  [(drop [val T]) Unit])

(define-alg (std:Drop Int) #:as int-drop
  (define [(drop [v Int]) Unit]
    (println (str-concat "drop " (int->str v)))))

;; an early return leaves the frame, so a live `rel` (l1) binding has to be
;; handed to `(std:Drop Int)` on that path as well as on the normal one
(define #:return ret [(report [n Int]) Int]
  (begin
    (let ((#:mod rel x (* n 10)))
      (if (> x 100) (ret x) 0))
    n))

(define [(main) Int]
  (begin
    (println (str-concat "big " (int->str (report 42))))
    (println (str-concat "small " (int->str (report 3))))
    (exit 0)))
"#,
            "drop 420\nbig 420\ndrop 30\nsmall 3\n",
        ),
        (
            "bot-coerce-both-orders",
            r#"
;; `Bot` never constrains the branch join, in either order
(define [(pick-a [c Bool]) Int]
  (if c (abort-process "err") 42))

(define [(pick-b [c Bool]) Int]
  (if c 42 (abort-process "err")))

(define [(main) Int]
  (begin
    (println (int->str (pick-a #f)))
    (println (int->str (pick-b #t)))
    (exit 0)))
"#,
            "42\n42\n",
        ),
        (
            "surface-types",
            r#"
(define-sig #:forall (T) Ord
  [#:type Out Type]
  [(compare [a T] [b T]) Int])

(define-sig Ping
  [#:effect (ping [x Int]) Int])

;; `#:as-type` binds the algebra's singleton type; `#:id` is not required
(define-alg (Ping) #:as ping-alg #:as-type PingWitness
  (define #:effect (ping [x Int] #:cont k)
    (continue k (+ x 1))))

;; `#:with ((Assoc Ty) ...)` refinement, `(opaque Sig)`, anonymous `(sig ...)`,
;; and the `#:as-type` singleton type are all accepted in type position
(define [(witness [o (Ord Int #:with ((Out Bool)))] [n Int]) Int] n)
(define [(holder [h (opaque (Ping))] [n Int]) Int] n)
(define [(structural [s (sig #:closed [(ping [x Int]) Int])] [n Int]) Int] n)
(define [(singleton [w PingWitness] [n Int]) Int] n)

(define [(main) Int]
  (begin
    (println (int->str (witness (vec-new) 1)))
    (println (int->str (holder (vec-new) 2)))
    (println (int->str (structural (vec-new) 3)))
    (println (int->str (singleton (vec-new) 4)))
    (println (int->str (with-alg (ping-alg) (call/alg (ping 41) ((v) v)))))
    (exit 0)))
"#,
            "1\n2\n3\n4\n42\n",
        ),
    ];

    for (name, source, expected) in cases {
        let path = dir.join(format!("{name}.irq"));
        fs::write(&path, source).expect("write case source");

        // `--check` runs the fused read-only prefix (including the new
        // type-completeness guard): no plain-error output is allowed here.
        let check = Command::new(&stage2)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let check_out = String::from_utf8_lossy(&check.stdout);
        assert!(
            check.status.success() && check_out.contains("selfhost: ok"),
            "{name}: --check rejected a well-formed program; stdout:\n{check_out}"
        );

        let bin = dir.join(name);
        build(&stage2, &path, &bin);
        let run = Command::new(&bin).current_dir(&dir).output().expect("run compiled case");
        assert_eq!(
            run.status.code(),
            Some(0),
            "{name}: exited {:?}, stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name}: unexpected output");
    }

    // `#:return` is a control-transfer `Bot`, so `pass-usage-check` polices it
    // like any other jump: a `lin` binding consumed only on the early-return
    // path is a branch-consistency violation.
    let bad = dir.join("ret-lin.irq");
    fs::write(
        &bad,
        r#"
(define #:return ret [(f [c Bool]) Int]
  (let ((#:mod lin x 42))
    (begin
      (if c (ret x) 0)
      7)))

(define [(main) Int]
  (begin (println (int->str (f #f))) (exit 0)))
"#,
    )
    .expect("write ret-lin source");
    let check = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&bad)
        .arg("--check")
        .output()
        .expect("run stage2 --check on ret-lin");
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        !check.status.success(),
        "--check accepted a linear value consumed on only one return path; stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("linear binding is used in only one branch"),
        "unexpected ret-lin diagnostic:\n{stdout}"
    );

    // `pass-type-complete` (the "no leftover metavariable" guard) is fused into
    // the same check traversal as the substructural passes.
    let passes = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&entry)
        .arg("--passes")
        .output()
        .expect("run stage2 --passes");
    let report = String::from_utf8_lossy(&passes.stdout);
    assert!(
        report.contains("registered=31") && report.contains("traversals=9"),
        "unexpected fusion report:\n{report}"
    );
    assert!(
        report.contains("pass-type-complete"),
        "the type-completeness guard is not registered:\n{report}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// SH-5: the polymorphic two-part protocol (`call/alg` + `#:mode`/`#:drop`),
/// `(dyn Sig)` virtual dispatch, and the Join-Point Core optimisations must be
/// observable end to end through the **self-hosted** stage 2:
///
/// * a multi-node `call/alg (Sig ...) #:start` automaton under `#:mode #:flat`
///   (primal/dual `node` blocks, a `#:ret` self-loop, `#:fin`, `(method k ...)`
///   sugar) lowered to join-point jumps with **no** context record / `setjmp` /
///   `escape` / handler stack allocation (the emitted LLVM calls none of them);
/// * `(continue k #:drop)` as the teardown bridge (`Unit`, then the caller
///   continues);
/// * `(ref:dyn ...)` + `(with-alg (s) ...)` dispatching one `(dyn Sig)` through
///   two different concrete algebras (vtables built by `pass-dyn-lower`);
/// * a `#:mode #:flat` handler that re-enters itself is statically rejected by
///   `pass-proto-verify`, and `--passes` reports the new single-concern passes.
#[test]
fn selfhost_sh5_protocols_dyn_and_optimizations() {
    let dir = scratch("sh5");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 -> Stage 2; every case is compiled by stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // `#:mode #:flat` two-part protocol + `#:ret` self-loop + `#:fin` + method.
    let flat_src = r#"
(define-sig Pair
  #:cont PairTag
  (primal ready
    [(step [n Int]) #:ret Int]
    [(done [n Int]) #:fin]))

(define-alg (Pair) #:as flat-alg #:mode #:flat
  (node ready
    ((step [n Int] #:cont k) (continue k (* n 3)))
    ((done [n Int] #:cont k) (continue k #:fin 0))))

(define [(run-flat [n Int]) Int]
  (with-alg (flat-alg)
    (call/alg (Pair) #:start (ready n)
      (node (ready [m Int])
        (let ((x #:of Int (call/alg (step m) ((v) v))))
          (if (> x 100)
              (method k #:fin (- x 100))
              (continue k #:fin x)))))))

(define [(main) Int]
  (begin
    (println (int->str (run-flat 4)))
    (println (int->str (run-flat 41)))
    (exit 0)))
"#;
    // `(continue k #:drop)`: the drop bridge abandons the session and returns
    // `Unit` to the dropping side.
    let drop_src = r#"
(define-sig Pair
  #:cont PairTag
  (primal ready
    [(step [n Int]) #:ret Int]))

(define-alg (Pair) #:as hybrid-alg
  (node ready
    ((step [n Int] #:cont k) (continue k (* n 3)))))

(define [(run-drop [n Int]) Unit]
  (with-alg (hybrid-alg)
    (call/alg Pair #:start (ready n)
      (node (ready [m Int])
        (continue k #:drop)))))

(define [(main) Int]
  (begin
    (run-drop 1)
    (println "dropped")
    (exit 0)))
"#;
    // `(ref:dyn ...)` + `(with-alg (s) ...)`: two concrete algebras, one
    // signature, one dynamic dispatch path.
    let dyn_src = r#"
(define-sig Oracle
  #:cont OracleTag
  (primal ready
    [(ask [n Int]) #:ret Int]))

(define [(make-alg [factor Int]) (opaque (Oracle) #:reg (global-reg))]
  (alg (Oracle)
    (node ready
      ((ask [n Int] #:cont k) (continue k (* n factor))))))

(define [(use-oracle [s (Ref aff (dyn Oracle))] [n Int]) Int]
  (with-alg (s)
    (call/alg (ask n) ((v) v))))

(define [(main) Int]
  (begin
    (let ((a #:of (opaque (Oracle) #:reg (global-reg)) (make-alg 2)))
      (let ((ra #:of (Ref aff (dyn Oracle)) (ref:dyn (.&! a))))
        (println (int->str (use-oracle ra 21)))))
    (let ((b #:of (opaque (Oracle) #:reg (global-reg)) (make-alg 3)))
      (let ((rb #:of (Ref aff (dyn Oracle)) (ref:dyn (.&! b))))
        (println (int->str (use-oracle rb 21)))))
    (exit 0)))
"#;

    let cases: [(&str, &str, &str); 3] = [
        ("flat-protocol", flat_src, "12\n23\n"),
        ("drop-bridge", drop_src, "dropped\n"),
        ("dyn-dispatch", dyn_src, "42\n63\n"),
    ];

    for (name, source, expected) in cases {
        let path = dir.join(format!("{name}.irq"));
        fs::write(&path, source).expect("write case source");

        let check = Command::new(&stage2)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let check_out = String::from_utf8_lossy(&check.stdout);
        assert!(
            check.status.success() && check_out.contains("selfhost: ok"),
            "{name}: --check rejected a well-formed program; stdout:\n{check_out}"
        );

        let bin = dir.join(name);
        build(&stage2, &path, &bin);
        let run = Command::new(&bin).current_dir(&dir).output().expect("run compiled case");
        assert_eq!(
            run.status.code(),
            Some(0),
            "{name}: exited {:?}, stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name}: unexpected output");
    }

    // `#:mode #:flat` must lower to a stackless state machine: a flat-only
    // program never reaches the context/`setjmp`/escape/handler runtime.
    let flat_path = dir.join("flat-protocol.irq");
    let ir = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&flat_path)
        .arg("--emit-llvm")
        .output()
        .expect("run stage2 --emit-llvm");
    assert!(
        ir.status.success(),
        "flat --emit-llvm failed: {}",
        String::from_utf8_lossy(&ir.stderr)
    );
    let ir_text = String::from_utf8_lossy(&ir.stdout);
    for needle in [
        "irq_ctx_new",
        "_setjmp",
        "irq_escape",
        "irq_resume",
        "irq_handler",
        "irq_handle_add",
        "irq_record_new",
    ] {
        // declarations are emitted unconditionally; what matters is that the
        // flat program never *calls* the context/handler machinery
        let used = ir_text.lines().any(|line| line.contains("call") && line.contains(needle));
        assert!(!used, "flat protocol lowering still calls `{needle}`:\n{ir_text}");
    }

    // Unbounded recursion across a suspension point inside `#:mode #:flat` is a
    // static error, reported by the fused `pass-proto-verify`.
    let bad = dir.join("flat-recursive.irq");
    fs::write(
        &bad,
        r#"
(define-sig P
  #:cont PTag
  (primal ready
    [(go) #:ret Int]))

(define-alg (P) #:as rec-alg #:mode #:flat
  (node ready
    ((go #:cont k) (call/alg (go) ((v) (continue k v))))))

(define [(main) Int]
  (with-alg (rec-alg)
    (call/alg (go) ((v) v))))
"#,
    )
    .expect("write flat-recursive source");
    let check = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&bad)
        .arg("--check")
        .output()
        .expect("run stage2 --check on flat-recursive");
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        !check.status.success(),
        "--check accepted unbounded flat recursion; stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("with-alg #:mode #:flat cannot recurse across a suspension point"),
        "unexpected flat-recursion diagnostic:\n{stdout}"
    );

    // The three new single-concern passes are fused into the plan.
    let passes = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&entry)
        .arg("--passes")
        .output()
        .expect("run stage2 --passes");
    let report = String::from_utf8_lossy(&passes.stdout);
    assert!(
        report.contains("registered=31") && report.contains("traversals=9"),
        "unexpected fusion report:\n{report}"
    );
    for needle in ["pass-dyn-lower", "pass-const-fold", "pass-dce"] {
        assert!(report.contains(needle), "missing `{needle}` in the fused plan:\n{report}");
    }

    let _ = fs::remove_dir_all(&dir);
}

/// SH-6: the C-ABI FFI surface (`extern #:abi C` + `#:link-name`,
/// `define #:abi C`, `define-type #:abi C`) and the `manual-proof` boundary
/// (`(define #:manual-proof ...)` / `(manual-proof ...)`).
///
/// Positive: a `stage2`-compiled program calls real libc through `#:link-name`,
/// passes a `#:abi C` struct to a `#:abi C` function, calls an `#:manual-proof`
/// function inside `(manual-proof ...)` (both without and with a leading reason
/// string), wraps the body of a `(define #:manual-proof ...)` explicitly,
/// discharges a `(define-sig #:manual-proof ...)` with a marked
/// `(define-alg #:manual-proof ...)`, and calls a
/// `[#:manual-proof (m ...) Ret]` method only inside `(manual-proof ...)`.
/// Negative: `pass-c-abi-check` and
/// `pass-manual-proof-check` reject a payload-carrying `#:abi C` coproduct, an
/// `#:abi C` function with an explicit `#:row`, a `#:manual-proof`/foreign/raw
/// primitive/method call outside `(manual-proof ...)`, an unchecked call directly
/// in a `(define #:manual-proof ...)` body, and an unmarked algebra implementing
/// a `#:manual-proof` signature.
#[test]
fn selfhost_sh6_c_abi_ffi_and_manual_proof_checks() {
    let dir = scratch("sh6");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 -> Stage 2; every case is compiled by stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // `labs`/`strlen` are the exact LP64 C ABI shapes (`long(long)`,
    // `size_t(const char*)`), so `#:link-name` can be verified against the real
    // libc symbols instead of a shim.
    let ffi_src = r#"
(extern #:abi C
  [(c-labs [x Int]) Int (#:link-name "labs")]
  [(c-strlen [s String]) Int (#:link-name "strlen")])

(define-type Point2D #:abi C
  (Point2D [x Int] [y Int]))

(define #:abi C [(point-sum [p Point2D]) Int]
  (+ (. p x) (. p y)))

(define #:manual-proof [(bump [x Int]) Int]
  (manual-proof "bump only adds one" (+ x 1)))

(define-sig #:manual-proof Trusted
  [(trusted [x Int]) Int])

(define-alg #:manual-proof (Trusted) #:as trusted-alg
  (define [(trusted [x Int]) Int]
    (manual-proof "the trusted handler is the identity" x)))

(define-sig Risky
  [#:manual-proof (risky [x Int]) Int])

(define-alg (Risky) #:as risky-alg
  (define [(risky [x Int]) Int] x))

(define [(main) Int]
  (begin
    (println (int->str (point-sum (Point2D 20 22))))
    (manual-proof
      (println (int->str (c-labs -42)))
      (println (int->str (c-strlen "irinquia")))
      (println (int->str (bump 41))))
    (println (int->str (manual-proof "libc is trusted" (c-labs -42))))
    (println (int->str (manual-proof "trusted is the identity" (trusted 7))))
    (println (int->str (manual-proof "risky is the identity" (risky 11))))
    (exit 0)))
"#;
    let path = dir.join("ffi.irq");
    fs::write(&path, ffi_src).expect("write ffi source");

    let check = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&path)
        .arg("--check")
        .output()
        .expect("run stage2 --check on ffi");
    let check_out = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success() && check_out.contains("selfhost: ok"),
        "--check rejected a well-formed C-ABI program; stdout:\n{check_out}"
    );

    let bin = dir.join("ffi");
    build(&stage2, &path, &bin);
    let run = Command::new(&bin).current_dir(&dir).output().expect("run compiled ffi case");
    assert_eq!(
        run.status.code(),
        Some(0),
        "ffi: exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "42\n42\n8\n42\n42\n7\n11\n",
        "ffi: unexpected output"
    );

    // `#:link-name` reaches the emitter: the declaration and the call site use
    // the real C symbol, not the irinquia-side name.
    let ir = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&path)
        .arg("--emit-llvm")
        .output()
        .expect("run stage2 --emit-llvm");
    assert!(ir.status.success(), "ffi --emit-llvm failed: {}", String::from_utf8_lossy(&ir.stderr));
    let ir_text = String::from_utf8_lossy(&ir.stdout);
    for needle in ["declare i64 @labs(i64)", "declare i64 @strlen(ptr)", "call i64 @labs(i64 -42)"]
    {
        assert!(ir_text.contains(needle), "missing `{needle}` in the emitted module:\n{ir_text}");
    }
    assert!(
        !ir_text.contains("@c_labs") && !ir_text.contains("@c_strlen"),
        "the irinquia name leaked into the emitted module:\n{ir_text}"
    );

    let reject = |name: &str, source: &str, expected: &str| {
        let path = dir.join(format!("{name}.irq"));
        fs::write(&path, source).expect("write negative case");
        let out = Command::new(&stage2)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run stage2 --check on a negative case");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success(),
            "{name}: --check accepted an ill-formed program; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(expected),
            "{name}: unexpected diagnostic (wanted `{expected}`):\n{stdout}"
        );
    };

    // A `#:abi C` coproduct may only be an enum: a payload variant has no C
    // layout, so `pass-c-abi-check` rejects it.
    reject(
        "abi-payload-coproduct",
        r#"
(define-type Bad #:abi C
  (A [v Int])
  (B))

(define [(main) Int] (exit 0))
"#,
        "a `#:abi C` coproduct may only have empty variants",
    );

    // A field type outside `c-abi-able`.
    reject(
        "abi-bad-field",
        r#"
(define-type Cell
  (Cell [data (Vec Int)]))

(define-type Holder #:abi C
  (Holder [items Cell]))

(define [(main) Int] (exit 0))
"#,
        "a `#:abi C` field type is not C-ABI compatible",
    );

    // A C-ABI function has no capability row to pass.
    reject(
        "abi-row",
        r#"
(define #:abi C #:row () [(scaled [x Int]) Int] (+ x 1))

(define [(main) Int] (scaled 1))
"#,
        "a `#:abi C` function cannot carry a `#:row` capability requirement",
    );

    // A `#:manual-proof` function may only be called from a `(manual-proof ...)` block.
    reject(
        "manual-proof-call-outside",
        r#"
(define #:manual-proof [(bump [x Int]) Int] (+ x 1))

(define [(main) Int] (bump 1))
"#,
        "only allowed inside a `(manual-proof ...)` block",
    );

    // … and so may a foreign declaration.
    reject(
        "extern-call-outside",
        r#"
(extern #:abi C [(c-labs [x Int]) Int (#:link-name "labs")])

(define [(main) Int] (c-labs 1))
"#,
        "only allowed inside a `(manual-proof ...)` block",
    );

    // … and so may a `std:raw` pointer primitive.
    reject(
        "raw-primitive-call-outside",
        r#"
(define [(main) Int] (ptr-read-i64 "x"))
"#,
        "only allowed inside a `(manual-proof ...)` block",
    );

    // A `(define #:manual-proof ...)` body is **not** an implicit block (Rust
    // 2024 `unsafe_op_in_unsafe_fn`): the foreign call must be wrapped.
    reject(
        "manual-proof-body-unwrapped",
        r#"
(extern #:abi C [(c-labs [x Int]) Int (#:link-name "labs")])

(define #:manual-proof [(bump [x Int]) Int]
  (c-labs x))

(define [(main) Int] (manual-proof (bump 1)))
"#,
        "only allowed inside a `(manual-proof ...)` block",
    );

    // A `[#:manual-proof (m ...) Ret]` method may only be called from a
    // `(manual-proof ...)` block.
    reject(
        "manual-proof-method-call-outside",
        r#"
(define-sig Risky
  [#:manual-proof (risky [x Int]) Int])

(define-alg (Risky) #:as risky-alg
  (define [(risky [x Int]) Int] x))

(define [(main) Int] (risky 1))
"#,
        "only allowed inside a `(manual-proof ...)` block",
    );

    // A `(define-sig #:manual-proof ...)` must be implemented by a marked
    // `(define-alg #:manual-proof ...)`.
    reject(
        "manual-proof-sig-unmarked",
        r#"
(define-sig #:manual-proof Trusted
  [(trusted [x Int]) Int])

(define-alg (Trusted) #:as trusted-alg
  (define [(trusted [x Int]) Int] x))

(define [(main) Int] (manual-proof "trusted" (trusted 1)))
"#,
        "so its algebra must be marked `#:manual-proof` too",
    );

    // Both SH-6 checks are fused into the existing check traversal: two more
    // passes, the same nine traversals.
    let passes = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&entry)
        .arg("--passes")
        .output()
        .expect("run stage2 --passes");
    let report = String::from_utf8_lossy(&passes.stdout);
    assert!(
        report.contains("registered=31")
            && report.contains("barriers=8")
            && report.contains("traversals=9"),
        "the SH-6 checks changed the traversal count:\n{report}"
    );
    assert!(
        report.contains("check-passes=13") && report.contains("check-traversals=3"),
        "the SH-6 checks are not fused into the read-only traversal:\n{report}"
    );
    assert!(
        report.contains("pass-c-abi-check") && report.contains("pass-manual-proof-check"),
        "the SH-6 checks are missing from the fused plan:\n{report}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// SH-7: module visibility (`import` filters, `#:opaque`, `#:priv`,
/// `#:shadow`), the staged place transit (`lease` / `transit!`) and a real
/// RAII heap cell.
///
/// Positive: a `stage2`-compiled multi-module program imports an `#:opaque`
/// module through `#:prefix` / `#:only` / `#:as` / `#:renaming` / `#:except`
/// and shadows one of its functions with `#:shadow`; a `(lease r)` lens commits
/// a new value with `(transit! r v)`; and a `#:mod lin` type over `malloc`/`free`
/// is reclaimed by a `std:Drop` handler at scope exit.  Negative: the read-only
/// `pass-vis-check` rejects cross-module construction of the `#:opaque` type and
/// cross-module access to its `#:priv` field.
#[test]
fn selfhost_sh7_modules_visibility_and_lease() {
    let dir = scratch("sh7");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    let write = |rel: &str, text: &str| -> PathBuf {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create case dir");
        }
        fs::write(&path, text).expect("write case source");
        path
    };

    // Stage 0 (`irq`) -> Stage 1 -> Stage 2; every case is compiled by stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // (1) A strict `(module ...)` that exports an `#:opaque` type with one
    // `#:priv` field plus a `#:pub` API, a private helper and an exported one.
    write(
        "api/base.irq",
        r#"
(module geo:base)

(define-type #:pub #:opaque Point
  (Point [x Int] [y Int] [#:priv secret Int]))

(define #:pub [(point-new [x Int] [y Int] [s Int]) Point] (Point x y s))
(define #:pub [(point-x [p Point]) Int] (. p x))
(define #:pub [(point-y [p Point]) Int] (. p y))
(define #:pub [(point-sum [p Point]) Int] (+ (. p x) (. p y)))
(define #:pub [(point-secret [p Point]) Int] (. p secret))
(define [(internal-only) Int] 7)
"#,
    );
    let modules_src = r#"
(import api/base #:prefix geo #:only (point-new point-x point-y point-sum))
(import api/base #:as raw #:renaming ((point-x point-absx)))
(import api/base #:except (internal-only))

(define #:shadow [(point-sum [p Point]) Int] 99)

(define [(main) Int]
  (begin
    (let ((p #:of Point (geo:point-new 20 22 5)))
      (begin
        (println (int->str (geo:point-x p)))
        (println (int->str (raw:point-absx p)))
        (println (int->str (geo:point-sum p)))
        (println (int->str (point-sum p)))))
    (exit 0)))
"#;
    let modules = write("modules.irq", modules_src);

    // (2) `(lease r)` / `(transit! r v)`: the staged cell is written by the
    // lens and committed to the target on `commit`.
    let lease_src = r#"
(define-sig #:forall (T) std:ref:TransitPlace
  #:cont transit-place
  (primal init
    [(mk-lease) #:ret (Ref (global-reg) aff T)]
    [(commit) #:ret Unit]))

(define (main) Int
  (begin
    (let ((value #:of Int 10))
      (let ((staged #:of Int 0))
        (let ((target #:of (Ref (global-reg) aff Int) (.&! value)))
          (let ((slot #:of (Ref (global-reg) aff Int) (.&! staged)))
            (let (((lease r) (alg (std:ref:TransitPlace Int)
                               (node init
                                 ((mk-lease #:cont k) (continue k slot))
                                 ((commit #:cont k)
                                   (begin
                                     (replace target (get (&* slot)))
                                     (continue k (Unit))))))))
              (begin
                (transit! r 42)
                (println (str-concat "value " (int->str (get (&* target)))))))))))
    (exit 0)))
"#;
    let lease = write("lease.irq", lease_src);

    // (3) A real RAII heap cell: `malloc`/`memcpy`/`strlen`/`free` through
    // `extern #:abi C`, a `#:mod lin` type, and a `std:Drop` handler that frees
    // the block when the `rel` binding leaves its scope.
    let heap_src = r#"
(extern #:abi C
  [(c-malloc [n Int]) String (#:link-name "malloc")]
  [(c-free [p String]) Unit (#:link-name "free")]
  [(c-memcpy [d String] [s String] [n Int]) String (#:link-name "memcpy")]
  [(c-strlen [s String]) Int (#:link-name "strlen")])

(define-type #:mod lin Heap
  (Heap [ptr String] [len Int]))

;; SH-8: the destructor of `Heap` is its own `(std:Drop Heap)` instance
(define-sig #:pub #:forall (T) #:lang drop std:Drop
  [(drop [val T]) Unit])

(define [(heap-ptr [h Heap]) String] (. h ptr))
(define [(heap-len [h Heap]) Int] (. h len))

(define [(c-malloc-mp [n Int]) String] (manual-proof (c-malloc n)))
(define [(c-memcpy-mp [d String] [s String] [n Int]) String]
  (manual-proof (c-memcpy d s n)))
(define [(c-strlen-mp [s String]) Int] (manual-proof (c-strlen s)))
(define [(c-free-mp [p String]) Unit] (manual-proof (c-free p)))

(define [(heap-new [s String]) Heap]
  (let ((n #:of Int (+ (c-strlen-mp s) 1)))
    (let ((p #:of String (c-malloc-mp n)))
      (let ((u #:of String (c-memcpy-mp p s n)))
        (Heap p n)))))

(define [(heap-release [h Heap]) Unit]
  (c-free-mp (heap-ptr h)))

(define-alg (std:Drop Heap) #:as heap-drop
  (define [(drop [h Heap]) Unit]
    (begin
      (heap-release h)
      (println "heap freed"))))

(define [(main) Int]
  (begin
    (let ((#:mod rel h (heap-new "irinquia")))
      (println (str-concat "heap " (int->str (heap-len h)))))
    (println "done")
    (exit 0)))
"#;
    let heap = write("heap.irq", heap_src);

    let cases: [(&str, &Path, &str); 3] = [
        ("modules", &modules, "20\n20\n42\n99\n"),
        ("lease", &lease, "value 42\n"),
        ("heap", &heap, "heap 9\nheap freed\ndone\n"),
    ];

    for (name, path, expected) in cases {
        let check = Command::new(&stage2)
            .current_dir(&dir)
            .arg(path)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let check_out = String::from_utf8_lossy(&check.stdout);
        assert!(
            check.status.success() && check_out.contains("selfhost: ok"),
            "{name}: --check rejected a well-formed program; stdout:\n{check_out}"
        );

        let bin = dir.join(name);
        build(&stage2, path, &bin);
        let run = Command::new(&bin).current_dir(&dir).output().expect("run compiled case");
        assert_eq!(
            run.status.code(),
            Some(0),
            "{name}: exited {:?}, stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name}: unexpected output");
    }

    let reject = |name: &str, source: &str, expected: &str| {
        let path = write(&format!("{name}.irq"), source);
        let out = Command::new(&stage2)
            .current_dir(&dir)
            .arg(&path)
            .arg("--check")
            .output()
            .expect("run stage2 --check on a negative case");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success(),
            "{name}: --check accepted an ill-formed program; stdout:\n{stdout}"
        );
        assert!(
            stdout.contains(expected),
            "{name}: unexpected diagnostic (wanted `{expected}`):\n{stdout}"
        );
    };

    // `pass-vis-check`: the `#:opaque` type may not be constructed elsewhere…
    reject(
        "opaque-constructor",
        r#"
(import api/base)

(define [(main) Int]
  (begin
    (let ((p #:of Point (Point 1 2 3)))
      (println (int->str (point-x p))))
    (exit 0)))
"#,
        "a `#:opaque` type cannot be constructed outside its defining module",
    );

    // …and its `#:priv` field may only be read through the module's own API.
    reject(
        "priv-field",
        r#"
(import api/base)

(define [(main) Int]
  (begin
    (let ((p #:of Point (point-new 1 2 3)))
      (println (int->str (. p secret))))
    (exit 0)))
"#,
        "this field is `#:priv` and is only visible inside its defining module",
    );

    // A non-`#:pub` declaration of a strict module is not reachable either.
    reject(
        "private-decl",
        r#"
(import api/base)

(define [(main) Int]
  (begin
    (println (int->str (internal-only)))
    (exit 0)))
"#,
        "this declaration is private to its defining module",
    );

    // The visibility check is fused into the existing read-only traversal.
    let passes = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&entry)
        .arg("--passes")
        .output()
        .expect("run stage2 --passes");
    let report = String::from_utf8_lossy(&passes.stdout);
    assert!(
        report.contains("registered=31")
            && report.contains("barriers=8")
            && report.contains("traversals=9"),
        "the SH-7 check changed the traversal count:\n{report}"
    );
    assert!(
        report.contains("check-passes=13") && report.contains("check-traversals=3"),
        "the SH-7 check is not fused into the read-only traversal:\n{report}"
    );
    assert!(
        report.contains("pass-vis-check"),
        "the visibility check is missing from the fused plan:\n{report}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// STD-1: the first real `std/` layer and a real program built on it.
///
/// `stage2` compiles and runs `examples/std_selftest.irq`, which exercises every
/// module under `std/` (`raw`, `option`, `ord`, `list`, `box`, `stream`, `vec`),
/// and `examples/json_check.irq`, a JSON lexer + recursive-descent validator
/// that drives the flat `ByteStream`, the RAII `IntBox`, the `IntVec`
/// `lease`/`transit!` lens and the `Option`/`Result`/`Ord` combinators.
///
/// The valid fixture checks the exact statistics line; four malformed documents
/// check the exact byte offset and message of each rejection.
#[test]
fn selfhost_std_library_and_json_check_example() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("std");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 -> Stage 2; the library and both programs are
    // compiled by the self-hosted stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    let selftest_src = root.join("examples/std_selftest.irq");
    let json_src = root.join("examples/json_check.irq");

    for src in [&selftest_src, &json_src] {
        let check = Command::new(&stage2)
            .current_dir(&dir)
            .arg(src)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let stdout = String::from_utf8_lossy(&check.stdout);
        assert!(
            check.status.success() && stdout.contains("selfhost: ok"),
            "{}: --check rejected a well-formed program; stdout:\n{stdout}",
            src.display()
        );
    }

    // 1. The std/ self-test: every module, one fixed output.
    let selftest = dir.join("std_selftest");
    build(&stage2, &selftest_src, &selftest);
    let run = Command::new(&selftest).current_dir(&dir).output().expect("run std_selftest");
    assert_eq!(
        run.status.code(),
        Some(0),
        "std_selftest exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    let expected_selftest = "\
42
7
1
1
21
5
1
1
1
2
3
\"irinquia\"
1
2
-1
12345
3
6
3
2
2
5
1
0
8
20
1
99
0
1
3
3
11
-1
1
1
0
2
16
9
3
100
500
-1
1
2
map-hm len=64
map-hm sum=28090
map-hm keys=64
map-hm vals=64
map-hm has=1
map-hm gap=0
map-hm after-remove len=32
map-hm after-remove keys=32
map-hm missing=-1
map-hm after-clear len=0
map-hm after-clear contains=0
map-ihm len=64
map-ihm sum=28090
map-ihm keys=64
map-ihm vals=64
map-ihm has=1
map-ihm gap=0
map-ihm after-remove len=32
map-ihm after-remove keys=32
map-ihm missing=-1
map-ihm after-clear len=0
map-ihm after-clear contains=0
map-btm len=64
map-btm sum=28090
map-btm keys=64
map-btm vals=64
map-btm has=1
map-btm gap=0
map-btm after-remove len=32
map-btm after-remove keys=32
map-btm missing=-1
map-btm after-clear len=0
map-btm after-clear contains=0
map-btim len=64
map-btim sum=28090
map-btim keys=64
map-btim vals=64
map-btim has=1
map-btim gap=0
map-btim after-remove len=32
map-btim after-remove keys=32
map-btim missing=-1
map-btim after-clear len=0
map-btim after-clear contains=0
1
k1
k95
0
-1
1
64
1
95
32
1
32
AAA
irinquia
16
intbox freed 16
20
42
52
15
1
1234567
0
0
7
intbox freed 16
bytebuf freed 8
123
\"x\"
#t
fmt 1 true s \"q\\n\"
debug \"y\"
3+4=7
braces {} 1
";
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        expected_selftest,
        "std_selftest: unexpected output"
    );
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("efmt 9\ne1\n"),
        "std_selftest: eprintln output missing; stderr={}",
        String::from_utf8_lossy(&run.stderr)
    );

    // 2. json_check: one valid nested document, exact statistics.
    let json_bin = dir.join("json_check");
    build(&stage2, &json_src, &json_bin);

    let valid_path = dir.join("valid.json");
    fs::write(
        &valid_path,
        "{\n  \"name\": \"irinquia\",\n  \"n\": 42,\n  \"ok\": true,\n  \"no\": false,\n  \"nil\": null,\n  \"xs\": [1, 2.5, -3e2],\n  \"nested\": {\"a\": {\"b\": []}}\n}\n",
    )
    .expect("write valid fixture");
    let run = Command::new(&json_bin)
        .current_dir(&dir)
        .arg(&valid_path)
        .output()
        .expect("run json_check on valid.json");
    assert_eq!(
        run.status.code(),
        Some(0),
        "json_check(valid) exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "ok objects=3 arrays=2 keys=9 numbers=4 strings=1 bools=2 nulls=1 values=13 depth=4\n",
        "json_check(valid): unexpected output"
    );

    // 3. Malformed documents: exact offset + message, exit 1.
    let invalid: [(&str, &str, &str); 4] = [
        ("trailing-comma.json", "{\"a\":1,}", "error: object key must be a string at 7\n"),
        ("missing-comma.json", "[1 2]", "error: expected ',' or ']' at 3\n"),
        ("missing-colon.json", "{\"a\" 1}", "error: expected ':' after object key at 5\n"),
        ("leading-zero.json", "01", "error: leading zero in number at 1\n"),
    ];
    for (name, text, expected) in invalid {
        let path = dir.join(name);
        fs::write(&path, text).expect("write invalid fixture");
        let run = Command::new(&json_bin)
            .current_dir(&dir)
            .arg(&path)
            .output()
            .expect("run json_check on an invalid document");
        assert_eq!(
            run.status.code(),
            Some(1),
            "{name}: expected exit 1, got {:?} (stderr={})",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name}: unexpected diagnostic");
    }

    let _ = fs::remove_dir_all(&dir);
}

/// The `Map` capability (`std/map.irq`) and the ordered B-tree maps
/// (`std/btreemap.irq`): one `#:row ((Map M))` driver runs over all four
/// implementations, and the B-trees are exercised at scale — 200 scrambled
/// inserts (with in-place overwrites), a scrambled delete order that borrows
/// from siblings and merges nodes, then a full drain and a `clear!`.
///
/// Every line the program prints is an invariant (`len == key count`,
/// `keys` ascending, "no bad lookups"), so the assertions do not depend on the
/// internal tree shape.
#[test]
fn selfhost_map_capability_and_btree_maps() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("maps");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .env("IRQ_STD_DIR", root.join("std"))
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    let source = dir.join("maps.irq");
    fs::write(&source, MAP_PROGRAM).expect("write map program");

    let check = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&source)
        .arg("--check")
        .env("IRQ_STD_DIR", root.join("std"))
        .output()
        .expect("run stage2 --check on the map program");
    assert!(
        check.status.success()
            && String::from_utf8_lossy(&check.stdout).contains("selfhost: ok"),
        "map program rejected; stdout:\n{}",
        String::from_utf8_lossy(&check.stdout)
    );

    let bin = dir.join("maps");
    build(&stage2, &source, &bin);
    let run = Command::new(&bin).current_dir(&dir).output().expect("run map program");
    assert_eq!(
        run.status.code(),
        Some(0),
        "map program exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    let expected = "\
cap 64 6112 1
int-ins 200 200 1
int-look 0
int-rem 1 1
int-end 1 1
str-ins 120 120 1
str-look 0
str-rem 1 1
str-end 1 1
btm-ordered 1 1 1
hash-cap 64 6112 1
";
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        expected,
        "unexpected map output"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// The program compiled by `selfhost_map_capability_and_btree_maps`.
const MAP_PROGRAM: &str = r#"
(module mapcheck)
(import std:option)
(import std:ord)
(import std:map)
(import std:hashmap)
(import std:btreemap)

;;; keys (37*i+11) mod 211 for i < 200 are distinct (37 is invertible mod 211)
(define [(ikey [i Int]) Int] (rem (+ (* i 37) 11) 211))
;;; a different permutation, for the delete order
(define [(rkey [i Int]) Int] (rem (+ (* i 53) 7) 211))
(define [(ival [i Int]) Int] (+ (* i 3) 1))

(define [(ord-tag [o Ordering]) Int]
  (elim o
    ((Less) 1)
    ((Equal) 2)
    ((Greater) 3)))

(define [(ascending-ints? [v (Vec Int)]) Bool]
  (let loop ((i #:of Int 1))
    (if (>= i (vec-len v))
      #t
      (if (<= (vec-at v i) (vec-at v (- i 1))) #f (loop (+ i 1))))))

(define [(ascending-strs? [v (Vec String)]) Bool]
  (let loop ((i #:of Int 1))
    (if (>= i (vec-len v))
      #t
      (if (= (ord-tag (str-compare (vec-at v i) (vec-at v (- i 1)))) 3)
        (loop (+ i 1))
        #f))))

;;; One driver over the `Map` capability, instantiated for every map below.
(define #:forall (M K) #:row ((Map M))
    [(cap-insert! [m M] [ks (Vec K)]) Unit]
  (let loop ((i #:of Int 0))
    (if (>= i (vec-len ks))
      (Unit)
      (begin (insert! m (vec-at ks i) (+ (* i 3) 1)) (loop (+ i 1))))))

(define #:forall (M K V) #:row ((Map M))
    [(cap-sum [m M] [ks (Vec K)] [i Int] [acc V]) V]
  (if (>= i (vec-len ks))
    acc
    (cap-sum m ks (+ i 1) (+ acc (lookup-or m (vec-at ks i) 0)))))

(define [(int-ks [n Int]) (Vec Int)]
  (let ((ks #:of (Vec Int) (vec-new)))
    (begin
      (let loop ((i #:of Int 0))
        (if (>= i n) 0 (begin (vec-push! ks (ikey i)) (loop (+ i 1)))))
      ks)))

(define [(str-ks [n Int]) (Vec String)]
  (let ((ks #:of (Vec String) (vec-new)))
    (begin
      (let loop ((i #:of Int 0))
        (if (>= i n)
          0
          (begin (vec-push! ks (str-concat "k" (int-show (ikey i)))) (loop (+ i 1)))))
      ks)))

(define [(main) Int]
  (begin
    ;; the capability, through one generic driver over a B-tree map
    (let ((m #:of IntBTreeMap (btim-new)))
      (let ((ks #:of (Vec Int) (int-ks 64)))
        (begin
          (cap-insert! m ks)
          (println "cap {} {} {}" (len m) (cap-sum m ks 0 0)
            (if (ascending-ints? (keys m)) 1 0)))))

    ;; IntBTreeMap at scale: scrambled inserts, overwrites, scrambled deletes
    (let ((m #:of IntBTreeMap (btim-new)))
      (begin
        (let loop ((i #:of Int 0))
          (if (>= i 200) 0 (begin (btim-set! m (ikey i) (ival i)) (loop (+ i 1)))))
        (let loop ((i #:of Int 0))
          (if (>= i 200)
            0
            (begin
              (if (= (rem i 3) 0) (begin (btim-set! m (ikey i) (+ (ival i) 1000)) 0) 0)
              (loop (+ i 1)))))
        (println "int-ins {} {} {}" (btim-len m) (vec-len (btim-keys m))
          (if (ascending-ints? (btim-keys m)) 1 0))
        (let loop ((i #:of Int 0) (bad #:of Int 0))
          (if (>= i 200)
            (println "int-look {}" bad)
            (begin
              (if (and (btim-contains? m (ikey i)) (> (btim-get-or m (ikey i) (- 0 1)) 0))
                (loop (+ i 1) bad)
                (loop (+ i 1) (+ bad 1))))))
        (let loop ((i #:of Int 0))
          (if (>= i 200)
            0
            (begin
              (if (= (rem i 7) 0)
                (begin
                  (if (btim-contains? m (rkey i)) (begin (btim-remove! m (rkey i)) 0) 0)
                  0)
                0)
              (loop (+ i 1)))))
        (println "int-rem {} {}" (if (= (btim-len m) (vec-len (btim-keys m))) 1 0)
          (if (ascending-ints? (btim-keys m)) 1 0))
        (let loop ((i #:of Int 0))
          (if (>= i 200)
            0
            (begin
              (if (btim-contains? m (ikey i)) (begin (btim-remove! m (ikey i)) 0) 0)
              (loop (+ i 1)))))
        (println "int-end {} {}" (if (= (btim-len m) 0) 1 0)
          (if (= (vec-len (btim-keys m)) 0) 1 0))))

    ;; BTreeMap (String keys) at scale
    (let ((m #:of BTreeMap (btm-new)))
      (begin
        (let loop ((i #:of Int 0))
          (if (>= i 120)
            0
            (begin
              (btm-set! m (str-concat "k" (int-show (ikey i))) (ival i))
              (loop (+ i 1)))))
        (println "str-ins {} {} {}" (btm-len m) (vec-len (btm-keys m))
          (if (ascending-strs? (btm-keys m)) 1 0))
        (let loop ((i #:of Int 0) (bad #:of Int 0))
          (if (>= i 120)
            (println "str-look {}" bad)
            (begin
              (if (btm-contains? m (str-concat "k" (int-show (ikey i))))
                (loop (+ i 1) bad)
                (loop (+ i 1) (+ bad 1))))))
        (let loop ((i #:of Int 0))
          (if (>= i 120)
            0
            (begin
              (if (= (rem i 5) 0)
                (begin (btm-remove! m (str-concat "k" (int-show (ikey i)))) 0)
                0)
              (loop (+ i 1)))))
        (println "str-rem {} {}" (if (= (btm-len m) (vec-len (btm-keys m))) 1 0)
          (if (ascending-strs? (btm-keys m)) 1 0))
        (let loop ((i #:of Int 0))
          (if (>= i 120)
            0
            (begin
              (if (btm-contains? m (str-concat "k" (int-show (ikey i))))
                (begin (btm-remove! m (str-concat "k" (int-show (ikey i)))) 0)
                0)
              (loop (+ i 1)))))
        (println "str-end {} {}" (if (= (btm-len m) 0) 1 0)
          (if (= (vec-len (btm-keys m)) 0) 1 0))))

    ;; ordered views: min/max are the extremes of the sorted key list
    (let ((m #:of IntBTreeMap (btim-new)))
      (begin
        (let loop ((i #:of Int 0))
          (if (>= i 40) 0 (begin (btim-set! m (ikey i) i) (loop (+ i 1)))))
        (let ((ks #:of (Vec Int) (btim-keys m)))
          (println "btm-ordered {} {} {}"
            (if (= (opt-unwrap-or (btim-min m) (- 0 1)) (vec-at ks 0)) 1 0)
            (if (= (opt-unwrap-or (btim-max m) (- 0 1)) (vec-at ks (- (vec-len ks) 1))) 1 0)
            (if (= (vec-len (btim-vals m)) (vec-len ks)) 1 0)))))

    ;; HashMap / IntHashMap implement the same capability
    (let ((m #:of HashMap (hm-new)))
      (let ((ks #:of (Vec String) (str-ks 64)))
        (begin
          (cap-insert! m ks)
          (println "hash-cap {} {} {}" (len m) (cap-sum m ks 0 0)
            (if (contains? m (vec-at ks 3)) 1 0)))))
    (exit 0)))
"#;

/// A clean `define-sig` / `define-alg` example: passive methods, a flat static
/// algebra, `with-alg`, and `#:from` composition.  Stage 2 must check it, build
/// it, and print the exact expected lines.  The same stage must also reject a
/// bare `()` expression with a diagnostic that points at `(Unit)`.
#[test]
fn selfhost_define_sig_alg_example_and_bare_unit_rejection() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("define-sig-alg");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 -> stage 1 -> stage 2; the example is compiled by stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    let example = root.join("examples/define_sig_alg.irq");
    let check = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&example)
        .arg("--check")
        .output()
        .expect("run stage2 --check on the algebra example");
    let check_stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success() && check_stdout.contains("selfhost: ok"),
        "stage2 --check rejected {}; stdout:
{check_stdout}",
        example.display()
    );

    let example_bin = dir.join("define_sig_alg");
    build(&stage2, &example, &example_bin);
    let run = Command::new(&example_bin)
        .current_dir(&dir)
        .output()
        .expect("run the define-sig/define-alg example");
    assert_eq!(
        run.status.code(),
        Some(0),
        "example exited {:?}, stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "hello, irinquia\ngoodbye, irinquia\nhello, again\n",
        "unexpected example output"
    );

    // Bare `()` is not a value literal; the diagnostic must name `(Unit)`.
    let bare = dir.join("bare-unit.irq");
    fs::write(&bare, "(define [(main) Int]\n  ())\n").expect("write bare-unit source");
    let rejected = Command::new(&stage2)
        .current_dir(&dir)
        .arg(&bare)
        .arg("--check")
        .output()
        .expect("run stage2 --check on bare ()");
    assert!(!rejected.status.success(), "stage2 --check accepted a bare () expression");
    let stdout = String::from_utf8_lossy(&rejected.stdout);
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    let diagnostics = format!("{stdout}{stderr}");
    assert!(
        diagnostics.contains("bare ()") && diagnostics.contains("(Unit)"),
        "bare () diagnostic did not point at (Unit): {diagnostics}"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// SH-8: the extendable `PlaceElab` places of `set!`, the *type-indexed*
/// `(std:Drop T)` instances (and their `--check` diagnostics), the `#:row`
/// capability dictionary behind generic ordering, and the typed heap words of
/// `std:box`'s `IntBox` over `std:raw`'s pointer primitives.
#[test]
fn selfhost_sh8_places_drop_dictionaries_and_raw_pointers() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("sh8");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> Stage 1 -> Stage 2; every case below is checked,
    // compiled and run by the *self-hosted* stage 2.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build(&stage1, &entry, &stage2);

    // A private copy of `std/`, so the cases below import it relatively. `std/
    // now has a sub-directory (`std/elab/`), so the copy has to recurse.
    let std_src = root.join("std");
    let std_dst = dir.join("std");
    copy_tree(&std_src, &std_dst);

    let check = |source: &Path| -> (bool, String) {
        let out = Command::new(&stage2)
            .current_dir(&dir)
            .arg(source)
            .arg("--check")
            .output()
            .expect("run stage2 --check");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        (out.status.success(), text)
    };

    let write = |name: &str, source: &str| -> PathBuf {
        let path = dir.join(name);
        fs::write(&path, source).expect("write case source");
        path
    };

    let run_case = |name: &str, source: &str, expected: &str| {
        let src = write(name, source);
        let (ok, text) = check(&src);
        assert!(ok, "{name}: --check rejected a well-formed program:\n{text}");
        let bin = dir.join(format!("{name}.bin"));
        build(&stage2, &src, &bin);
        let run = Command::new(&bin)
            .current_dir(&dir)
            .output()
            .unwrap_or_else(|e| panic!("run {name}: {e}"));
        assert_eq!(
            run.status.code(),
            Some(0),
            "{name}: exited {:?}, stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name}: unexpected output");
    };

    // 1. The place registry: a scalar local (promoted to a one-slot cell), a
    //    product field, a reference and a dereferenced path.
    run_case(
        "places",
        r#"
(define-type Counter
  (Counter [n Int] [m Int]))

(define [(main) Int]
  (begin
    ;; PLACE-LOCAL: the `let` binding becomes a mutable slot
    (let ((idx 0))
      (begin
        (set! idx (+ idx 1))
        (set! idx (* idx 10))
        (println (int->str idx))))
    ;; PLACE-PATH: a product field
    (let ((c #:of Counter (Counter 1 2)))
      (begin
        (set! (. c n) 40)
        (println (int->str (+ (. c n) (. c m))))))
    ;; PLACE-PATH / PLACE-DEREF: through a reference, then the cell itself
    (let ((c #:of Counter (Counter 1 2)))
      (let ((r (.&! c)))
        (begin
          (set! (. r * n) 50)
          (println (int->str (+ (. c n) (. c m))))
          (set! (&* r) (Counter 7 8))
          (let ((v #:of Counter (get r)))
            (println (int->str (+ (. v n) (. v m))))))))
    (exit 0)))
"#,
        "10\n42\n52\n15\n",
    );

    // 2. Two different linear resource types in one scope, each with its own
    //    `(std:Drop T)` instance; the logged `IntBox` algebra is installed
    //    lexically, the `ByteBuf` one comes from the root dictionary.
    run_case(
        "drop_two",
        r#"
(import std/raw)
(import std/box)

(define [(main) Int]
  (begin
    (with-alg (intbox-drop-logged)
      (let ((#:mod rel bx (intbox-new 16))
            (#:mod rel bb (bytebuf-new 8)))
        (begin
          (println (int->str (intbox-bytes bx)))
          (println (int->str (bytebuf-bytes bb))))))
    (exit 0)))
"#,
        "16\n8\nintbox freed 16\nbytebuf freed 8\n",
    );

    // 3. A `#:mod rel` binding of a type without any `(std:Drop T)` instance is
    //    rejected by the *read-only* group, i.e. by `--check` alone.
    let missing = write(
        "drop_missing.irq",
        r#"
(import std/raw)

(define-type Leaky
  (Leaky [n Int]))

(define [(main) Int]
  (let ((#:mod rel r (Leaky 1)))
    (begin
      (println (int->str (. r n)))
      (exit 0))))
"#,
    );
    let (ok, text) = check(&missing);
    assert!(!ok, "drop_missing: --check accepted a linear binding without a std:Drop instance");
    assert!(text.contains("std:Drop"), "drop_missing: unexpected diagnostic:\n{text}");

    // 4. `#:row ((Ord T))` resolves the passive `compare` method of Int and of
    //    String, and the generic search/sort helpers need no comparator.
    run_case(
        "row_ord",
        r#"
(import std/ord)

(define #:forall (T) #:row ((Ord T))
  [(smaller? [a T] [b T]) Bool]
  (elim (compare a b)
    ((Less) #t)
    ((Equal) #f)
    ((Greater) #f)))

(define [(main) Int]
  (begin
    (println (if (smaller? 1 2) "1" "0"))
    (println (if (smaller? "b" "a") "1" "0"))
    (let ((xs #:of (Vec Int) (vec-new)))
      (begin
        (vec-push! xs 5)
        (vec-push! xs 1)
        (vec-push! xs 3)
        (ord-insertion-sort xs)
        (println (int->str (vec-at xs 0)))
        (println (int->str (ord-bsearch xs 3)))
        (println (int->str (ord-bsearch xs 4)))))
    (exit 0)))
"#,
        "1\n0\n1\n1\n-1\n",
    );

    // 5. `#:row ((Ord T))` is a real *lookup*: a type with no `(Ord T)`
    //    algebra cannot be supplied by the row, and the call is a static error.
    let no_row = write(
        "row_missing.irq",
        r#"
(import std/ord)

(define-type Widget
  (Widget [n Int]))

(define [(main) Int]
  (let ((xs #:of (Vec Widget) (vec-new)))
    (begin
      (vec-push! xs (Widget 1))
      (println (int->str (ord-bsearch xs (Widget 1))))
      (exit 0))))
"#,
    );
    let (ok, text) = check(&no_row);
    assert!(
        !ok,
        "row_missing: --check accepted a generic call whose `(Ord T)` has no instance:\n{text}"
    );
    assert!(text.contains("capability row"), "row_missing: unexpected diagnostic:\n{text}");

    // 6. `IntBox` stores and reloads real `Int` values (heap words), and its
    //    type-indexed drop releases the block at scope exit.
    run_case(
        "intbox_words",
        r#"
(import std/raw)
(import std/box)

(define [(main) Int]
  (begin
    (let ((#:mod rel w (intbox-new 24)))
      (begin
        (println (if (intbox-write-i64 w 0 9001) "1" "0"))
        (println (int->str (intbox-read-i64 w 0)))
        (println (if (intbox-write-i64 w 5 1) "1" "0"))
        (println (int->str (intbox-read-i64 w 2)))))
    (exit 0)))
"#,
        "1\n9001\n0\n0\n",
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// letrec: mutually recursive local join points
// ---------------------------------------------------------------------------

/// `elab-letrec` (Stage 1) must lower `(letrec ...)` to the same local join
/// points Stage 0's `lower_letrec` produces: `even?`/`odd?` call each other
/// through `JOINREC`, both with an explicit `Bool` return type and with the
/// return type omitted (a fresh metavariable constrained by the body).
#[test]
fn selfhost_letrec_mutual_recursion() {
    let dir = scratch("letrec");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");

    // Stage 0 builds the self-hosted compiler (Stage 1).
    let entry = repo_root().join("compiler.irq");
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");

    let src = dir.join("parity.irq");
    fs::write(
        &src,
        r#"
(define [(parity [n Int]) Bool]
  (letrec (([(even? [n Int]) Bool] (if (= n 0) #t (odd? (- n 1))))
           ([(odd? [n Int]) Bool] (if (= n 0) #f (even? (- n 1)))))
    (even? n)))

(define [(parity-infer [n Int]) Bool]
  (letrec (((even? [n Int]) (if (= n 0) #t (odd? (- n 1))))
           ((odd? [n Int]) (if (= n 0) #f (even? (- n 1)))))
    (even? n)))

(define [(main) Int]
  (begin
    (println (int->str (if (parity 0) 1 0)))
    (println (int->str (if (parity 7) 1 0)))
    (println (int->str (if (parity 101) 1 0)))
    (println (int->str (if (parity-infer 8) 1 0)))
    (println (int->str (if (parity-infer 9) 1 0)))
    (exit 0)))
"#,
    )
    .expect("write parity source");

    // Stage 0 reference run.
    let stage0_bin = dir.join("parity_stage0");
    compile_file(&src, &stage0_bin, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed on parity: {err}"));
    let out0 = Command::new(&stage0_bin).output().expect("run stage0 parity");
    assert_eq!(out0.status.code(), Some(0), "stage0 parity crashed");

    // Stage 1 reference run: this is the path through `elab-letrec`.
    let parity_obj = dir.join("parity.o");
    let emit = Command::new(&stage1)
        .arg(&src)
        .arg("--emit-obj")
        .arg("-o")
        .arg(&parity_obj)
        .output()
        .expect("run stage1 --emit-obj on parity");
    assert!(
        emit.status.success(),
        "stage1 --emit-obj failed on parity: stderr={}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let stage1_bin = dir.join("parity_stage1");
    runtime::link_executable(&parity_obj, &runtime_obj, &stage1_bin).expect("link stage1 parity.o");
    let out1 = Command::new(&stage1_bin).output().expect("run stage1 parity");
    assert_eq!(out1.status.code(), Some(0), "stage1 parity crashed");

    let expected = "1\n0\n0\n1\n0\n";
    assert_eq!(String::from_utf8_lossy(&out0.stdout), expected, "stage0 stdout");
    assert_eq!(String::from_utf8_lossy(&out1.stdout), expected, "stage1 stdout");

    let _ = fs::remove_dir_all(&dir);
}

/// The stage-0 driver resolves `std:` / `std/` imports of a program living
/// *outside* this repository through `IRQ_STD_DIR`, `-M <prefix>=<dir>` and a
/// plain `-I` include dir, and `IRQ_RUNTIME_DIR` supplies the prebuilt runtime
/// object.  This is the multi-repo migration contract: an external project never
/// writes a relative path into `irinquia-boot/std/`.
#[test]
fn stage0_resolves_std_imports_and_the_runtime_from_the_environment() {
    let dir = scratch("std-dir");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let std_dir = repo_root().join("std");
    let irq = env!("CARGO_BIN_EXE_irq");

    let slash = dir.join("slash.irq");
    fs::write(
        &slash,
        r#"
(import std/ord)

(define [(main) Int]
  (begin
    (println (int-show 42))
    (exit 0)))
"#,
    )
    .expect("write slash-import program");
    let colon = dir.join("colon.irq");
    fs::write(
        &colon,
        r#"
(import std:ord)

(define [(main) Int]
  (begin
    (println (int-show 7))
    (exit 0)))
"#,
    )
    .expect("write colon-import program");

    // (program, extra compiler args, extra env, expected stdout)
    let cases: [(&Path, Vec<String>, Vec<(&str, String)>, &str); 3] = [
        (&slash, Vec::new(), vec![("IRQ_STD_DIR", std_dir.display().to_string())], "42\n"),
        (&colon, vec!["-M".into(), format!("std={}", std_dir.display())], Vec::new(), "7\n"),
        (&slash, vec!["-I".into(), repo_root().display().to_string()], Vec::new(), "42\n"),
    ];
    for (index, (source, args, envs, expected)) in cases.iter().enumerate() {
        let bin = dir.join(format!("case{index}"));
        let mut command = Command::new(irq);
        // The scratch directory has no `std/`, so only the search path can
        // resolve the import: the fallbacks cannot hide a broken mechanism.
        command.current_dir(&dir).arg(source).arg("-o").arg(&bin);
        for arg in args {
            command.arg(arg);
        }
        for (key, value) in envs {
            command.env(key, value);
        }
        let built = command.output().expect("run irq with a std search path");
        assert!(
            built.status.success(),
            "case {index}: irq rejected {}: {}",
            source.display(),
            String::from_utf8_lossy(&built.stderr)
        );
        let run = Command::new(&bin).output().expect("run the built program");
        assert_eq!(
            run.status.code(),
            Some(0),
            "case {index}: program exited {:?}",
            run.status.code()
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), *expected, "case {index}: stdout");
    }

    // `IRQ_RUNTIME_DIR` names an installed share directory holding
    // `irq_runtime.o`: with it set, no runtime source is written anywhere.
    let share = dir.join("share");
    let runtime_obj = runtime::build_runtime(&share).expect("build irq_runtime.o");
    let with_dir = dir.join("with-runtime-dir");
    let built = Command::new(irq)
        .current_dir(&dir)
        .arg(&slash)
        .arg("-o")
        .arg(&with_dir)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_DIR", &share)
        .env_remove("IRQ_RUNTIME_O")
        .output()
        .expect("run irq with IRQ_RUNTIME_DIR");
    assert!(
        built.status.success(),
        "IRQ_RUNTIME_DIR was not honoured: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = Command::new(&with_dir).output().expect("run the IRQ_RUNTIME_DIR build");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");

    // The same variable must really select that object: a corrupt prebuilt
    // object makes the link fail instead of silently recompiling the runtime.
    fs::write(&runtime_obj, b"not an object file").expect("corrupt the prebuilt runtime");
    let broken = Command::new(irq)
        .current_dir(&dir)
        .arg(&slash)
        .arg("-o")
        .arg(dir.join("with-broken-runtime"))
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_DIR", &share)
        .env_remove("IRQ_RUNTIME_O")
        .output()
        .expect("run irq with a corrupt IRQ_RUNTIME_DIR object");
    assert!(
        !broken.status.success(),
        "a corrupt IRQ_RUNTIME_DIR/irq_runtime.o was ignored; the embedded runtime was rebuilt"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// The `(project ...)` build DSL end to end, driven by the *self-hosted* stage 2.
///
/// A real manifest — `(import std/build)` resolved through `IRQ_STD_DIR` /
/// `-M std=<dir>`, one `(c-obj ...)`, one `(exe ... #:objects ...)` whose root
/// imports a module through the `-M <module-root>=<dir>` flag the DSL derives,
/// one `step` and one `do` — must:
///
/// * print the same deterministic S-expression plan on every `--plan` run,
///   without creating a single artefact,
/// * in exec mode compile the C object, link the executable through
///   `IRQ_LD_EXTRA`, run the step/do thunks, and produce a binary that really
///   prints the module's and the C object's answers.
#[test]
fn selfhost_project_manifest_plans_and_executes() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("project");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let std_dir = root.join("std");
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let build_stage = |compiler: &Path, source: &Path, out: &Path| {
        let output = Command::new(compiler)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "{} --build {} failed: {}",
            compiler.display(),
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // Stage 0 (`irq`) -> stage 1 -> stage 2; the manifest is compiled by the
    // self-hosted stage 2 and the executables by whatever `IRQ` names.
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    build_stage(&stage1, &entry, &stage2);

    // An external project tree: no relative path into this repository, and a
    // manifest literally named `build.irq` (the unit it imports is `std:build`,
    // so the unit lookup must prefer the imported file over the importer).
    let project = dir.join("project");
    let src = project.join("src");
    fs::create_dir_all(&src).expect("create project tree");
    fs::write(
        project.join("build.irq"),
        r#";;; one `(project ...)` manifest, importing the build DSL as `std/build`.
(import std/build)

(project "demo" #:version "0.1.0"
  (c-obj geo #:src "geo.c")
  (exe app #:root "src/app.irq" #:module-root "demo" #:objects (geo))
  (step "smoke" (println "smoke ok"))
  (do (println "do ok")))
"#,
    )
    .expect("write the manifest");
    fs::write(project.join("geo.c"), "long geo_answer(long n) { return n + 40; }\n")
        .expect("write geo.c");
    fs::write(
        src.join("util.irq"),
        r#"(define [(demo-greet [who String]) String]
  (str-concat "hello, " (str-concat who "!")))
"#,
    )
    .expect("write util.irq");
    fs::write(
        src.join("app.irq"),
        r#"(import demo:util)

(extern #:abi C
  [(geo_answer [n Int]) Int])

(define [(main) Int]
  (begin
    (println (demo-greet "irq"))
    (println (int->str (manual-proof "geo_answer only reads its argument"
                          (geo_answer 2))))
    (exit 0)))
"#,
    )
    .expect("write app.irq");

    // Two manifest binaries: one finds the DSL through `IRQ_STD_DIR`, the other
    // through `-M std=<dir>`; both must behave identically.
    let manifest_bins = [
        ("by-env", Vec::new()),
        ("by-flag", vec!["-M".to_string(), format!("std={}", std_dir.display())]),
    ];
    let mut plans: Vec<String> = Vec::new();
    for (name, args) in &manifest_bins {
        let bin = dir.join(format!("manifest-{name}"));
        let mut command = Command::new(&stage2);
        command
            .current_dir(&project)
            .arg("build.irq")
            .arg("--build")
            .arg("-o")
            .arg(&bin)
            .env("IRQ_RUNTIME_O", &runtime_obj);
        if name == &"by-env" {
            command.env("IRQ_STD_DIR", &std_dir);
        } else {
            command.env_remove("IRQ_STD_DIR");
            for arg in args {
                command.arg(arg);
            }
        }
        let built = command.output().expect("compile the manifest with stage2");
        assert!(
            built.status.success(),
            "stage2 rejected the manifest ({name}): {}",
            String::from_utf8_lossy(&built.stderr)
        );

        // `--plan` twice: identical bytes, and no artefact is created.
        let plan = |program: &Path| {
            let out = Command::new(program)
                .current_dir(&project)
                .arg("--plan")
                .env("IRQ", &stage2)
                .env("IRQ_RUNTIME_O", &runtime_obj)
                .output()
                .expect("run the manifest --plan");
            assert!(
                out.status.success(),
                "{name}: --plan failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8_lossy(&out.stdout).into_owned()
        };
        let first = plan(&bin);
        let second = plan(&bin);
        assert_eq!(first, second, "{name}: --plan is not deterministic");
        assert!(!project.join("target").exists(), "{name}: --plan created build artefacts");
        plans.push(first);
    }
    assert_eq!(plans[0], plans[1], "IRQ_STD_DIR and -M std=<dir> disagree");
    let expected_plan = "\
(project \"demo\" \"0.1.0\")
(c-obj \"geo\" \"geo.c\" \"\" \"target/obj/geo.o\")
(exe \"app\" \"src/app.irq\" \"demo\" \"\" \"target/obj/geo.o\" \"\")
(step \"smoke\")
(do)
";
    assert_eq!(plans[0], expected_plan, "unexpected plan");

    // Exec mode: compile the C object, link through `-M demo=src`, run the
    // step/do thunks and leave `target/bin/app`.  The runtime object is found
    // through `IRQ_RUNTIME_DIR`, the way an installed `packages.stage2` does.
    let exec = Command::new(dir.join("manifest-by-env"))
        .current_dir(&project)
        .env("IRQ", &stage2)
        .env("IRQ_RUNTIME_DIR", &dir)
        .env_remove("IRQ_RUNTIME_O")
        .output()
        .expect("run the manifest in exec mode");
    assert!(
        exec.status.success(),
        "exec mode failed: stdout={} stderr={}",
        String::from_utf8_lossy(&exec.stdout),
        String::from_utf8_lossy(&exec.stderr)
    );
    let exec_log = format!(
        "{}{}",
        String::from_utf8_lossy(&exec.stdout),
        String::from_utf8_lossy(&exec.stderr)
    );
    assert!(
        exec_log.contains("cc -c geo.c -o target/obj/geo.o"),
        "exec mode did not compile the C object:\n{exec_log}"
    );
    assert!(
        exec_log.contains("-M demo=src"),
        "exec mode did not pass the module-root flag:\n{exec_log}"
    );
    assert!(exec_log.contains("smoke ok"), "the step did not run:\n{exec_log}");
    assert!(exec_log.contains("do ok"), "the do thunk did not run:\n{exec_log}");
    assert!(project.join("target/obj/geo.o").is_file(), "missing C object");
    let app = project.join("target/bin/app");
    assert!(app.is_file(), "missing linked executable");
    let run = Command::new(&app).output().expect("run the built app");
    assert_eq!(run.status.code(), Some(0), "app exited {:?}", run.status.code());
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "hello, irq!\n42\n",
        "the linked C object or the -M module did not reach the binary"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// This repository's own manifest, `lang/build.irq`, and the exact command
/// sequence `lib.mkIrqApp` runs from `flake.nix`.
///
/// * stage 2 compiles `build.irq` and `--plan` prints the byte-stable plan
///   twice without creating a single artefact in the repository;
/// * stage 0 compiles the same manifest and plans identically: one manifest,
///   two drivers;
/// * the `mkIrqApp` *manifest* branch — a sibling project's `build.irq` is
///   compiled with `irq --build`, the builder is run with `IRQ` /
///   `IRQ_STD_DIR` / `IRQ_RUNTIME_DIR`, and `target/bin/<name>` is installed
///   as `$out/bin/<name>`;
/// * the `mkIrqApp` *single-file* branch — `irq <main> --build -o app` really
///   links.  Without `--build` the self-hosted driver falls back to the
///   parse mode and writes nothing to `-o`, which is the `mkIrqApp` bug this
///   test pins down.
#[test]
fn lang_build_manifest_and_mk_irq_app_sequence() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("mk-irq-app");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let std_dir = root.join("std");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    // Stage 0 (`irq`) -> stage 1 -> stage 2, the way `packages.stage2` is
    // built: `IRQ_RUNTIME_DIR` below is `<dir>`, which holds `irq_runtime.o`.
    let entry = root.join("compiler.irq");
    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");
    let stage2 = dir.join("stage2");
    let bootstrap = Command::new(&stage1)
        .arg(&entry)
        .arg("--build")
        .arg("-o")
        .arg(&stage2)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .env("IRQ_LD_EXTRA", &ld_extra)
        .output()
        .expect("stage1 --build stage2");
    assert!(
        bootstrap.status.success(),
        "stage1 could not build stage2: {}",
        String::from_utf8_lossy(&bootstrap.stderr)
    );

    // The plan of `lang/build.irq`, asserted verbatim: the manifest is the
    // documentation of what this repository builds.
    let expected_plan = r#"(project "irinquia" "0.1.0")
(c-obj "runtime" "runtime/irq_runtime.c" "" "target/obj/runtime.o")
(c-obj "llvm-shim" "runtime/irq_llvm.c" "$(llvm-config --cflags)" "target/obj/llvm-shim.o")
(lib "std" "std" "std" "")
(exe "selfhost" "compiler.irq" "" "" "target/obj/llvm-shim.o" "$(llvm-config --ldflags --libs --system-libs)")
(step "plan")
(step "default")
"#;

    let plan_of = |program: &Path| {
        let out = Command::new(program)
            .current_dir(&root)
            .arg("--plan")
            .output()
            .expect("run the manifest --plan");
        assert!(
            out.status.success(),
            "{} --plan failed: {}",
            program.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    // `target/obj` and `target/bin` belong to the manifest's exec mode; the
    // repository's `target/` is cargo's, so only those two may never appear.
    let artefacts = || (root.join("target/obj").exists(), root.join("target/bin").exists());
    let before = artefacts();

    // (A) stage 2 compiles `build.irq` from the repository root and plans.
    let manifest2 = dir.join("manifest-stage2");
    let built = Command::new(&stage2)
        .current_dir(&root)
        .arg("build.irq")
        .arg("--build")
        .arg("-o")
        .arg(&manifest2)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("stage2 compiles lang/build.irq");
    assert!(
        built.status.success(),
        "stage2 rejected lang/build.irq: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let plan2 = plan_of(&manifest2);
    assert_eq!(plan2, expected_plan, "unexpected stage 2 plan");
    assert_eq!(plan_of(&manifest2), plan2, "--plan is not deterministic");

    // (B) stage 0 compiles the very same manifest and agrees byte for byte.
    let manifest0 = dir.join("manifest-stage0");
    compile_file(&root.join("build.irq"), &manifest0, Options::default())
        .unwrap_or_else(|err| panic!("stage0 failed on lang/build.irq: {err}"));
    assert_eq!(plan_of(&manifest0), plan2, "stage 0 and stage 2 disagree on the plan");

    assert_eq!(artefacts(), before, "--plan created build artefacts in the repository");

    // (C) `mkIrqApp`'s manifest branch, on a sibling project with its own
    // `build.irq`: compile the manifest, run the builder with the packaged
    // compiler's environment, install `target/bin/<name>`.
    let project = dir.join("app");
    let src = project.join("src");
    fs::create_dir_all(&src).expect("create app tree");
    fs::write(
        project.join("build.irq"),
        r#";;; one `(project ...)` manifest for a sibling application.
(import std/build)

(project "tool" #:version "0.1.0"
  (c-obj geo #:src "geo.c")
  (exe tool #:root "src/tool.irq" #:objects (geo))
  (step "done" (println "tool step ok")))
"#,
    )
    .expect("write the manifest");
    fs::write(project.join("geo.c"), "long geo_answer(long n) { return n + 40; }\n")
        .expect("write geo.c");
    fs::write(
        src.join("tool.irq"),
        r#"(extern #:abi C
  [(geo_answer [n Int]) Int])

(define [(main) Int]
  (begin
    (println (int->str (manual-proof "geo_answer only reads its argument"
                          (geo_answer 2))))
    (exit 0)))
"#,
    )
    .expect("write tool.irq");

    // buildPhase: `irq <manifest> --build -o manifest-builder`.
    let builder = project.join("manifest-builder");
    let compiled = Command::new(&stage2)
        .current_dir(&project)
        .arg("build.irq")
        .arg("--build")
        .arg("-o")
        .arg(&builder)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("compile the sibling manifest");
    assert!(
        compiled.status.success(),
        "mkIrqApp's manifest compile failed: {}",
        String::from_utf8_lossy(&compiled.stderr)
    );

    // buildPhase: `IRQ` / `IRQ_STD_DIR` / `IRQ_RUNTIME_DIR` naming the
    // packaged compiler, exactly as `flake.nix` exports them.
    let exec = Command::new(&builder)
        .current_dir(&project)
        .env("IRQ", &stage2)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_DIR", &dir)
        .output()
        .expect("run the sibling manifest");
    assert!(
        exec.status.success(),
        "mkIrqApp's manifest run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&exec.stdout),
        String::from_utf8_lossy(&exec.stderr)
    );
    let exec_log = format!(
        "{}{}",
        String::from_utf8_lossy(&exec.stdout),
        String::from_utf8_lossy(&exec.stderr)
    );
    assert!(exec_log.contains("tool step ok"), "the manifest's step did not run:\n{exec_log}");

    // installPhase: `cp target/bin/<name> $out/bin/<name>`.
    let built_bin = project.join("target/bin/tool");
    assert!(built_bin.is_file(), "missing target/bin/tool");
    let out = dir.join("out");
    fs::create_dir_all(out.join("bin")).expect("create $out/bin");
    fs::copy(&built_bin, out.join("bin/tool")).expect("install target/bin/tool");
    let run = Command::new(out.join("bin/tool")).output().expect("run the installed binary");
    assert_eq!(run.status.code(), Some(0), "tool exited {:?}", run.status.code());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");

    // (D) `mkIrqApp`'s single-file branch: `irq <main> --build -o app` links,
    // and the same command line *without* `--build` is a parse run that
    // creates no `app` at all (so `mkIrqApp`'s install would have failed).
    let single = dir.join("single");
    fs::create_dir_all(&single).expect("create single-file project");
    fs::write(
        single.join("main.irq"),
        r#"(define [(main) Int]
  (begin
    (println "single file ok")
    (exit 0)))
"#,
    )
    .expect("write main.irq");

    let app = single.join("app");
    let linked = Command::new(&stage2)
        .current_dir(&single)
        .arg("main.irq")
        .arg("--build")
        .arg("-o")
        .arg(&app)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("mkIrqApp's single-file build");
    assert!(
        linked.status.success(),
        "irq <main> --build -o app failed: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    assert!(app.is_file(), "--build did not produce the executable");
    let run = Command::new(&app).output().expect("run the single-file app");
    assert_eq!(run.status.code(), Some(0), "app exited {:?}", run.status.code());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "single file ok\n");

    // Without `--build` the self-hosted driver only parses: it exits 0,
    // prints the arena, and never writes the `-o` path.
    let parsed = single.join("parsed");
    let parse = Command::new(&stage2)
        .current_dir(&single)
        .arg("main.irq")
        .arg("-o")
        .arg(&parsed)
        .env("IRQ_STD_DIR", &std_dir)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("mkIrqApp's build without --build");
    assert!(
        parse.status.success(),
        "the parse-only fallback failed: {}",
        String::from_utf8_lossy(&parse.stderr)
    );
    assert!(
        !parsed.exists(),
        "without `--build` the driver wrote {parsed:?} instead of only parsing"
    );
    assert!(
        !String::from_utf8_lossy(&parse.stdout).is_empty(),
        "without `--build` the driver printed nothing (it only parses)"
    );

    let _ = fs::remove_dir_all(&dir);
}

/// The decoupling contract (`selfhost/elab_hook.irq`, `std/elab/*`):
///
/// * the **bare** entry `selfhost/main.irq` installs `elab-none`, so every
///   stdlib surface sugar is rejected as an unknown head;
/// * the **assembled** entry `compiler.irq` installs `elab-entry` over the
///   `std/elab` rule sets, so the same program elaborates.
#[test]
fn bare_selfhost_rejects_stdlib_sugars_assembled_compiler_accepts() {
    let dir = scratch("elab-optin");
    let root = repo_root();

    let bare = dir.join("bare-selfhost");
    compile_file(&root.join("selfhost/main.irq"), &bare, Options::default())
        .unwrap_or_else(|err| panic!("failed to build the bare selfhost: {err}"));
    let assembled = dir.join("assembled-selfhost");
    compile_file(&root.join("compiler.irq"), &assembled, Options::default())
        .unwrap_or_else(|err| panic!("failed to build the assembled selfhost: {err}"));

    // A program that only the stdlib elaboration rules can accept.
    let sugary = dir.join("sugary.irq");
    fs::write(
        &sugary,
        r#"(define [(main) Int]
  (begin
    (when (= 1 1) (println "when-ok"))
    (println (if (and #t #f) "and-ok" "or-not"))
    (println (cond ((= 1 2) "a") (else "cond-ok")))
    (exit 0)))
"#,
    )
    .expect("write sugary.irq");

    // A core-only program both must accept.
    let core = dir.join("core.irq");
    fs::write(
        &core,
        r#"(define [(main) Int]
  (begin (println (if (= 1 1) "core-ok" "no")) (exit 0)))
"#,
    )
    .expect("write core.irq");

    let check = |bin: &Path, src: &Path| -> (bool, String) {
        let out = Command::new(bin).arg(src).arg("--check").output().expect("run selfhost --check");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).to_string()
                + &String::from_utf8_lossy(&out.stderr),
        )
    };

    // The bare compiler accepts core syntax…
    let (ok, text) = check(&bare, &core);
    assert!(ok, "bare selfhost rejected core syntax: {text}");

    // …and rejects every stdlib sugar as an unknown head.
    let (ok, text) = check(&bare, &sugary);
    assert!(
        !ok && text.contains("unknown function when"),
        "bare selfhost must reject `when`: {text}"
    );
    let (ok, text) = check(&bare, &sugary);
    assert!(!ok, "bare selfhost accepted a stdlib program: {text}");

    // The assembled compiler accepts the same program.
    let (ok, text) = check(&assembled, &core);
    assert!(ok, "assembled selfhost rejected core syntax: {text}");
    let (ok, text) = check(&assembled, &sugary);
    assert!(ok, "assembled selfhost must accept the stdlib sugars: {text}");
}

/// `#:elab (...)` — the build system links *only* the requested `std/elab/*`
/// rule sets into a generated compiler entry.
///
/// * `bare` (root `selfhost/main.irq`, no `#:elab`) rejects every stdlib sugar;
/// * `sweet` (`#:elab (sugar)`) accepts `when`/`or` but still rejects `lease`
///   (the `ref` rule set was not requested) and never rewrites `(project …)`.
#[test]
fn build_system_partial_elab_opt_in() {
    let dir = scratch("elab-optin-build");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();

    // The manifest runs with this directory as its cwd, so `selfhost/` and
    // `std/` must be reachable relative to it (`-M selfhost=… -M std=…`).
    for sub in ["selfhost", "std", "runtime"] {
        #[cfg(unix)]
        std::os::unix::fs::symlink(root.join(sub), dir.join(sub))
            .unwrap_or_else(|err| panic!("symlink {sub}: {err}"));
    }

    // `#:elab` is a self-hosted extension: Stage 0's `(project …)` desugarer
    // does not know the keyword, so the manifest is compiled by the assembled
    // compiler (`compiler.irq`), not by Stage 0.
    let full = dir.join("full-selfhost");
    compile_file(&root.join("compiler.irq"), &full, Options::default())
        .unwrap_or_else(|err| panic!("failed to build the assembled selfhost: {err}"));

    fs::write(
        dir.join("build.irq"),
        r#"(import std/build)
(project "elab-partial" #:version "0.1.0"
  (c-obj llvm-shim #:src "runtime/irq_llvm.c" #:cflags "$(llvm-config --cflags)")
  (exe bare #:root "selfhost/main.irq"
        #:objects (llvm-shim)
        #:link-flags "$(llvm-config --ldflags --libs --system-libs)")
  (exe sweet #:root "selfhost/main.irq"
        #:elab (sugar)
        #:objects (llvm-shim)
        #:link-flags "$(llvm-config --ldflags --libs --system-libs)")
  (step "plan" (println "elab-partial ok")))
"#,
    )
    .expect("write manifest");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    // The plan must be byte-identical to a manifest without `#:elab` — the
    // `exe` lines describe the *declared* root, never the generated entry.
    let plan = Command::new(&full)
        .current_dir(&dir)
        .arg("build.irq")
        .arg("--build")
        .arg("-o")
        .arg(dir.join("manifest"))
        .env("IRQ_STD_DIR", root.join("std"))
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("compile manifest");
    assert!(
        plan.status.success(),
        "manifest compile failed: {}{}",
        String::from_utf8_lossy(&plan.stdout),
        String::from_utf8_lossy(&plan.stderr)
    );
    let plan_out = Command::new(dir.join("manifest"))
        .current_dir(&dir)
        .arg("--plan")
        .output()
        .expect("run manifest --plan");
    let plan_text = String::from_utf8_lossy(&plan_out.stdout).to_string();
    assert!(
        plan_text.contains(r#"(exe "sweet" "selfhost/main.irq""#),
        "plan must describe the declared root, not the entry:\n{plan_text}"
    );
    assert!(
        !plan_text.contains("sweet-entry"),
        "plan must not mention the generated entry:\n{plan_text}"
    );

    // Real build: `bare` from `selfhost/main.irq`, `sweet` from the generated
    // `target/sweet-entry.irq` (only `std/elab/sugar` linked in).
    let built = Command::new(dir.join("manifest"))
        .current_dir(&dir)
        .env("IRQ_STD_DIR", root.join("std"))
        .env("IRQ", &full)
        .env("IRQ_RUNTIME_O", &runtime_obj)
        .output()
        .expect("run manifest");
    assert!(
        built.status.success(),
        "manifest build failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let entry = fs::read_to_string(dir.join("target/sweet-entry.irq"))
        .expect("the generated entry must exist");
    assert!(
        entry.contains("(import std:elab:sugar)") && !entry.contains("std:elab:ref"),
        "entry must link only the requested rule sets:\n{entry}"
    );

    let bare = dir.join("target/bin/bare");
    let sweet = dir.join("target/bin/sweet");
    for bin in [&bare, &sweet] {
        assert!(bin.exists(), "{} was not built", bin.display());
    }

    let when = dir.join("when.irq");
    fs::write(
        &when,
        r#"(define [(main) Int]
  (begin (when (= 1 1) (println "w")) (println (if (or #f #f) "o" "n")) (exit 0)))
"#,
    )
    .expect("write when.irq");
    let lease = dir.join("lease.irq");
    fs::write(
        &lease,
        r#"(define [(main) Int]
  (begin (let (((lease r) 0)) (exit 0))))
"#,
    )
    .expect("write lease.irq");

    let check = |bin: &Path, src: &Path| -> (bool, String) {
        let out = Command::new(bin)
            .current_dir(&dir)
            .arg(src)
            .arg("--check")
            .output()
            .expect("run selfhost --check");
        (
            out.status.success(),
            format!(
                "status={:?} stdout={} stderr={}",
                out.status.code(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        )
    };

    // `sugar` only: `when`/`or` accepted, `lease` rejected.
    let (ok, text) = check(&sweet, &when);
    assert!(ok, "`#:elab (sugar)` must accept `when`/`or` (status ok={ok}): {text}");
    let (ok, text) = check(&sweet, &lease);
    assert!(!ok && text.contains("lease"), "`#:elab (sugar)` must reject `lease`: {text}");

    // No `#:elab` at all: everything rejected.
    let (ok, text) = check(&bare, &when);
    assert!(!ok && text.contains("unknown function when"), "bare must reject `when`: {text}");
    let (ok, text) = check(&bare, &lease);
    assert!(!ok, "bare must reject `lease`: {text}");
}

/// HashMap lookups, polymorphic-recursion guard and long-form stress through
/// the self-hosted compiler.  Stage 1 is enough (the guard and the maps are in
/// the selfhost source itself), so the test builds one compiler, then runs the
/// three programs.
#[test]
fn selfhost_hashmap_lookup_and_recursion_guards() {
    let _heavy = heavy_bootstrap_lock();
    let dir = scratch("hmguard");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("compiler.irq");

    let runtime_obj = runtime::build_runtime(&dir).expect("build irq_runtime.c");
    let shim_obj = runtime::build_llvm_shim(&dir).expect("build irq_llvm.c");
    let mut extra = vec![shim_obj.display().to_string()];
    extra.extend(runtime::llvm_link_flags().expect("llvm-config link flags"));
    let ld_extra = extra.join(" ");

    let stage1 = dir.join("stage1");
    compile_file(&entry, &stage1, Options::default()).expect("stage0 builds stage1");

    let build = |source: &Path, out: &Path| {
        let output = Command::new(&stage1)
            .arg(source)
            .arg("--build")
            .arg("-o")
            .arg(out)
            .env("IRQ_RUNTIME_O", &runtime_obj)
            .env("IRQ_LD_EXTRA", &ld_extra)
            .env("IRQ_STD_DIR", root.join("std"))
            .output()
            .expect("run selfhost --build");
        assert!(
            output.status.success(),
            "selfhost --build {} failed: {}{}",
            source.display(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // 1. Hash maps: 1000 growing inserts, lookup, deletion and capacity.
    let hm_src = dir.join("hashmap.irq");
    fs::write(
        &hm_src,
        r#"
(import std/hashmap)

(define [(main) Int]
  (begin
    (let ((m #:of HashMap (hm-new)))
      (begin
        (let loop ((i 0))
          (if (>= i 1000)
              0
              (begin (hm-set! m (int->str i) i) (loop (+ i 1)))))
        (println (int->str (hm-len m)))
        (println (int->str (hm-get-or m "999" (- 0 1))))
        (println (int->str (hm-get-or m "1000" (- 0 1))))
        (println (int->str (hm-cap m)))
        (println (int->str (if (hm-remove! m "999") 1 0)))
        (println (int->str (hm-len m)))))
    (let ((mi #:of IntHashMap (ihm-new)))
      (begin
        (let loop ((i 0))
          (if (>= i 1000)
              0
              (begin (ihm-set! mi i (* i 2)) (loop (+ i 1)))))
        (println (int->str (ihm-get-or mi 777 (- 0 1))))
        (println (int->str (ihm-cap mi)))))
    (exit 0)))
"#,
    )
    .expect("write hashmap source");
    let hm_bin = dir.join("hashmap");
    build(&hm_src, &hm_bin);
    let hm_run = Command::new(&hm_bin).output().expect("run hashmap program");
    assert_eq!(hm_run.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&hm_run.stdout),
        "1000\n999\n-1\n2048\n1\n999\n1554\n2048\n"
    );

    // 2. Polymorphic recursion (`T -> (Wrap T)`) must stop with a diagnostic,
    //    not grow the worklist/stack forever.
    let poly_src = dir.join("polyrec.irq");
    fs::write(
        &poly_src,
        r#"
(define-type #:pub #:forall (T) Wrap
  (WNil)
  (WOne [v T]))

(define #:forall (T) [(bad [x T] [n Int]) Int]
  (if (<= n 0)
      0
      (bad (WOne x) (- n 1))))

(define [(main) Int]
  (begin (println (int->str (bad 0 200))) (exit 0)))
"#,
    )
    .expect("write polyrec source");
    let poly_out = Command::new(&stage1)
        .arg(&poly_src)
        .arg("--check")
        .env("IRQ_STD_DIR", root.join("std"))
        .output()
        .expect("run selfhost --check on polymorphic recursion");
    assert_eq!(poly_out.status.code(), Some(1));
    let poly_text = format!(
        "{}{}",
        String::from_utf8_lossy(&poly_out.stdout),
        String::from_utf8_lossy(&poly_out.stderr)
    );
    assert!(
        poly_text.contains("monomorphization limit reached"),
        "expected the monomorphization diagnostic, got: {poly_text}"
    );

    // 3. A long chain of top-level value defines and a long `begin`: the
    //    parser appends each child in O(1) and the nanopass walks each node
    //    once, so this must finish without super-linear blow-up.
    let mut chain = String::new();
    chain.push_str("(define v0 0)\n");
    for i in 1..300 {
        chain.push_str(&format!("(define v{i} (+ v{} 1))\n", i - 1));
    }
    chain.push_str("(define [(main) Int]\n  (begin\n");
    chain.push_str("    (let ((x 0))\n      (begin\n");
    for _ in 0..200 {
        chain.push_str("        (set! x (+ x 1))\n");
    }
    chain.push_str("        (Unit)))\n");
    chain.push_str("    (println (int->str v299))\n    (exit 0)))\n");
    let chain_src = dir.join("chain.irq");
    fs::write(&chain_src, chain).expect("write chained source");
    let chain_bin = dir.join("chain");
    build(&chain_src, &chain_bin);
    let chain_run = Command::new(&chain_bin).output().expect("run chained program");
    assert_eq!(chain_run.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&chain_run.stdout), "299\n");

    let _ = fs::remove_dir_all(&dir);
}
