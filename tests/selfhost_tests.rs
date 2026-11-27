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

    // 1. Compile `selfhost/main.irq` with Stage 0 (`irq` + LLVM-C shim).
    let selfhost_entry = repo_root().join("selfhost/main.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile selfhost/main.irq: {err}"));

    // 2. Verify `--roundtrip` on `selfhost/main.irq`.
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
(define (fib-rec [n Int]) Int
  (if (<= n 1) n (+ (fib-rec (- n 1)) (fib-rec (- n 2)))))

(define (fac-rec [n Int]) Int
  (if (<= n 1) 1 (* n (fac-rec (- n 1)))))

(define (fib-loop [n Int]) Int
  (let loop (([i Int] 0) ([a Int] 0) ([b Int] 1))
    (if (= i n) a (loop (+ i 1) b (+ a b)))))

(define (fac-loop [n Int]) Int
  (let loop (([i Int] n) ([acc Int] 1))
    (if (<= i 1) acc (loop (- i 1) (* acc i)))))

(define (main) Int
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
    let dir = scratch("stage2");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let root = repo_root();
    let entry = root.join("selfhost/main.irq");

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
            .expect("run selfhost --check on selfhost/main.irq");
        assert!(
            check.status.success(),
            "{} --check selfhost/main.irq failed: {}",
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
    let cases = [
        ("tests/programs/hello.irq", ""),
        ("tests/programs/shapes.irq", ""),
        ("tests/programs/calculator.irq", ""),
        ("tests/programs/modules/main.irq", ""),
        ("tests/programs/pipeline/main.irq", ""),
    ];
    for (index, (relative, _)) in cases.iter().enumerate() {
        let source = root.join(relative);
        let stage0_bin = dir.join(format!("stage0-{index}"));
        compile_file(&source, &stage0_bin, Options::default())
            .unwrap_or_else(|err| panic!("stage0 failed on {relative}: {err}"));
        let stage2_bin = dir.join(format!("stage2-{index}"));
        build(&stage2, &source, &stage2_bin);

        // Real programs may write relative paths (`modules/main.irq` does), so
        // keep each run inside the scratch directory.
        let run0 = Command::new(&stage0_bin)
            .current_dir(&dir)
            .output()
            .expect("run stage0 binary");
        let run2 = Command::new(&stage2_bin)
            .current_dir(&dir)
            .output()
            .expect("run stage2 binary");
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
    }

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

(define (make-cell [tag Int]) Cell
  (Cell tag (str-concat "cell-" (int->str tag)) (vec-new)))

(define (fill! [c Cell] [n Int]) Cell
  (begin
    (vec-push! (. c nums) n)
    (vec-push! (. c nums) (* n 2))
    (vec-push! (. c nums) (+ n 5))
    (vec-set! (. c nums) 2 (+ (vec-at (. c nums) 2) 1))
    c))

(define (describe [c Cell]) String
  (str-concat (str-concat (. c name) ":") (int->str (vec-len (. c nums)))))

(define (has-seven? [c Cell]) Bool
  (let loop (([i Int] 0))
    (if (and (< i (vec-len (. c nums))) (= (vec-at (. c nums) i) 7))
        #t
        (if (< i (vec-len (. c nums))) (loop (+ i 1)) #f))))

(define (tag-ok? [c Cell]) Bool
  (or (>= (. c tag) 900)
      (= (. c tag) 7)
      (< (vec-at (. c nums) 99) 0)))

(define (sum-nums [c Cell]) Int
  (let loop (([i Int] 0) ([acc Int] 0))
    (if (>= i (vec-len (. c nums)))
        acc
        (loop (+ i 1) (+ acc (vec-at (. c nums) i))))))

(define (file-roundtrip [text String]) String
  (begin
    (if (write-file "stage2a-out.txt" text) 0 (exit 1))
    (read-file "stage2a-out.txt")))

(define (main) Int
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
    let out0 = Command::new(&s0_bin)
        .current_dir(&dir)
        .output()
        .expect("run stage0 stage2a");
    assert_eq!(
        out0.status.code(),
        Some(0),
        "stage0 exited {:?}, stderr={}",
        out0.status.code(),
        String::from_utf8_lossy(&out0.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out0.stdout), STAGE2A_EXPECTED);

    // --- Stage 1 (`selfhost`) ---------------------------------------------
    let selfhost_entry = repo_root().join("selfhost/main.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile selfhost/main.irq: {err}"));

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
    runtime::link_executable(&obj, &runtime_obj, &s1_bin)
        .expect("link stage2a-s1.o with runtime");

    let out1 = Command::new(&s1_bin)
        .current_dir(&dir)
        .output()
        .expect("run stage1 stage2a");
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
(define (main) Int
  (begin
    (println (+ 1 "not-an-int"))
    (exit 0)))
"#,
    )
    .expect("write ill-typed source");

    let selfhost_entry = repo_root().join("selfhost/main.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile selfhost/main.irq: {err}"));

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

    let selfhost_entry = repo_root().join("selfhost/main.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile selfhost/main.irq: {err}"));

    // (case, source, expected fragment of the diagnostic)
    let cases: [(&str, &str, &str); 7] = [
        (
            "if-branch",
            r#"
(define (main) Int
  (begin
    (if #t 1 "two")
    (exit 0)))
"#,
            "expected String, found Int",
        ),
        (
            "cond-branch",
            r#"
(define (main) Int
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
(define (main) Int
  (begin
    (elim (Red) ((Red) 1) ((Blue) "two"))
    (exit 0)))
"#,
            "expected String, found Int",
        ),
        (
            "call-too-many",
            r#"
(define (double [x Int]) Int (* x 2))
(define (main) Int
  (begin
    (println (int->str (double 1 2)))
    (exit 0)))
"#,
            "wrong number of arguments: expected 1, got 2",
        ),
        (
            "call-too-few",
            r#"
(define (add2 [a Int] [b Int]) Int (+ a b))
(define (main) Int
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
(define (main) Int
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
(define (main) Int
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
        assert!(
            !stdout.contains("selfhost: ok"),
            "{name}: --check reported ok; stdout:\n{stdout}"
        );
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
(define (double [x Int]) Int (* x 2))
(define (main) Int
  (begin
    (let ((g double))
      (println (int->str (g 21))))
    (exit 0)))
"#,
    )
    .expect("write fn-as-value source");

    let selfhost_entry = repo_root().join("selfhost/main.irq");
    let selfhost_bin = dir.join("selfhost");
    compile_file(&selfhost_entry, &selfhost_bin, Options::default())
        .unwrap_or_else(|err| panic!("failed to compile selfhost/main.irq: {err}"));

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
    assert!(
        stdout.contains("selfhost: ok"),
        "unexpected --check output:\n{stdout}"
    );
    assert!(
        !stdout.contains("unbound identifier"),
        "--check still reports the function value as unbound; stdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}
