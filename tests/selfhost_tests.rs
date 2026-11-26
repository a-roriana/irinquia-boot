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
