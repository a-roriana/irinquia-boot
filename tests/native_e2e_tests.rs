//! End-to-end tests for the native bootstrap pipeline.
//!
//! Every test compiles a real program through `driver` (parse -> lower -> LLVM
//! object -> link with the embedded C runtime) and *runs* the resulting
//! executable, so a green test means the generated machine code works.

#![cfg(feature = "native")]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use irinquia_boot::driver::{Options, compile_file, compile_text};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Run {
    stdout: String,
    stderr: String,
    status: i32,
}

fn scratch(name: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("irq-e2e-{}-{id}-{name}", std::process::id()))
}

/// Compile `main` from `files` (name -> source) and run it.
fn compile_and_run(name: &str, files: &[(&str, &str)], entry: &str, args: &[&str]) -> Run {
    let dir = scratch(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    for (file, source) in files {
        fs::write(dir.join(file), source).expect("write source");
    }
    let executable = dir.join("program");
    let source = files
        .iter()
        .find(|(file, _)| *file == entry)
        .map(|(_, source)| *source)
        .expect("entry file");
    compile_text(&dir, source, &executable, Options::default()).unwrap_or_else(|err| {
        panic!("compilation failed: {err}\n--- {entry} ---\n{source}");
    });
    let output = Command::new(&executable)
        .args(args)
        .current_dir(&dir)
        .output()
        .unwrap_or_else(|err| panic!("cannot run {executable:?}: {err}"));
    let _ = fs::remove_dir_all(&dir);
    Run {
        stdout: String::from_utf8_lossy(&output.stdout).to_string(),
        stderr: String::from_utf8_lossy(&output.stderr).to_string(),
        status: output.status.code().unwrap_or(-1),
    }
}

const HELLO: &str = include_str!("programs/hello.irq");
const SHAPES: &str = include_str!("programs/shapes.irq");
const EFFECTS: &str = include_str!("programs/effects.irq");
const RESUME: &str = include_str!("programs/resume.irq");
const HOST: &str = include_str!("programs/host.irq");
const CALCULATOR: &str = include_str!("programs/calculator.irq");
const FRONTEND: &str = include_str!("programs/frontend.irq");
const PIPELINE_TEXT: &str = include_str!("programs/pipeline/text.irq");
const PIPELINE_MAIN: &str = include_str!("programs/pipeline/main.irq");
const MODULE_UTIL: &str = include_str!("programs/modules/util.irq");
const MODULE_MAIN: &str = include_str!("programs/modules/main.irq");

#[test]
fn runs_strings_and_the_c_runtime() {
    let run = compile_and_run("hello", &[("hello.irq", HELLO)], "hello.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "hello, n=41\ndone\n");
}

#[test]
fn runs_adts_elim_loops_and_set_bang() {
    let run = compile_and_run("shapes", &[("shapes.irq", SHAPES)], "shapes.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    // 12 (circle), 12 (rect), 55 (sum 1..10), then the Point set!/projection.
    assert_eq!(run.stdout, "12\n12\n55\n7\n2\n7,2\n");
}

#[test]
fn runs_cross_function_effects() {
    let run = compile_and_run("effects", &[("effects.irq", EFFECTS)], "effects.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "[log] hello (a)\n[log] hello (b)\nafter\n");
}

#[test]
fn runs_resumed_effect_values_recursion_and_references() {
    let run = compile_and_run("resume", &[("resume.irq", RESUME)], "resume.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    // 60: two stepped effect calls resumed with `step * 10`.
    assert_eq!(run.stdout, "60\n15\n41\n42\n42\n");
}

#[test]
fn runs_vector_and_string_host_primitives_with_named_algebras() {
    let run = compile_and_run("host", &[("host.irq", HOST)], "host.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "2\n1\n42\naudit: hello\n6\nwhen-ok\n99\n");
}

#[test]
fn runs_an_arena_calculator_with_adts_elim_vectors_and_recursion() {
    let run =
        compile_and_run("calculator", &[("calculator.irq", CALCULATOR)], "calculator.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    // Left-associative +/* over an arena of node kinds.
    assert_eq!(run.stdout, "nodes=5\n9\nnodes=3\n100\nnodes=1\n7\n");
}

#[test]
fn runs_multi_module_programs_with_io_and_cli_args() {
    let run = compile_and_run(
        "modules",
        &[("util.irq", MODULE_UTIL), ("main.irq", MODULE_MAIN)],
        "main.irq",
        &["extra-arg"],
    );
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "42\nababab\n2\nwritten by irq\n\nfound\n");
}

#[test]
fn runs_the_protocol_generics_and_extern_frontend() {
    let run = compile_and_run("frontend", &[("frontend.irq", FRONTEND)], "frontend.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    // ok 5: the 4-state protocol answered `begin-parse` with strlen("hello").
    // err 0: the `fail` effect left the with-alg from inside the handler.
    assert_eq!(run.stdout, "ok 5\nerr 0\npair 42\nor-else 99\nlen 4\n");
}

#[test]
fn runs_keyword_arguments_vectors_and_file_io_across_modules() {
    let run = compile_and_run(
        "pipeline",
        &[("text.irq", PIPELINE_TEXT), ("main.irq", PIPELINE_MAIN)],
        "main.irq",
        &[],
    );
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "alpha/beta\nalpha/beta/gamma\nfirst=hello\nx-y\n");
}

/// Regression: a multi-binding `let` whose initializers open basic blocks
/// (`if` / `cond`) must keep the earlier bindings live across the join.
///
/// The lowerer used to evaluate every initializer before binding any name, so a
/// block-local `ValueId` from an earlier initializer went stale as soon as a
/// later one entered a join block: `a` silently read `b`'s value (`BB|BB`), or
/// codegen rejected an instruction id from a block it no longer belonged to.
#[test]
fn runs_multi_binding_let_with_block_opening_initializers() {
    let source = r#"
        (define [(pick [c Bool] [x String] [y String]) String]
          (if c x y))

        (define [(main) Int]
          (let ((a #:of String (if #t "AA" "XX"))
                (b #:of String (if #t "BB" "YY")))
            (print a) (print "|") (println b))
          (let ((a #:of String (cond (#t "AA") (else "XX")))
                (b #:of String (cond (#t "BB") (else "YY")))
                (c #:of String (pick #t "CC" "ZZ")))
            (print a) (print "|") (print b) (print "|") (println c))
          ;; A literal initializer followed by a block-opening one used to
          ;; produce invalid IR ("unknown instruction result").
          (let ((a #:of String "PP")
                (b #:of String (if #t "QQ" "RR")))
            (print a) (print "|") (println b))
          (let ((n #:of Int (if #t 1 9))
                (m #:of Int (if #f 2 8))
                (k #:of Int (+ 10 20)))
            (print-int n) (print "|") (print-int m) (print "|")
            (print-int k) (println ""))
          (exit 0))
    "#;
    let run = compile_and_run("multi_let", &[("multi_let.irq", source)], "multi_let.irq", &[]);
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "AA|BB\nAA|BB|CC\nPP|QQ\n1|8|30\n");
}

#[test]
fn reports_a_compile_error_for_unlowered_forms() {
    let dir = scratch("errors");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let source = "(define (main) Int (transit! x))";
    let err = compile_text(&dir, source, &dir.join("program"), Options::default())
        .expect_err("transit! is not lowered yet");
    assert!(err.contains("transit!"), "{err}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn runs_a_program_written_with_brackets_only() {
    // `(...)` and `[...]` are strictly equivalent (`docs/syntax.md`
    // §Delimiters), so a program may be written with brackets alone; `#:of`
    // carries the value/binding annotations and the return type may sit inline
    // in the header of either style.
    let source = r#"
[define-type Pair [Pair [left Int] [right Int]]]

[define factor #:of Int 7]

[define [(scale [p Pair]) Int]
  [+ [* [. p left] factor] [. p right]]]

[define [(main) Int]
  [begin
    [println [int->str [scale [Pair 3 4]]]]
    [println [int->str factor]]
    [exit 0]]]
"#;
    let run = compile_and_run(
        "brackets_only",
        &[("brackets_only.irq", source)],
        "brackets_only.irq",
        &[],
    );
    assert_eq!(run.status, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "25\n7\n");
}

/// Stage-0 (Rust bootstrap) coverage for the standard-library hash maps and
/// for the monomorphisation depth guard.  The guard must produce a diagnostic
/// instead of overflowing the stack on polymorphic recursion.
#[test]
fn stage0_hashmap_and_polymorphic_recursion_guard() {
    let dir = scratch("stage0-hmguard");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let opts = || Options {
        module_paths: vec![("std".to_string(), std_dir.clone())],
        ..Options::default()
    };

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
          (if (>= i 200)
              0
              (begin (hm-set! m (int->str i) i) (loop (+ i 1)))))
        (println (int->str (hm-len m)))
        (println (int->str (hm-get-or m "199" (- 0 1))))
        (println (int->str (hm-get-or m "200" (- 0 1))))
        (println (int->str (if (hm-remove! m "199") 1 0)))
        (println (int->str (hm-len m)))))
    (let ((mi #:of IntHashMap (ihm-new)))
      (begin
        (let loop ((i 0))
          (if (>= i 200)
              0
              (begin (ihm-set! mi i (* i 3)) (loop (+ i 1)))))
        (println (int->str (ihm-get-or mi 100 (- 0 1))))))
    (exit 0)))
"#,
    )
    .expect("write hashmap source");
    let hm_bin = dir.join("hashmap");
    compile_file(&hm_src, &hm_bin, opts()).unwrap_or_else(|err| panic!("stage0 hashmap: {err}"));
    let hm_run = Command::new(&hm_bin).output().expect("run stage0 hashmap");
    assert_eq!(hm_run.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&hm_run.stdout), "200\n199\n-1\n1\n199\n300\n");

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
    let poly_bin = dir.join("polyrec");
    let err = compile_file(&poly_src, &poly_bin, opts())
        .expect_err("stage0 must reject polymorphic recursion");
    assert!(
        format!("{err}").contains("monomorphization limit reached"),
        "unexpected stage0 error: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}
