//! End-to-end tests for the native bootstrap pipeline:
//! `irinquia source -> parse -> lower -> IrMod -> LLVM IR (verified)`.
//!
//! Every test runs `LlvmBackend::emit_ir`, which verifies the generated LLVM
//! module before printing it, so a green test also means the emitted IR is
//! structurally valid.

#![cfg(feature = "native")]

use irinquia_boot::{
    ir::Backend,
    llvm::LlvmBackend,
    lower::lower_program,
    parse::parse,
    util::{Symbol, SymbolCons},
};

/// Lower and emit LLVM IR, panicking with the lower error on failure.
fn emit(src: &str) -> String {
    match try_emit(src) {
        Ok(ir) => ir,
        Err(err) => panic!("lowering failed: {err}\n--- program ---\n{src}"),
    }
}

fn try_emit(src: &str) -> Result<String, String> {
    let mut symbols = SymbolCons::new();
    let root: Symbol = symbols.mk("root".to_string());
    let forms = parse(src, &mut symbols)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|err| err.to_string())?;
    let lowered = lower_program(&mut symbols, &[root], &forms).map_err(|err| err.to_string())?;
    let mut backend = LlvmBackend::new(symbols, lowered.kinds);
    backend.mk_mod(vec![root], lowered.module).map_err(|err| format!("{err:?}"))?;
    backend.emit_ir().map_err(|err| err.to_string())
}

/// Expect the lowering (or codegen) step to fail with a message containing `needle`.
fn expect_error(src: &str, needle: &str) {
    match try_emit(src) {
        Ok(ir) => panic!("expected an error containing {needle:?}, got:\n{ir}"),
        Err(err) => assert!(
            err.contains(needle),
            "expected an error containing {needle:?}, got: {err}"
        ),
    }
}

// ---------------------------------------------------------------------------
// Literals, functions, arithmetic
// ---------------------------------------------------------------------------

#[test]
fn lowers_a_constant_function() {
    let ir = emit("(define (answer) Int 42)");
    assert!(ir.contains("define i64 @\"root::answer\"()"));
    assert!(ir.contains("ret i64 42"));
}

#[test]
fn lowers_arithmetic_and_comparison() {
    let ir = emit(
        r#"
        (define [(add [a Int] [b Int]) Int] (+ a b))
        (define [(less [a Int] [b Int]) Bool] (< a b))
        (define [(blend [a Float] [b Float]) Float] (+ (* a b) (- b a)))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::add\"(i64 %"));
    assert!(ir.contains("add i64"));
    assert!(ir.contains("define i1 @\"root::less\"(i64 %"));
    assert!(ir.contains("icmp slt i64"));
    assert!(ir.contains("define double @\"root::blend\"(double %"));
    assert!(ir.contains("fmul double"));
    assert!(ir.contains("fsub double"));
}

#[test]
fn lowers_if_begin_and_let() {
    let ir = emit(
        r#"
        (define [(max-of [a Int] [b Int]) Int]
          (let ((big #:of Int 0))
            (begin
              (if (> a b)
                  (set! big a)
                  (set! big b))
              big)))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::max-of\""));
    assert!(ir.contains("icmp sgt i64"));
    assert!(ir.contains("br i1"));
}

#[test]
fn lowers_sequential_let_bindings() {
    let ir = emit(
        r#"
        (define [(step [x Int]) Int]
          (let ((a #:of Int (+ x 1))
                (b #:of Int (+ a 1)))
            b))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::step\""));
    // Each initializer sees the previous binding, so both additions lower.
    assert_eq!(ir.matches("add i64").count(), 2, "{ir}");
}

// ---------------------------------------------------------------------------
// define-type, construction, projection, elim
// ---------------------------------------------------------------------------

#[test]
fn lowers_product_type_construction_and_projection() {
    let ir = emit(
        r#"
        (define-type Point (Point [x Int] [y Int]))
        (define [(point-x [p Point]) Int] (. p x))
        (define [(origin) Point] (Point 1 2))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::point-x\"({ i64, i64 } %"));
    assert!(ir.contains("extractvalue"));
    assert!(ir.contains("{ i64, i64 }"));
    // Constant aggregates are folded by LLVM; the constructor still lowered.
    assert!(ir.contains("{ i64 1, i64 2 }"), "{ir}");
}

#[test]
fn lowers_coproduct_construction_and_elim() {
    let ir = emit(
        r#"
        (define-type Option (None) (Some [value Int]))
        (define [(wrap [v Int]) Option] (Some v))
        (define [(unwrap-or [v Option] [fallback Int]) Int]
          (elim v
            ((None) fallback)
            ((Some value) value)))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::unwrap-or\""));
    assert!(ir.contains("{ i8, [8 x i8] }"), "{ir}");
    assert!(ir.contains("switch i8"));
    assert!(ir.contains("extractvalue"));
    assert!(ir.contains("insertvalue"));
}

#[test]
fn lowers_product_elim_as_direct_projection() {
    let ir = emit(
        r#"
        (define-type Point (Point [x Int] [y Int]))
        (define [(sum [p Point]) Int]
          (elim p
            ((Point x y) (+ x y))))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::sum\""));
    assert_eq!(ir.matches("extractvalue").count(), 2);
}

// ---------------------------------------------------------------------------
// Local control: named let, letrec, lambdas
// ---------------------------------------------------------------------------

#[test]
fn lowers_named_let_as_a_loop() {
    let ir = emit(
        r#"
        (define [(countdown [n Int]) Int]
          (let loop ((i #:of Int n) (acc #:of Int 0))
            (if (= i 0)
                acc
                (loop (- i 1) (+ acc i)))))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::countdown\""));
    // The loop is a local block graph: no recursive call, just branches.
    assert!(!ir.contains("call i64 @\"root::countdown\""));
    assert!(ir.contains("icmp eq i64"), "{ir}");
}

#[test]
fn lowers_letrec_as_tail_call_blocks() {
    let ir = emit(
        r#"
        (define [(parity [n Int]) Bool]
          (letrec (([(even? [n Int]) Bool] (if (= n 0) #t (odd? (- n 1))))
                   ([(odd? [n Int]) Bool] (if (= n 0) #f (even? (- n 1)))))
            (even? n)))
        "#,
    );
    assert!(ir.contains("define i1 @\"root::parity\""));
    assert!(ir.contains("phi i1 [ true"), "{ir}");
    assert!(ir.contains("phi i1 [ false"), "{ir}");
}

#[test]
fn lowers_lambda_with_captures() {
    let ir = emit(
        r#"
        (define [(apply-add [x Int]) Int]
          ((lambda ([y Int]) (+ x y)) 7))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::apply-add\""));
    assert!(ir.contains("__closure_"));
    assert!(ir.contains("closure.env"));
    assert!(ir.contains("closure.fn"));
}

#[test]
fn lowers_top_level_value_thunks() {
    let ir = emit(
        r#"
        (define answer #:of Int 42)
        (define [(use-answer) Int] (+ answer 1))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::answer\"()"));
    assert!(ir.contains("call i64 @\"root::answer\"()"));
}

// ---------------------------------------------------------------------------
// Surface sugar
// ---------------------------------------------------------------------------

#[test]
fn lowers_threading_and_doto_sugar() {
    let ir = emit(
        r#"
        (define [(inc [x Int]) Int] (+ x 1))
        (define [(double [x Int]) Int] (* x 2))
        (define [(both [x Int]) Int] (-> x (inc) (double)))
        (define [(cascade [x Int]) Int] (doto x (inc)))
        "#,
    );
    assert!(ir.contains("call i64 @\"root::inc\""));
    assert!(ir.contains("call i64 @\"root::double\""));
}

#[test]
fn lowers_conditional_sugar() {
    let ir = emit(
        r#"
        (define [(classify [x Int]) Int]
          (when (< x 0) (abort-process x))
          (cond ((= x 0) 10)
                ((= x 1) 20)
                (else 30)))
        (define [(both-true [a Bool] [b Bool]) Bool] (and a b))
        (define [(either [a Bool] [b Bool]) Bool] (or a b))
        (define [(inverted [a Bool]) Bool] (not a))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::classify\""));
    assert!(ir.contains("define i1 @\"root::both-true\""));
    assert!(ir.contains("define i1 @\"root::either\""));
    assert!(ir.contains("define i1 @\"root::inverted\""));
    assert!(ir.contains("unreachable"));
}

// ---------------------------------------------------------------------------
// References
// ---------------------------------------------------------------------------

#[test]
fn lowers_basic_reference_operations() {
    let ir = emit(
        r#"
        (define [(bump [x Int]) Int]
          (let ((slot #:of (Ref Int) (.&! x)))
            (set! (&* slot) (+ (get (&* slot)) 1))
            (replace (&* slot) 0)))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::bump\""));
    assert!(ir.contains("malloc"));
    assert!(ir.contains("store i64"));
    assert!(ir.contains("load i64"));
}

// ---------------------------------------------------------------------------
// Diagnostics for unsupported forms
// ---------------------------------------------------------------------------

#[test]
fn rejects_forms_that_are_not_lowered_yet() {
    expect_error("(define (f [x Int]) Int (ref:proj x y))", "not allowed here");
    expect_error("(define (f [x Int]) Int (transit! x))", "not allowed here");
    expect_error(
        "(define (f [x Int]) Int (call/alg (nope x) ((k) x)))",
        "unknown effect",
    );
    // `Point` is not declared, so its layout is unknown.
    expect_error("(define (f [p Point]) Int (. p x))", "projection");
}

#[test]
fn rejects_bare_unit_literals_and_accepts_the_unit_constructor() {
    expect_error("(define [(main) Int] ())", "bare ()");
    expect_error("(define [(main) Int] [])", "bare ()");
    let ir = emit("(define [(main) Unit] (Unit))");
    assert!(ir.contains("define void @\"root::main\"()"), "{ir}");
}

#[test]
fn requires_annotations_where_a_layout_is_needed() {
    // `x` has no type, so the addition result cannot be laid out.
    expect_error("(define (f [x]) Int (+ x 1))", "add an annotation");
}

// ---------------------------------------------------------------------------
// Erased annotations and module prelude forms
// ---------------------------------------------------------------------------

#[test]
fn erases_annotations_and_region_forms() {
    let ir = emit(
        r#"
        (module my:mod #:no-prelude)
        (export add)
        (define #:pub #:forall ([T (Ord T)]) #:row ((Logger))
            [(add [a Int] [b Int]) Int]
          (end-reg (min-reg)
            (manual-proof "annotated sum" (: (+ a b) Int))))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::add\"(i64 %"));
    assert!(ir.contains("add i64"));
}

#[test]
fn accepts_the_typing_forms_used_by_bootstrap_sources() {
    // `#:forall`, `#:mod`, `(Ref ...)` annotations and `(min-reg)` regions are
    // parsed and erased; only the layout survives.
    let ir = emit(
        r#"
        (define-type #:pub #:opaque #:mod lin #:forall (T) Box (Box [inner Int]))
        (define [(box-open [b (Box Int)]) Int]
          (elim b ((Box inner) (: inner Int))))
        "#,
    );
    assert!(ir.contains("define i64 @\"root::box-open\""));
    assert!(ir.contains("extractvalue"));
}

// ---------------------------------------------------------------------------
// `(...)` / `[...]` equivalence and `#:of` annotations
// ---------------------------------------------------------------------------

#[test]
fn paren_and_bracket_delimiters_lower_to_the_same_ir() {
    // The same program spelled with `(...)` only and with `[...]` only: the
    // delimiter pair never reaches the AST (`docs/syntax.md` §Delimiters), so
    // both spellings must emit byte-identical IR.
    let paren = emit(
        r#"
        (define ((add2 (a Int)) Int) (+ a 2))
        (define ((main) Int) (add2 40))
        "#,
    );
    let bracket = emit(
        r#"
        [define [(add2 [a Int]) Int] [+ a 2]]
        [define [(main) Int] [add2 40]]
        "#,
    );
    assert_eq!(paren, bracket);
}

#[test]
fn an_inline_return_type_is_the_same_in_either_delimiter_pair() {
    // `((f x) Ret)` and `[(f x) Ret]` are the same header: which one it is
    // depends on the shape (the target's first child is a list), never on the
    // brackets.
    let inline_paren = emit("(define ((inc1 (x Int)) Int) (+ x 1))");
    let inline_bracket = emit("(define [(inc1 [x Int]) Int] (+ x 1))");
    assert_eq!(inline_paren, inline_bracket);
    // …and a bare header may spell the return type before the body instead.
    let bare_paren = emit("(define (inc1 (x Int)) Int (+ x 1))");
    assert_eq!(inline_paren, bare_paren);
}

#[test]
fn a_value_define_annotates_its_type_with_hash_of() {
    let with_of = emit("(define answer #:of Int 42)");
    let inferred = emit("(define answer 42)");
    assert_eq!(with_of, inferred);
    let bracket = emit("[define answer #:of Int 42]");
    assert_eq!(with_of, bracket);
}

#[test]
fn rejects_hash_of_in_parameter_lists() {
    // `#:of` annotates a binding, never a parameter: reading it positionally
    // would silently drop the type (`x` would become `RawPtr`).
    expect_error(
        "(define [(f [x #:of Int]) Int] x)",
        "`#:of` is not a parameter annotation",
    );
    expect_error(
        "(define [(main) Int] ((lambda ([y #:of Int]) y) 1))",
        "`#:of` is not a parameter annotation",
    );
    expect_error(
        "(define [(main) Int] (letrec (([(g [z #:of Int]) Int] z)) (g 1)))",
        "`#:of` is not a parameter annotation",
    );
    // Signature and extern parameters take the same positional annotation.
    expect_error(
        "(define-sig S [#:effect (op [a #:of Int]) Unit])",
        "`#:of` is not a parameter annotation",
    );
    expect_error(
        "(extern #:abi C [(strlen [s #:of String]) Int])",
        "`#:of` is not a parameter annotation",
    );
}

#[test]
fn rejects_hash_of_in_field_declarations() {
    expect_error(
        "(define-type P (P [x #:of Int]))",
        "`#:of` is not a field annotation",
    );
}

#[test]
fn rejects_hash_of_without_a_type() {
    expect_error(
        "(define [(main) Int] (let ((x #:of)) 1))",
        "malformed `#:of` binding",
    );
    // A top-level value define whose `#:of` has no type is an error too (it
    // used to silently become "no annotation, no value").
    expect_error("(define x #:of)", "`#:of` needs a type");
}

#[test]
fn names_the_removed_bracketed_let_annotation() {
    // `([x Int] 1)` keeps parsing as a list (equivalence is total), so the error
    // has to explain what it used to mean.
    expect_error(
        "(define [(main) Int] (let (([x Int] 1)) (+ x 1)))",
        "bracketed type annotations were removed",
    );
}
