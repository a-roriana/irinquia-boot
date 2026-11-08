//! Integration tests for the irinquia image runtime (the GC evaluator world).
//!
//! Each test drives the surface syntax from `docs/syntax.typ` through
//! `Interp::eval_str` and checks the resulting runtime value or error.

use irinquia_boot::{
    image::{EvalError, Interp, Value},
    parse::parse,
};

fn eval(interp: &mut Interp, src: &str) -> Value {
    match interp.eval_str(src) {
        Ok(value) => value,
        Err(err) => panic!("evaluation failed: {err}\n--- program ---\n{src}"),
    }
}

fn int(interp: &mut Interp, src: &str) -> i64 {
    match eval(interp, src) {
        Value::Int(n) => n,
        other => panic!(
            "expected Int, got {} ({other:?})\n--- program ---\n{src}",
            interp.display(&other)
        ),
    }
}

fn float(interp: &mut Interp, src: &str) -> f64 {
    match eval(interp, src) {
        Value::Float(f) => f,
        other => panic!("expected Float, got {}", interp.display(&other)),
    }
}

fn err(interp: &mut Interp, src: &str) -> EvalError {
    match interp.eval_str(src) {
        Ok(value) => panic!(
            "expected an error, got {} ({value:?})\n--- program ---\n{src}",
            interp.display(&value)
        ),
        Err(err) => err,
    }
}

// ---------------------------------------------------------------------------
// Lexical conventions, literals, and delimiters
// ---------------------------------------------------------------------------

#[test]
fn lexer_supports_all_documented_literals() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "42"), 42);
    assert_eq!(int(&mut interp, "-42"), -42);
    assert_eq!(int(&mut interp, "#x1F"), 31);
    assert_eq!(int(&mut interp, "#b101010"), 42);
    assert_eq!(int(&mut interp, "#o755"), 493);
    assert_eq!(float(&mut interp, "3.14159"), 3.14159);
    assert_eq!(float(&mut interp, "1.0e10"), 1.0e10);
    assert!(matches!(eval(&mut interp, "#t"), Value::Bool(true)));
    assert!(matches!(eval(&mut interp, "#f"), Value::Bool(false)));
    assert_eq!(eval(&mut interp, "#\\a"), Value::Char('a'));
    assert_eq!(eval(&mut interp, "#\\space"), Value::Char(' '));
    assert_eq!(eval(&mut interp, "#\\newline"), Value::Char('\n'));
    assert_eq!(eval(&mut interp, "#\\x0041"), Value::Char('A'));
    assert_eq!(eval(&mut interp, "\"hi\\nthere\""), Value::String("hi\nthere".to_string()));
}

#[test]
fn parentheses_and_brackets_are_interchangeable() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "[+ 1 [* 2 3]]"), 7);
    assert_eq!(int(&mut interp, "(+ 1 [* 2 3])"), 7);
    assert_eq!(
        int(&mut interp, "(define (add3 [a Int] [b Int] [c Int]) Int (+ a b c)) (add3 1 2 3)"),
        6
    );
}

#[test]
fn comments_are_ignored() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "; line comment\n(+ 1 2)"), 3);
    assert_eq!(int(&mut interp, "#;(discard me) 5"), 5);
    assert_eq!(int(&mut interp, "(+ 1 #;(discard) 2)"), 3);
    assert_eq!(int(&mut interp, "#| block #| nested |# done |# 6"), 6);
    assert_eq!(int(&mut interp, "(+ 1 #| block |# 2)"), 3);
}

#[test]
fn mismatched_delimiters_are_rejected() {
    let mut symbols = irinquia_boot::SymbolCons::new();
    let result: Vec<_> = parse("(+ 1 2]", &mut symbols).collect();
    assert!(result.iter().any(Result::is_err));
}

#[test]
fn quote_produces_data() {
    let mut interp = Interp::new();
    let value = eval(&mut interp, "'(1 two #t)");
    assert_eq!(interp.display(&value), "(1 two #t)");
}

// ---------------------------------------------------------------------------
// Core evaluator: arithmetic, conditionals, bindings, recursion
// ---------------------------------------------------------------------------

#[test]
fn arithmetic_and_comparisons() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "(+ 1 2 3 4)"), 10);
    assert_eq!(int(&mut interp, "(- 10 3 2)"), 5);
    assert_eq!(int(&mut interp, "(- 5)"), -5);
    assert_eq!(int(&mut interp, "(* 2 3 4)"), 24);
    assert_eq!(int(&mut interp, "(/ 9 2)"), 4);
    assert_eq!(int(&mut interp, "(rem 9 2)"), 1);
    assert_eq!(int(&mut interp, "(min 3 1 2)"), 1);
    assert_eq!(int(&mut interp, "(max 3 1 2)"), 3);
    assert_eq!(int(&mut interp, "(abs -7)"), 7);
    assert!(matches!(eval(&mut interp, "(< 1 2 3)"), Value::Bool(true)));
    assert!(matches!(eval(&mut interp, "(= 2 2)"), Value::Bool(true)));
    assert!(matches!(eval(&mut interp, "(= 2 3)"), Value::Bool(false)));
    assert_eq!(float(&mut interp, "(+ 1 2.5)"), 3.5);
}

#[test]
fn if_requires_boolean_conditions() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "(if #t 1 2)"), 1);
    assert_eq!(int(&mut interp, "(if #f 1 2)"), 2);
    assert!(matches!(err(&mut interp, "(if 1 2 3)"), EvalError::Type(_)));
}

#[test]
fn let_and_named_let() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "(let ((x 10) (y 20)) (+ x y))"), 30);
    assert_eq!(int(&mut interp, "(let (([x Int] 2) ([y Int] 3)) (* x y))"), 6);
    // Named let must be tail recursive and run in bounded frame space.
    let fib = r#"
        (define (fib n)
          (let loop (([a Int] 0) ([b Int] 1) ([k Int] n))
            (if (= k 0) a (loop b (+ a b) (- k 1)))))
        (fib 50)
    "#;
    assert_eq!(int(&mut interp, fib), 12586269025);
}

#[test]
fn recursive_functions() {
    let mut interp = Interp::new();
    let src = r#"
        (define (fact [n Int]) Int
          (if (= n 0) 1 (* n (fact (- n 1)))))
        (fact 10)
    "#;
    assert_eq!(int(&mut interp, src), 3628800);
}

#[test]
fn closures_capture_their_environment() {
    let mut interp = Interp::new();
    let src = r#"
        (define (make-adder [x Int]) (lambda ([y Int]) (+ x y)))
        (define add10 (make-adder 10))
        (add10 32)
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn set_reassigns_globals() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 1)
        (set! x 100)
        x
    "#;
    assert_eq!(int(&mut interp, src), 100);
}

// ---------------------------------------------------------------------------
// Sum-of-products ADTs and elim
// ---------------------------------------------------------------------------

#[test]
fn product_types_and_elim() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point
          (Point [x Int32] [y Int32]))
        (define (point-sum [p Point]) Int
          (elim p ((Point x y) (+ x y))))
        (point-sum (Point 10 32))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn abbreviated_tuple_structs() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type (Point3D [Int32] [Int32] [Int32]))
        (define-type (record [Int32] [Int]))
        (+ (elim (Point3D 1 2 3) ((Point3D a b c) (+ a b c)))
           (elim (record 4 5) ((record a b) (* a b))))
    "#;
    // 1+2+3 + 4*5 = 26
    assert_eq!(int(&mut interp, src), 26);
}

#[test]
fn coproducts_and_elim() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type (Option T)
          (None)
          (Some [value T]))
        (define (unwrap-or [opt (Option Int)] [default Int]) Int
          (elim opt
            ((Some v) v)
            ((None) default)))
        (+ (unwrap-or (Some 41) 0)
           (unwrap-or (None) 1))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn elim_rejects_non_exhaustive_matches() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type (Option T) (None) (Some [value T]))
        (elim (Some 1) ((None) 0))
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Type(_)));
}

#[test]
fn labelled_constructor_arguments() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point (Point [x Int] [y Int]))
        (. (Point #:y 20 #:x 22) x)
    "#;
    assert_eq!(int(&mut interp, src), 22);
}

// ---------------------------------------------------------------------------
// References: borrowing, reborrowing, get/replace/set!
// ---------------------------------------------------------------------------

#[test]
fn exclusive_borrow_mutates_the_binding() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 10)
        (define r (&! x))
        (set! r 20)
        [+ (get r) x]
    "#;
    assert_eq!(int(&mut interp, src), 40);
}

#[test]
fn replace_returns_the_previous_value() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 1)
        (define r (&! x))
        (+ (replace r 10) x)
    "#;
    assert_eq!(int(&mut interp, src), 11);
}

#[test]
fn shared_borrows_are_read_only() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 5)
        (define view (& x))
        (get view)
    "#;
    assert_eq!(int(&mut interp, src), 5);
    let mut interp = Interp::new();
    let src = r#"
        (define x 5)
        (define view (& x))
        (set! view 6)
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::ImmutableReference));
}

#[test]
fn reborrow_coercions_are_identity_operations() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 7)
        (define r (&! x))
        (define frozen (&* r))
        (get frozen)
    "#;
    assert_eq!(int(&mut interp, src), 7);

    // `&*` preserves the capability it narrows to; freezing is explicit.
    let mut interp = Interp::new();
    let src = r#"
        (define x 7)
        (define r (&! x))
        (set! (&* r) 8)
        x
    "#;
    assert_eq!(int(&mut interp, src), 8);
    let mut interp = Interp::new();
    let src = r#"
        (define x 7)
        (define r (& x))
        (set! (&* r) 8)
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::ImmutableReference));
}

#[test]
fn dot_place_accessors() {
    let mut interp = Interp::new();
    let src = r#"
        (define x 11)
        (define r (&! x))
        (+ (.* r) (get (.&! x)))
    "#;
    assert_eq!(int(&mut interp, src), 22);
}

// ---------------------------------------------------------------------------
// Dot notation and UFCS
// ---------------------------------------------------------------------------

#[test]
fn dot_notation_projects_product_fields() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point (Point [x Int] [y Int]))
        (define p (Point 3 4))
        (+ (. p x) (. p y))
    "#;
    assert_eq!(int(&mut interp, src), 7);
}

#[test]
fn dot_notation_dispatches_ufcs() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point (Point [x Int] [y Int]))
        (define (point-x [p Point]) Int (. p x))
        (define (shift [p Point] [dx Int]) Point
          (Point (+ (. p x) dx) (. p y)))
        (. (Point 1 2) (shift 10) point-x)
    "#;
    assert_eq!(int(&mut interp, src), 11);
}

#[test]
fn dot_notation_chains_fields_and_calls() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Box (Box [value Int]))
        (define (unbox [b Box]) Int (. b value))
        (define (double [n Int]) Int (* n 2))
        (. (Box 21) unbox (double))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn thread_and_doto_pipelines() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "(-> 5 (+ 1) (* 2))"), 12);

    let src = r#"
        (define-type Counter (Counter [n (Ref Int)]))
        (define (bump! [c Counter] [by Int]) Unit
          (set! (. c n) (+ (get (. c n)) by)))
        (define (counter-n [c Counter]) Int (get (. c n)))
        (counter-n (doto (Counter (&! 0)) (bump! 20) (bump! 22)))
    "#;
    // `doto` returns the target after running the side effects.
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn labelled_product_field_update_via_ufcs() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point (Point [x Int] [y Int]))
        (define (with-x [p Point] [x Int]) Point (Point #:x x #:y (. p y)))
        (. (Point 1 2) (with-x 40) x)
    "#;
    assert_eq!(int(&mut interp, src), 40);
}

// ---------------------------------------------------------------------------
// Delimited effects: with-handler / perform / continue / cleanup
// ---------------------------------------------------------------------------

#[test]
fn effects_suspend_and_resume() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (get-state) Int)
        (with-handler
            (((get-state #:cont k) (continue k 41)))
          (+ (perform (get-state)) 1))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn handler_sees_performed_payload() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (add-twice [a Int] [b Int]) Int)
        (with-handler
            (((add-twice a b #:cont k) (continue k (+ a b))))
          (* 2 (perform (add-twice 10 11))))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn handlers_can_run_code_after_resumption() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (ask) Int)
        (with-handler
            (((ask #:cont k)
              (let ((resumed (continue k 10)))
                (+ resumed 1))))
          (+ (perform (ask)) 100))
    "#;
    // The slice resumes with 10, computes 110, and the handler adds 1.
    assert_eq!(int(&mut interp, src), 111);
}

#[test]
fn nested_handlers_choose_the_innermost_prompt() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (tag) Int)
        (with-handler
            (((tag #:cont k) (continue k 1)))
          (with-handler
              (((tag #:cont k) (continue k 2)))
            (+ 10 (perform (tag)))))
    "#;
    assert_eq!(int(&mut interp, src), 12);
}

#[test]
fn unhandled_effects_are_errors() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (nobody-home) Int)
        (perform (nobody-home))
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Effect(_)));
}

#[test]
fn cleanup_discards_the_captured_slice() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (boom) Int)
        (with-handler
            (((boom #:cont k) (begin (cleanup k) 7)))
          (+ 100 (perform (boom))))
    "#;
    assert_eq!(int(&mut interp, src), 7);
}

#[test]
fn continuations_are_single_shot() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (boom) Int)
        (with-handler
            (((boom #:cont k) (begin (continue k 1) (cleanup k))))
          (perform (boom)))
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Reentrant(_)));
}

#[test]
fn protocols_are_registered_and_their_actions_dispatch() {
    let mut interp = Interp::new();
    let src = r#"
        (define-protocol #:forall (T) (std:ref:transit-place [ref (Ref 1 T)])
          (handler operation [(transit [val T]) write])
          (body write #:no-drop [(done) #:fin]))
        (define-effect (ping) Int)
        (with-handler (((ping #:cont k) (continue k 9)))
          (+ 1 (perform (ping))))
    "#;
    assert_eq!(int(&mut interp, src), 10);
    assert!(interp
        .protocols
        .keys()
        .any(|sym| interp.symbols.proj_cloned(*sym).as_deref() == Some("std:ref:transit-place")));
}

// ---------------------------------------------------------------------------
// Place transit and lease
// ---------------------------------------------------------------------------

#[test]
fn lease_mutates_and_commits_a_place() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 10))
        (let (((lease cont ref) cell))
          (set! ref (+ (get ref) 5))
          (transit cont))
        (get cell)
    "#;
    assert_eq!(int(&mut interp, src), 15);
}

#[test]
fn transit_accepts_an_explicit_value() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 1))
        (let (((lease cont ref) cell))
          (transit cont 99))
        (get cell)
    "#;
    assert_eq!(int(&mut interp, src), 99);
}

#[test]
fn transit_skips_the_rest_of_the_lease_body() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 1))
        (define after 0)
        (let (((lease cont ref) cell))
          (transit cont 5)
          (set! after 1))
        after
    "#;
    assert_eq!(int(&mut interp, src), 0);
}

#[test]
fn transit_invalidates_the_lease_reference() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 1))
        (define escaped 0)
        (let (((lease cont ref) cell))
          (set! escaped ref)
          (transit cont 42))
        (get escaped)
    "#;
    let error = err(&mut interp, src);
    assert!(matches!(error, EvalError::InvalidReference), "unexpected error: {error}");
    assert!(matches!(err(&mut interp, "(get escaped)"), EvalError::InvalidReference));
}

#[test]
fn using_a_lease_that_already_transited_fails() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 1))
        (define escaped 0)
        (let (((lease cont ref) cell))
          (set! escaped cont)
          (transit cont 2))
        (transit escaped 3)
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Reentrant(_)));
}

#[test]
fn cleanup_on_a_lease_abandons_the_place() {
    let mut interp = Interp::new();
    let src = r#"
        (define cell (&! 5))
        (let (((lease cont ref) cell))
          (set! ref 6)
          (cleanup cont)
          (set! ref 7))
        (get cell)
    "#;
    // `cleanup` abandons the lease, but the staged write already shares the
    // place cell in the image world, so the last committed value is 6.
    assert_eq!(int(&mut interp, src), 6);
}

// ---------------------------------------------------------------------------
// Signatures and algebras
// ---------------------------------------------------------------------------

#[test]
fn signatures_and_algebras_resolve_by_row_dispatch() {
    let mut interp = Interp::new();
    let src = r#"
        (define-sig (Add Self Rhs)
          (#:type Out)
          [(add [Self] [Rhs]) Out])

        (define-type (Point [x Int] [y Int]))

        (define-alg (Add Point Point) #:as add-point
          (type Out Point)
          (define (add [a Point] [b Point]) Point
            (Point (+ (. a x) (. b x))
                   (+ (. a y) (. b y)))))

        (define p (add (Point 1 2) (Point 30 40)))
        (+ (. p x) (. p y))
    "#;
    assert_eq!(int(&mut interp, src), 73);
}

#[test]
fn auto_named_algebras_are_registered() {
    let mut interp = Interp::new();
    let src = r#"
        (define-sig (Mul Self) [(mul [Self] [Self]) Self])
        (define-type (N [v Int]))
        (define-alg (Mul N)
          (define (mul [a N] [b N]) N (N (* (. a v) (. b v)))))
        (. (mul (N 6) (N 7)) v)
    "#;
    assert_eq!(int(&mut interp, src), 42);
    assert_eq!(interp.algs.algs.len(), 1);
}

// ---------------------------------------------------------------------------
// Image snapshots
// ---------------------------------------------------------------------------

#[test]
fn images_round_trip_through_disk() {
    let path = std::env::temp_dir().join(format!(
        "irinquia-image-{}-{}.img",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    ));

    let mut interp = Interp::new();
    let src = r#"
        (define x 41)
        (define (inc [n Int]) Int (+ n 1))
        (define-type Point (Point [x Int] [y Int]))
        (define p (Point 19 23))
        (define (point-sum [q Point]) Int (+ (. q x) (. q y)))
    "#;
    eval(&mut interp, src);
    interp.save_image(&path).expect("save image");

    let mut loaded = Interp::new();
    loaded.load_image(&path).expect("load image");
    assert_eq!(int(&mut loaded, "(inc x)"), 42);
    assert_eq!(int(&mut loaded, "(point-sum p)"), 42);
    assert_eq!(int(&mut loaded, "(. p y)"), 23);

    let _ = std::fs::remove_file(&path);
}

#[test]
fn image_reload_preserves_reference_sharing() {
    let path = std::env::temp_dir().join(format!(
        "irinquia-image-ref-{}-{}.img",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    ));

    let mut interp = Interp::new();
    eval(
        &mut interp,
        r#"
        (define counter (&! 10))
        (define alias counter)
        "#,
    );
    interp.save_image(&path).expect("save image");

    let mut loaded = Interp::new();
    loaded.load_image(&path).expect("load image");
    eval(&mut loaded, "(set! alias 99)");
    assert_eq!(int(&mut loaded, "(get counter)"), 99);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn snapshots_are_human_readable_sexpressions() {
    let mut interp = Interp::new();
    eval(&mut interp, "(define answer 42)");
    let text = interp.snapshot_string().expect("snapshot");
    assert!(text.starts_with("(irinquia-image"));
    assert!(text.contains("answer"));
    assert!(text.contains("42"));
}

// ---------------------------------------------------------------------------
// Error behaviour
// ---------------------------------------------------------------------------

#[test]
fn unbound_variables_report_their_name() {
    let mut interp = Interp::new();
    match err(&mut interp, "missing-name") {
        EvalError::Unbound(name) => assert_eq!(name, "missing-name"),
        other => panic!("unexpected error: {other}"),
    }
}

#[test]
fn calling_a_non_function_is_an_error() {
    let mut interp = Interp::new();
    assert!(matches!(err(&mut interp, "(1 2)"), EvalError::NotCallable(_)));
}

#[test]
fn arity_mismatches_are_reported() {
    let mut interp = Interp::new();
    let src = r#"
        (define (f [a Int] [b Int]) Int (+ a b))
        (f 1)
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Arity(_)));
}

#[test]
fn abort_process_raises_an_abort_error() {
    let mut interp = Interp::new();
    assert!(matches!(
        err(&mut interp, "(abort-process \"invariant broken\")"),
        EvalError::Abort(_)
    ));
}

#[test]
fn error_primitive_stops_evaluation() {
    let mut interp = Interp::new();
    assert!(matches!(err(&mut interp, "(+ 1 (error \"nope\"))"), EvalError::Raised(_)));
}

#[test]
fn foreign_abi_annotations_are_accepted() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point2D #:abi C
          (Point2D [x Float64] [y Float64]))
        (. (Point2D 1.5 2.25) y)
    "#;
    assert_eq!(float(&mut interp, src), 2.25);
}

#[test]
fn forall_definitions_and_bracket_signatures() {
    let mut interp = Interp::new();
    let src = r#"
        (define #:forall ([T (Ord T T) (Num T)])
            [(gcd [a T] [b T]) T]
          (let loop (([a T] (max a b)) ([b T] (min a b)))
            (if (= b 0) a (loop b (rem a b)))))
        (gcd 48 18)
    "#;
    assert_eq!(int(&mut interp, src), 6);
}

#[test]
fn handler_tags_are_first_class() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (ask) Int)
        (define captured 0)
        (with-handler
            (((ask #:cont k) #:as ask-handler (continue k 1)))
          (set! captured ask-handler)
          (perform (ask)))
        (tag? captured)
    "#;
    assert!(matches!(eval(&mut interp, src), Value::Bool(true)));
}

#[test]
fn signature_methods_are_recorded() {
    let mut interp = Interp::new();
    eval(
        &mut interp,
        r#"
        (define-sig (Add Self Rhs)
          (#:type Out)
          [(add [Self] [Rhs]) Out])
        "#,
    );
    let sig = interp.sigs.values().next().expect("signature registered");
    assert_eq!(interp.symbols.proj_cloned(sig.name).as_deref(), Some("Add"));
    assert_eq!(sig.methods.len(), 1);
    assert_eq!(interp.symbols.proj_cloned(sig.methods[0].name).as_deref(), Some("add"));
    assert_eq!(interp.symbols.proj_cloned(sig.assoc[0]).as_deref(), Some("Out"));
}

#[test]
fn effects_capture_let_binding_frames() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (next) Int)
        (with-handler (((next #:cont k) (continue k 20)))
          (let (([a Int] 10) ([b Int] (perform (next))))
            (+ a b)))
    "#;
    assert_eq!(int(&mut interp, src), 30);
}

#[test]
fn tail_recursion_uses_constant_frame_space() {
    let mut interp = Interp::new();
    let src = r#"
        (define (count-down n)
          (let loop (([k Int] n))
            (if (= k 0) 0 (loop (- k 1)))))
        (count-down 10000)
    "#;
    assert_eq!(int(&mut interp, src), 0);
}

#[test]
fn images_preserve_closure_capture_frames() {
    let path = std::env::temp_dir().join(format!(
        "irinquia-image-closure-{}-{}.img",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    ));

    let mut interp = Interp::new();
    eval(
        &mut interp,
        r#"
        (define (make-adder [x Int]) (lambda ([y Int]) (+ x y)))
        (define add10 (make-adder 10))
        "#,
    );
    interp.save_image(&path).expect("save image");

    let mut loaded = Interp::new();
    loaded.load_image(&path).expect("load image");
    assert_eq!(int(&mut loaded, "(add10 32)"), 42);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn named_let_accepts_no_bindings() {
    let mut interp = Interp::new();
    assert_eq!(int(&mut interp, "(let loop () 42)"), 42);
}

#[test]
fn nested_leases_commit_independently() {
    let mut interp = Interp::new();
    let src = r#"
        (define a (&! 1))
        (define b (&! 2))
        (let (((lease outer-cont outer-ref) a))
          (let (((lease inner-cont inner-ref) b))
            (set! inner-ref 20)
            (transit inner-cont))
          (set! outer-ref (+ (get outer-ref) 10))
          (transit outer-cont))
        (+ (get a) (get b))
    "#;
    assert_eq!(int(&mut interp, src), 31);
}

#[test]
fn continuations_capture_recursive_frames() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (escape) Int)
        (define (deep [n Int]) Int
          (if (= n 0)
              (perform (escape))
              (+ 1 (deep (- n 1)))))
        (with-handler
            (((escape #:cont k) (continue k 5)))
          (deep 3))
    "#;
    assert_eq!(int(&mut interp, src), 8);
}

#[test]
fn escaping_perform_annotations_are_accepted() {
    let mut interp = Interp::new();
    let src = r#"
        (define-effect (ping) Int)
        (with-handler
            (((ping #:cont k) #:escape (continue k 3)))
          (perform #:escape (ping)))
    "#;
    assert_eq!(int(&mut interp, src), 3);
}

#[test]
fn string_and_char_primitives() {
    let mut interp = Interp::new();
    assert_eq!(
        eval(&mut interp, "(string-append \"a\" \"b\" \"c\")"),
        Value::String("abc".to_string())
    );
    assert_eq!(int(&mut interp, "(string-length \"hello\")"), 5);
    assert_eq!(int(&mut interp, "(char->int #\\A)"), 65);
    assert_eq!(eval(&mut interp, "(int->char 66)"), Value::Char('B'));
    assert!(matches!(eval(&mut interp, "(string=? \"x\" \"x\")"), Value::Bool(true)));
}

#[test]
fn dot_notation_ufcs_through_reference_values() {
    let mut interp = Interp::new();
    let src = r#"
        (define (identity-ref [r (Ref Int)]) (Ref Int) (&* r))
        (define cell (&! 21))
        (* 2 (. (identity-ref cell) *))
    "#;
    assert_eq!(int(&mut interp, src), 42);
}

#[test]
fn constructor_arity_is_checked() {
    let mut interp = Interp::new();
    let src = r#"
        (define-type Point (Point [x Int] [y Int]))
        (Point 1)
    "#;
    assert!(matches!(err(&mut interp, src), EvalError::Arity(_)));
}

#[test]
fn algebra_dispatch_selects_by_argument_type() {
    let mut interp = Interp::new();
    let src = r#"
        (define-sig (Eq2 Self) [(same? [Self] [Self]) Bool])
        (define-type (A [v Int]))
        (define-type (B [v Int]))
        (define-alg (Eq2 A)
          (define (same? [x A] [y A]) Bool (= (. x v) (. y v))))
        (define-alg (Eq2 B)
          (define (same? [x B] [y B]) Bool (= (. x v) (. y v))))
        (+ (if (same? (A 1) (A 1)) 1 0)
           (if (same? (B 2) (B 2)) 10 0))
    "#;
    assert_eq!(int(&mut interp, src), 11);
}

#[test]
fn lease_targets_can_be_computed_places() {
    let mut interp = Interp::new();
    let src = r#"
        (define (cell-of [c (Ref Int)]) (Ref Int) (&* c))
        (define place (&! 3))
        (let (((lease cont ref) (cell-of place)))
          (set! ref 33)
          (transit cont))
        (get place)
    "#;
    assert_eq!(int(&mut interp, src), 33);
}
