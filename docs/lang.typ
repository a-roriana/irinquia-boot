#set document(title: [irinquia, base language])

As a lisp, the base language is scheme-like, with almost pure sexp. A core goal is that it should be familiar to LLMs, and can be handled well by LLMs. Thus although with the minimalism goal, some type system infrastructures mayh need to be applied. Another goal is to reduce the amount of compiler magics as possible.

`()` and `[]` are all allowed and indistinguishable, and the only requirement is that the pair should match.

Some basic features are pure scheme:

```scheme
;; line comments
(define var "qwq")  ;; globals
(define (fib n)
  (let loop ((a 0) (b 1) (n n))
    (if (= n 0) a (loop b (+ a b) (- n 1)))))
(set! var #\a)
```

Note that in named lets, currently only tail recursion is allowed.

Type annotations are optional for GC backend, but necessary for the native backend:

```scheme
;; Products
(define-type (record [Int32] [Int]))
;; (Actually the abbreviated form of:)
(define-type record (record [a Int32] [b Int]))
;; Coproducts
(define-type variant (vara [Int32]) (varb [x (Ref String)]))

;; Well, maybe something like RealLike is useful here
(define #:forall ([T (and Ord Eq Num Div)]) (gcd [a T] [b T]) [: T]
  (let loop (([a Int] (max a b)) (b (min a b)))
    (if (= b 1) a (loop b (rem a b)))))
```

Regions are used to prevent most references and non-escaping continuations from accidentially escaping. Modality usages as lower and upper bounds are used to ensure the continuations, handler tags, and other substructural resources are used only once. For any concrete types, they're intrinsic to the types themselves, but generic type parameters are forced to have extrinsic regions and modalities, for parameterization.

Parameterization allows any regioned/modalled values be used first-class sound. Note that closures have modalities too, deduced from their captures' modalities and regions. Closures are intentionally by default non escaping and escaping needs explicit declaration. #footnote[Thus normal closures can refer to the stack frame directly]

There's one-shot downward effects for complex control flows, while continuations can be made escaping explicitly when creating.

```scheme
(define-effect #:forall (S) (state-get) [: S])
(define-effect #:forall (S) (state-set [S]))

(define-macro (with-state init . body)
  (extract-keyed-args (body #:get #:set)
    (quote-hygiene (cell (get get) (set set))
      (let ((cell ,init))
        (with-handler
            (((state-get) #:as get (resume cell))
             ((state-set v) #:as set (set! cell v) (resume)))
          ,@body))))

  (with-state (count 0)
    (perform set-count 0)
    (printf "state is {}" (perform get-count)))
```

Rows are used for effects that may happen in a computation. Conceptually an implicit dictionary is used for the implicit handler tags and continuations, but like many other things, a backend can choose not to use such mechanic.

The formal specification for a handler declaration is `((effect-name #:cont cont-name effect-args) #:as tag-name body)`, in which an input continuation and a handler tag can be declared. Symmetrically, each perform and resume would create a continuation, which can be optionally acquired by the other side by `(perform #:cont cont-var ...)` or the same kwarg for resume. Capturing these optional things may affect performance or memory usage, thus are not guaranteed to be free. But when necessary, there's no better ways.

A handler may have affine usage like closures, which would be reflected on its tag: the tag will be made unavailable after use automatically by the type system, and poisoned for implicit uses to provide better diagnostics. #footnote[well, the poisoning can be ignored for calculus]

As there's mutable states, continuations are naturally not reentrant, thus they have 1 usage upper bounds always. The continuations always captures up to the boundary of the with-handler body / handler body. Note that continuation can also be seen as a kind of function, thus the lower bound of the continuations follow the same rule as the closures: 1 when there's linear/affine values. #footnote[that means maybe in a pure dialect, the continuations can be made reentrant, but this is not experimented yet]

Continuations have cleanup as the sole method besides normal resume, combined with the usage lower bound for the continuation, to enforce the receiver of a continuation to release the resources in the creator in the case that the receiver doesn't want to resume the continuation. Cleanup method can be invoked with `(resume #:cleanup ...)`.

Most of the time, effects can handle normal exceptions, and even aborts (why not use exceptions?) well and gracecfully, but there may be scenarios that the invariants are violated and impossible to recover, in such cases it's ridiculous to expect or use graceful exits: just use `(abort-process "reason")` to abort the whole process, and in images/native modules only a small portion of the image is stopped, while in native world this really ends the system process. #footnote[well, in both scenario this ends the process without exploding the system]

= Details

== Modality

Normally types get their deduced modalities, i.e. get the usage bounds multiplied. But for raw resource that wraps C/system ones, there's no way but manually annotate the modality for the types.

Unlike Rust, irinquia has no subtyping lifetimes, as this would inevitably introduce HRTBs, and subtyping, and thus lead directly to unsoundness. Instead, an explicit primitive `(&* value)` is used to reborrow the value explicitly, performing the subtyping rule: this is proven safe. The name is borrowed from Rust syntax.

For tail calls, the related regions are defined to end at the point after evaluating the arguments of the call, before performing the call: thus there's nothing after the call, and before the call ends the frame, the usage rules are enforced.

Currently in the base language, the

== Effects and continuations

Escaping continuations/handlers can be explicitly defined with a `#:escape` tag, e.g. `(perform #:escape ...)`, `(with-handler (((name args) #:escape ...)) ...)`.

== Foreign native interoperatability

Well, this is not quite equivalent to FFI: for the GC world, this is real FFI; but for the native world, everything works like any other native languages: simple calls, directly mapped data structures, etc.

`#:abi C` tag can be used in define-type to make it suitable for C interoperation, note that irinquia, like scheme, is case sensitive. This behaves differently for GC backend and native backend: on both backends the tag enables C memory layout for the type, but on GC backend this would prevent some operations on the type, and wrap some extra headers for the type. Not all types can be annotated with the abi tag, and the condition is:

```scheme
(define (c-abi-able ty)
  (or
    (is-primitive ty)
    (and (is-product ty) (all c-abi-able (member ty)))
    (and (is-coproduct ty) (all is-empty (member ty)))))  ; no, coproducts are not trivially available for c abi
```

