#set document(title: [irinquia, base language])

As a lisp, the base language is scheme-like, with almost pure sexp. A core goal is that it should be familiar to LLMs, and can be handled well by LLMs. Thus although with the minimalism goal, some type system infrastructures mayh need to be applied. Another goal is to reduce the amount of compiler magics as possible.

Although many details are designed for the native world, there's an gc-based image world that can communicate with the native world with native modules.

As nativable language, lists are only stdlib components provided only because everyone provides it and a lisp should have lists, and there's nothing special about them.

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
;;; define-type: always defining SOP ADT
;; Products
(define-type (record [Int32] [Int]))
;; (Actually the abbreviated form of:)
(define-type record (record [a Int32] [b Int]))
;; Coproducts
(define-type variant (vara [Int32]) (varb [x (Ref String)]))

;; Well, maybe something like RealLike is useful here
(define #:forall ([T (Ord T T) (Eq T T) (Num T) (Div T T)])
    [(gcd [a T] [b T]) T]
  (let loop (([a Int] (max a b)) (b (min a b)))
    (if (= b 1) a (loop b (rem a b)))))
```

Types are always annotated with `[name Type]`, or omitting to be `name` or `[Type]`. The case is a convention, following Rust.

Regions are used to prevent most references and non-escaping continuations from accidentially escaping. Modality usages as lower and upper bounds are used to ensure the continuations, handler tags, and other substructural resources are used only once. For any concrete types, they're intrinsic to the types themselves, but generic type parameters are forced to have extrinsic regions and modalities, for parameterization.

Parameterization allows any regioned/modalled values be used first-class sound. Note that closures have modalities too, deduced from their captures' modalities and regions. Closures are intentionally by default non escaping and escaping needs explicit declaration. #footnote[Thus normal closures can refer to the stack frame directly]

There's one-shot downward effects for complex control flows, while continuations can be made escaping explicitly when creating.

```scheme
(define-effect #:forall (S) [(state-get) S])
(define-effect #:forall (S) [(state-replace [S]) S])

(define-macro (with-state init . body)
  (extract-keyed-args (body #:get #:set)
    (quote-hygiene (cell (get get) (set set))
      (let ((cell ,init))
        (with-handler
            (((state-get #:cont k) #:as get (continue k cell))
             ((state-replace v #:cont k) #:as replace (continue k (replace cell v))))
          ,@body)))))

  (with-state (count 0)
    (perform replace-count 0)
    (printf "state is {}" (perform get-count)))
```

Rows are used for effects that may happen in a computation. Conceptually an implicit dictionary is used for the implicit handler tags and continuations, but like many other things, a backend can choose not to use such mechanic.

A handler may have affine usage like closures, which would be reflected on its tag: the tag will be made unavailable after use automatically by the type system, and poisoned for implicit uses to provide better diagnostics. #footnote[well, the poisoning can be ignored for calculus]

As there's mutable states, continuations are naturally not reentrant, thus they have 1 usage upper bounds always. The continuations always captures up to the boundary of the with-handler body / handler body. Note that continuation can also be seen as a kind of function, thus the lower bound of the continuations follow the same rule as the closures: 1 when there's linear values. #footnote[that means maybe in a pure dialect, the continuations can be made reentrant, but this is not experimented yet]

Continuations have cleanup as the sole method besides normal continue, combined with the usage lower bound for the continuation, to enforce the receiver of a continuation to release the resources in the creator in the case that the receiver doesn't want to continue the continuation.

Most of the time, effects can handle normal exceptions, and even aborts (why not use exceptions?) well and gracecfully, but there may be scenarios that the invariants are violated and impossible to recover, in such cases it's ridiculous to expect or use graceful exits: just use `(abort-process "reason")` to abort the whole process, and in images/native modules only a small portion of the image is stopped, while in native world this really ends the system process. #footnote[well, in both scenario this ends the process without exploding the system]

```scheme
(define-sig (Add Self Rhs)
  (#:type Out)
  [(add [Self] [Rhs]) Out])

(define-type (Point [x Int] [y Int]))
(define-alg (Add Point) #:as add-point  ; omitting #:as to auto generate a name, don't expect its taste :)
  ;; well, for symmetricity, #:type is also allowed
  (type Out Point)
  (define (add a b) (Point #:x (+ (. a x) (. b x)) #:y (+ (. a y) (. b y)))))
```

To avoid extra complexity on the type system, irinquia has no ad hoc poly. Instead, a ML-like signature-algebra system is used, as the name module is used elsewhere. The signatures can be used as bounds, and the algebras are designed to be added to the rows, so that a type requiring the signature can query the corresponding algebra from the row.

= Details

== Modality

Formally, tmodality for values is a pair of lower bound and upper bound limiting the usages of the value: the lower bound uses ${0, 1}$, and the upper bound uses ${0, epsilon, 1, omega}$, in which $epsilon$ is for the references.

Normally types get their deduced modalities, i.e. get the usage bounds composed. But for raw resource that wraps C/system ones, there's no way but manually annotate the modality for the types.

In generics modality/region/etc. are applied to a type as its bounds, matching our design that these are intrinsic to a type.

An explicit primitive `(&* value)` is used to reborrow the value, applying the structural region/modality subtyping rules: this is borrowed from Rust syntax and proven safe, to avoid the Rust problem of unsoundness introduced by subtyping and higher-rank bounds. Specifically, the trivially-expandable structures are automatically traversed and converted here.

For tail calls, the related regions are defined to end at the point after evaluating the arguments of the call, before performing the call: thus the stack frame for the regions can be disposed. Note that this changes the intuituion that a region always ends at its ending paren.

Currently in the base language, references are produced by borrowing from values, as coalgebraic optics to the value, suspending the usage of the value with usage upper bound $epsilon$ (for shared refs) or 0 (for exclusive refs), and bounded by the region. Since the references never escape, they always have lower bound 0, and the requirement for cleanup is left for the values, which are algebraic.

The mutability of the reference is decided by its usage: $epsilon$ for read-only, and 1 for mutable. Borrowing from a value sets a borrow tag on it, depriving its upper bound according to the borrow, and returning the modality after the reference goes out of its region.

== Effects and continuations

Escaping continuations/handlers can be explicitly defined with a `#:escape` tag, e.g. `(perform #:escape ...)`, `(with-handler (((name args) #:escape ...)) ...)`. A continuation is escaping iff it's marked with `#:escape` tag.

A goal is that in the native world, the non-escaping continuations and effects can be as efficient as ordinary function calls and returns. Thus in the native world, stacklets are used for non-escaping continuations, and escapsure should be declared at creation.

Formally effects are defined as a communication protocol expressed as a bipartite graph: each node is a code block, including the bodies and the handlers, and each edge is a method that can be invoked in the node, such that every call can have a deterministic type signature. `perform` is used to select the effect protocol, and `continue` is used to continue to the continuation with the specified handler.

The agree rule of the type system would reject any branches with different rows, thus rejecting the branches reaching different states.

For RAII, the method `#:drop` is specially treated, since it may be automatically generated. But aside from that, there's nothing special about the method: it's just a normal method, can be defined normally, and can be removed from a node so that in the node the continuation must be continued.

The most used effects that at most resume once is defined with `(define-effect (eff-name args...))`, which is similar to functions. And the bipartite protocol effects are defined with `(define-protocol (eff-name args...) (side node-name [(method args...) dst-node]))`, in which the special key `#:no-drop` can be used on nodes to specify that the node has no drop method on its continuation, or on the protocol to specify that by default every node has no drop method, and use `#:drop` in the nodes to specify that the node can be dropped. side is used to specify which side the node is on, and can be `body`/`handler`. The start node is by default the first node, so it should be `handler`.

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

== Polymorphism

As nativable, only rank-1 polymorphism is allowed for runtime values, and higher ranks are allowed for erased kinds like modality and regions.

Bounds and kinds share the same syntax as type annotations. Regions and modalities use the syntax `[r (Region s)]` to indicate that r covers s, and `[m (Modal (1 inf))]` to indicate the value should at most be relative. Aliases erased, shared, affine, struct, (deprived for $(1, 0)$, and degraded for $(1, epsilon)$, for borrowed values, but may not be used), linear, and relate, are used for the modalities for convenient (?).

Bounds on types follow the syntax `[T (Sig args...) ...]`, in which the signatures are conjugated.

In the native world, the generic functions/values/etc. are monoporphized, while in gc world there may be more diverse implementations. For forcefully dynamic dispatching an algebra/effect tag/etc., use `(provide ((key value) ...) fn args...)` #footnote[This is intentionally saturated, so that the call costs only a monomorphization and an extra dict evidence passing].

The bounds are indiced by their type in the row, and if there're multiple matches, an error would be raised.

== Native details

Box/arena/Rc/etc. are designed to be normal stdlib elements, without any priviledges/intrinsics. Thus unsafe `(std:raw:alloc)`/`(std:raw:dealloc)` is used.

== Other syntax details

Signature `(std:Drop)` is provided to allow a linear resource to define it, so that it's automatically invoked when it's live at the end of the region, making the linear resource enjoy affine use like Rust.

`(get ref)` is used for reference reading, and there's only the two primitives with the reference: ref as the form in `(set! ref)` is only doing `(drop (replace ref v))`. Note that `get` requires the value behind the reference to have upper bound $omega$, and naturally `set!` requires the ref to have upper bound 1.

Function types are expressed as `(fn (args...) #:mod (l u) #:reg r (args...) ret)`, in which each arrow may have its own modality and region, and the last element is the final result type. Currying is not enabled, and this is just an abbreviation for the nested function types: in native world, most of the time, there may not be need of two args parens.

Currently only canonical coproduct elimination `(elim val ((vara ...) ...) ((varb ...) ...))` is supported, for simplicity. For products, the general accessor `(. item field...)` is used. The general accessor can be overridden for other operators.

The top/bottom type is simply `Top`/`Bot`.

References are created by borrowing values with `(.& val)`/`(.&! val)`. These creates references within the region of the nearest enclosing parens --- for cases like `let`, they can be understood as being desugared into iifes.

== Dot notation, places, and chains

One of the few sugars in irinquia.

Some small variants: `.&`/`.&!` for shared and mutable references, and `.*` for dereference, although references always have the `*` accessor.

Formal syntax: `(. value accessor...)`, in which an accessor can be:

- a component of the product value
- a function name / call form `(name args...)`
- `&` and `&!`, which can be overridden by the functions

For function call, the value is inserted as the first argument, and the return value of the function is used. The dot notation by default copies the value if its modality allows, and if not, the only way is to borrow it.

The pattern `(lease cont ref)` can be used in `let` to create a lense to a value. The pattern is expanded to a simple handler of effect `std:ref:transit-place`, which binds the continuation and the reference.

```scheme
(define-protocol #:forall (T) (std:ref:transit-place [ref (Ref T)])
  (handler operation [(transit [val T]) write])  ; the handler can choose not to write
  (body write #:no-drop [(done) #:fin]))  ; the transit must return to the continuation code, so that the rest of the handler is not executed
```

Note that lenses require the support from the function: the function should invoke the effect to push the values, and should work like normal transit effect. The macro `(transit! cont ref val)` is used to commit the modified value and dispose the reference. The reference in the lense is mutable.

Method chains is a great feature. The elaborator `->` is used for this: everything is threaded as the first parameter of the function, and automatically reborrowed to have the correct modality, although due to the modality polymorphism, this shouldn't be frequently needed as the functions should accept the most mutable form.
