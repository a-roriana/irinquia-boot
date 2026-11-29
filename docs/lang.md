# irinquia, base language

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

Note that in named lets, currently only tail recursion is allowed. `letrec` can be used to define local functions or mutually recursive variables, but the same as above: the functions defined in such simple way can only be used by tail calls, and can't be passed to other functions. For local function definitions, only `lambda` can be used freely. This limit is to explicitize the cost of function invocation: the simple local functions are simple jumps without calling cost, and when complex functionalities with inevitable cost is needed, the declaration should announce this loudly.

Type annotations are optional for GC backend, but necessary for public items in the native backend, and everything should be typed, either deduced or annotated, in the native world:

```scheme
;;; define-type: always defining SOP ADT
;; Products
(define-type (record [Int32] [Int]))
;; (Actually the abbreviated form of:)
(define-type record (record [a Int32] [b Int]))
;; Coproducts
(define-type variant (vara [Int32]) (varb [x (Ref String)]))

;; Well, maybe something like RealLike is useful here
(define #:pub #:forall (T) #:row ((Ord T) (Eq T T) (Num T) (Div T T))
    [(gcd [a T] [b T]) T]
  (let loop (([a T] (max a b)) (b (min a b)))
    (if (= b 1) a (loop b (rem a b)))))
```

Types are always annotated with `[name Type]`, or omitting to be `name` or `[Type]`. The case is a convention, following Rust.

Items can be made public with `#:pub` kwarg, which adds it to the export list of the current module. The parent modules should re-export them with `(export names...)` to make the items visible to further items.

Regions are used to prevent most references and non-escaping continuations from accidentially escaping. Modality usages as lower and upper bounds are used to ensure the continuations, handler tags, and other substructural resources are used only once. Modalities and regions are always intrinsic to the types at their use site, and at definition site, extrinsic modality/region may be added for situations like resource definition which may only own some raw handlers that can't deduce the actual modality from, or generic parameters where intrinsic modality/region is not available.

Parameterization allows any regioned/modalled values be used first-class sound. Note that closures have modalities too, deduced from their captures' modalities and regions. Closures are intentionally by default non escaping and escaping needs explicit declaration. [^1]

[^1]: Thus normal closures can refer to the stack frame directly.

Behavioral polymorphism is compressed to two abstracts: row and signature. In short, signatures define the protocols, algebras implement them, and rows provide a registry to query the algebras.

```scheme
(define-sig Conn
  (#:type Msg)
  #:cont ConnTag
  [(peer-addr) String]                       ; passive method

  ;; Phase 1: handshake loop
  (primal idle
    [(connect [token String]) authing])
  (dual authing
    [(accepted)         open]                ; advance to Phase 2
    [(rejected [e Err]) idle])               ; retry loop in Phase 1

  ;; Phase 2: session loop
  (primal open
    [(send [m Msg]) #:ret Unit]              ; endo-edge: only valid once open
    [(recv)         reading])
  (dual reading
    [(message [m Msg]) open]                 ; receive loop in Phase 2
    [(eof)             #:fin]))

;; Partial definition: reusable default pieces
(define-alg #:partial (Conn)
  #:as local-conn
  (type Msg String)
  (define (peer-addr) "127.0.0.1:8080"))

;; Dual/handler side installs the algebra; Primal/caller side drives the protocol
(with-alg (((Conn)
            #:from local-conn
            (define (send [m String]) (sock:write! m))
            (node authing
              ((connect tok #:cont k)
               (if (valid? tok) (accepted k) (continue k rejected (auth-err)))))
            (node reading
              ((recv #:cont k)
               (elim (sock:read?)
                 ((Some m) (continue k message m))
                 ((None)   (eof k)))))))
  (call/alg (Conn) #:start (idle 0)
    (node (idle tries)
      (call/alg (connect (next-token tries))
        [(accepted)   (open)]
        [(rejected _) (if (< tries 3) (idle (+ tries 1)) #f)]))
    (node (open)
      (send "PING")
      (call/alg (recv)
        [(message m) (if (= m "BYE") #t (open))]
        [(eof)       #t]))))
```

Formally all signatures are bipartite protocols, but since the case of collection of methods, and the case of at most single return continuations (i.e. effects) are too common, sugars are made for them:

```scheme
;; 1. Pure collection of methods (no #:cont: zero prompt, compiles to direct calls / dicts)
(define-sig #:forall (Lhs Rhs) Eq
  [(eq? [lhs Lhs] [rhs Rhs]) Bool])

;; 2. Mixed methods & top-level at-most-single-return effects (2-state sugar, requires #:cont)
(define-sig ByteSource
  #:cont SourceTag
  [(pos) USize]                              ; ordinary passive method
  [#:effect (next-byte) (Option UInt8)]      ; 1-return effect (continue k #:resume ...)
  [#:effect (fail [msg String]) Bot])        ; 0-return effect (Bot: auto-drops k)

(define (run-parser [src String])
  (let ((idx 0))
    (with-alg (((ByteSource)
                (define (pos) idx)
                (define #:effect (next-byte #:cont k)
                  (let ((b (string:byte-at? (.& src) idx)))
                    (set! idx (+ idx 1))
                    (continue k #:resume b)))
                (define #:effect (fail [msg String])  ; continuation is automatically dropped
                  (Err msg))))
      (Ok (parse-program)))))
```

`define-alg` and `with-alg` are used for defining named algebra in modules, and injecting algebras to the row within a region [^2]. As effects need a continuation tag, and only `with-alg` can provide this, the effect handlers can only be bound with `with-alg`.

[^2]: Although there's only `with-alg` in the formal calculus.

`#:as` can be used in `define-alg`/`with-alg` to assign a name/id to the algebra, to reference the algebra explicitly. Defaultly, when given a name, the algebras are not added into the row. The algebras can be added back to the row by using `#:ambient`.

## Details

### Modality and region

Formally, modality for values is a pair of lower bound and upper bound limiting the usages of the value: the lower bound uses $\{0, 1\}$, and the upper bound uses $\{0, \varepsilon, 1, \omega\}$, in which $\varepsilon$ is for the references.

Normally types get their deduced modalities, i.e. get the usage bounds composed. But for raw resource that wraps C/system ones, there's no way but manually annotate the modality for the types.

An explicit primitive `(&* value)` is used to reborrow the value, applying the structural region/modality subtyping rules: this is borrowed from Rust syntax and proven safe, to avoid the Rust problem of unsoundness introduced by subtyping and higher-rank bounds. Specifically, the trivially-expandable structures are automatically traversed and converted here.

For tail calls, the related regions are defined to end at the point after evaluating the arguments of the call, before performing the call: thus the stack frame for the regions can be disposed. Note that this changes the intuituion that a region always ends at its ending paren. And anything within the region that tries to live in the evaluated arguments would be treated as out of region and error.

Currently in the base language, references are produced by borrowing from values, as coalgebraic optics to the value, suspending the usage of the value with usage upper bound $\varepsilon$ (for shared refs) or $0$ (for exclusive refs), and bounded by the region. Since the references never escape, they always have lower bound 0, and the requirement for cleanup is left for the values, which are algebraic.

The mutability of the reference is decided by its usage: $\omega$ for read-only, and 1 for mutable. Borrowing from a value sets a borrow tag on it, depriving its upper bound according to the borrow, and returning the modality after the reference goes out of its region.

`(min-reg reg...)` can be used to get the minimal region among the regions, omitting the regions for the minimal region in the current site, which is the minimal enclosing parentheses, and is useful in the default values of the bounds. While `(global-reg)` is used for the global allocation region, which is only used for GC-allocated values, and raw allocations, whose safety should be proved manually. When a borrow needs to end before its enclosing lexical scope finishes, `(end-reg r expr+)` cuts all local regions up through `r` explicitly and restores host permissions immediately.

### Signatures, algebras, and continuations

As there's mutable state, continuations are naturally not reentrant, thus they always have usage upper bound 1. A continuation captures up to the boundary of its enclosing `with-alg` prompt. Note that continuations can also be seen as a kind of closure, so their lower bound follows the same rule: 1 when linear values are captured. [^3]

[^3]: Meaning that in a pure dialect continuations could be made reentrant, though this is not experimented yet.

By default, continuations are downward and non-escaping, backed by stacklets (or flattened state machines) in the native world so non-escaping protocols/effects approach ordinary call/return cost. Escaping continuations must be declared explicitly at their continuation declaration site, with `#:cont #:escape k`.

The formal continuation invocation syntax is `(continue k method args...)`, due to some limitations of the method form. [^cont-call-lim] However for most methods, the sugary form `(method k args...)` can also be used. The continue form can, most of the time, detect the correct method by the method name alone [^continue-method-path], while the method form follows the normal path resolution rules and may need some complements to the method name, like the signature, and/or the node.

[^cont-call-lim]: Other candidates are `(k method ...)` and `(method k ...)`. The former requires type magics to recognize the method as a syntactic element, and the latter fails on special methods like `#:drop` and `#:resume`. Unfortunate.
[^continue-method-path]: Well, not ensured always, since when type of `k` is unknown, the deduction would have some problems, but that's the Seldom case, and even in such cases, annotating the method path may not be a good idea: why not annotate `k` directly, as this is symmetric to other calls and works for every following changes.

`#:drop` is a method generated by the compiler that's automatically invoked when not recovering to the continuation and there's resources on the other side to clean up. It's just a normal method that's ensured to jump back, and there's no magics for it, thus other signatures/effects can be called in drop too. However it do gets some compiler supports: automatically invoked like the drop algebras for linear values, and can be controlled whether it exists: when it's banned, the continuation requires an explicit use.

Most of the time, auto-generated drop calls handle errors gracefully, but when invariants are violated and impossible to recover, `(abort-process "reason")` aborts immediately: in the GC image world only the isolated module/unit is stopped, while in the native world it ends the system process. [^4]

[^4]: In both scenarios this stops execution without exploding the system.

`#:as-type` can be used in `define-alg`/`with-alg` to give a name to the unique type of the algebra.

Anonymous signatures/algebras are used for functors and ad-hoc abstractions. `(sig ...)` is used for making anonymous signatures, following the syntax of standard signature definition, with a kwarg `#:tail name`/`#:closed` to add a named row tail to the signature or mark it as closed. `(alg ...)` is used for making anonymous algebras, also following the syntax of `with-alg`/`define-alg`.

Signatures can be used as types in two ways: `(opaque Sig)` or `(dyn Sig)`. Opaque sig is used on the return position to denote a single algebra type implementing the signature, and dyn sig is used to denote an unsized erased signature object with vtable.

Signatures in its use site can be refined with `#:with ((AssocTy RefineTy)...)` kwarg. This refines the original signature kind to equate the associated type as the specified type. The types used in the refinements should be determined at the point, either defined in the region, or appears earlier in the with clause.

`#:partial` tag can be used in named algebra definitions, to allow only some of the elements in the signature to be defined, for the convenience of the later definitions. As this feature is provided, irinquia doesn't have default method/handler definitions: just use a suitable partial algebra. The definition actually yields a functor, which accepts an algebra definition with the missing fields, returning the complete algebra.

`#:from alg-term` can be used in algebra implementations to apply a functor in the shape of `#:partial` to the rest of the definition.

### Rows

To avoid extra complexity on the type system, irinquia has no ad-hoc polymorphism. Instead, an ML-like signature–algebra system is used: functions declare the explicit requirements in the row (or infer them locally), algebras are installed into the row via `with-alg`, and calls query the algebras from the active row. Conceptually an implicit dictionary / handler tag is passed for each row entry, though native backends monomorphize or inline them away.

An active handler may have affine usage like closures, reflected on its tag (unavailable after single-shot consumption). The branch agreement rule rejects conditional branches that leave the row in different protocol states. Within the same `with-alg` layer, shape-indexed `(Sig, Type*)` entries must be disjoint; across nested scopes, innermost wins and subsumed outer entries are temporarily deprived to `Dep` and restored on exit.

`#:id` can be used on an algebra installation to key it by `(id, Sig)` in the row, instead of the normal row key. Like `#:as`, `#:ambient` can be used to restore the default behavior. When the row is active, the id can also be used as namespace to index elements in the algebra.

### Native details

`#:abi C` tag can be used in define-type to make it suitable for C interoperation, note that irinquia, like scheme, is case sensitive. This behaves differently for GC backend and native backend: on both backends the tag enables C memory layout for the type, but on GC backend this would prevent some operations on the type, and wrap some extra headers for the type. Not all types can be annotated with the abi tag, and the condition is:

```scheme
(define (c-abi-able ty)
  (or
    (is-primitive ty)
    (and (is-fixed-array ty) (c-abi-able (elem-ty ty)))
    (is-c-fn-ptr ty)
    (and (is-product ty) (all c-abi-able (member ty)))
    (and (is-coproduct ty) (all is-empty (member ty)))))  ; no, coproducts are not trivially available for c abi
```

Note that for gc/image world, the C is really FFI; but for the native world, C functions are just functions with a different ABI.

Box/arena/Rc/etc. are designed to be normal stdlib elements, without any priviledges/intrinsics. Thus manually proved `(std:raw:alloc)`/`(std:raw:dealloc)` is used.

Low-level invariants that the compiler cannot verify automatically are marked with `#:manual-proof` and discharged with `(manual-proof ["reason"] body...)`:
- **External contract (`#:manual-proof`)**: `(define #:manual-proof ...)`, `[#:manual-proof (m ...) Ret]`, `(define-sig #:manual-proof ...)`, and `extern #:abi C` declare that callers (or algebra implementors, for signature-level `#:manual-proof`) must uphold a manually proved precondition. Notably, marking a function `#:manual-proof` does **not** automatically unlock its body—any unchecked operation inside the body must still be wrapped in an explicit `(manual-proof ...)` block so audit boundaries stay minimal.
- **Internal discharge (`(manual-proof ...)`)**: A `(manual-proof ["reason"] body...)` block (optionally taking a leading rationale string) or `(define-alg #:manual-proof ...)` vouches that the invariant holds and unlocks `#:manual-proof` calls, `extern #:abi C`, and `std:raw` primitives. It **never** disables modality, region, borrow, or protocol checking.

### Other syntax details

Signature `(std:Drop)` is provided to allow a linear resource to define it, so that it's automatically invoked when it's live at the end of the region, making the linear resource enjoy affine use like Rust. `drop/auto`, as an elaboration sugar, is used to explicitly drop anything, regardless of its modality, doing nothing when it doesn't need drop, which is useful as a drop when lazy to check the modality.

`(get ref)` is used for reference reading, and there's only the two primitives with the reference: ref as the form in `(set! ref v)` is only doing `(drop/auto (replace ref v))`. Note that `get` requires the value behind the reference to have upper bound $\omega$, and naturally `set!` requires the ref to have upper bound 1, and the underlying type can be dropped. Actually the form is `(set! place value)`, in which the place can be registered.

Function types are expressed as `(fn (args...) #:mod (l u) #:reg r (args...) ret)`, in which each arrow may have its own modality and region, and the last element is the final result type. Currying is not enabled, and this is just an abbreviation for the higher-order functions on return position. [^5] Note that in the native world this only applies to functions without captures, and erases the actual definition information, thus may only serve as function pointers.

[^5]: But calling with `((fn args...) args...)` is always allowed.

Every function, including the lambdas and the define functions, has their own unique type, and may be convertible to the general `(fn ...)` type with `(fn:ptr)` when the functions have no captures. `(Fn (fn-obj-ty-and-arg-ty...) ret-ty)` signatures are used since a single erasing function type is impossible in the native world. `Fn` is actually a signature generator [^fn-sig-gen] which automatically generates/reuses a signature definition with the type of the function for each use.

[^fn-sig-gen]: Can't see the necessity of a universally generalized fn signature, like the rust one: most of the time a family of signatures for all the signatures is enough, and since there's no hkt or general higher ranked generics, the total number of needed fn signatures is linear to the code using them. For future extensions or the gc world, they may just use dt :).

Currently only canonical coproduct elimination `(elim val ((vara ...) ...) ((varb ...) ...))` is supported, for simplicity. For products, the general accessor `(. item field...)` is used.

The top/bottom type is simply `Top`/`Bot`.

References are created by borrowing values with `(.& val)`/`(.&! val)`. These creates references for region `(min-reg)`.

Generic args may have kinds other than type, and for such case, kinds `Region`/`Modal`/`SigRow` can be used. A special kind `Unsized` is used for unsized types, and signatures can be used as kinds to restrict the arg to a concrete algebra implementing the signature. [^kind-sub]

[^kind-sub]: There's $Sig <: Type <: Unsized$.

### Sugars

In additional to salts, there's a few sugars in irinquia.

Dot notations are designed for general product projections, including the product types, and the references, with the syntax `(. value accessor...)`, in which products have their components as the accessors, and the references has the accessor `*` for dereferencing. For symmetricity, the function `.*` is also provided.

For chaining, `->` and `doto` are used. `->` chains the elements as the first argument of their successor, and `(doto obj forms...)` passes obj as the first argument of the forms, automatically reborrowing the object. For `->`, reborrowing must be made manually.

The pattern `(lease ref)` can be used in `let` to create a lense to a value. The pattern is expanded to a simple handler of signature `std:ref:TransitPlace`, which binds the reference.

```scheme
(define-sig #:forall (T) std:ref:TransitPlace
  #:cont transit-place
  (primal init [(mk-lease) send])
  (dual send [(send [ref (Ref #:mod aff T)]) operate])  ; the handler may have problems creating the ref, and thus giving up the protocol
  (primal operate [(commit) write])  ; the caller can choose not to write
  (dual write #:no-drop [(done) #:fin]))  ; the transit must return to the continuation code, so that the rest of the handler is not executed
```

Note that lenses require the support from the function: the function should invoke the effect to push the values, and should work like normal transit effect. The form `(transit! ref val)` is used to commit the modified value and dispose the reference. The reference in the lense is mutable.

A continuation can be bound with `#:return name` to exit the function at the header of the function definition, which is as efficient as returns in other languages. This is strictly non-escaping [^ret-non-esc], and can be passed to other functions to allow long-distance returning. `begin` blocks can have their breaks with `#:return` too.

[^ret-non-esc]: implemented with its syntax :)
