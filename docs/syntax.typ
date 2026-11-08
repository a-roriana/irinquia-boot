// irinquia, surface syntax specification and grammar reference.
//
// Build: typst compile docs/syntax.typ syntax.pdf

#set document(title: "irinquia, syntax specification")
#set page(paper: "a4", margin: (x: 2cm, y: 2.5cm))
#set text(font: "Linux Libertine", size: 10pt)
#set par(justify: true)

#let rule(pre, concl, label: none) = layout(avail => {
  let body = $ frac(#pre, #concl) $
  let w = measure(body).width
  let f = if w > avail.width { avail.width / w } else { 1.0 }
  block(width: avail.width, {
    set align(center)
    scale(x: f * 100%, y: f * 100%, reflow: true, body)
    if label != none {
      linebreak()
      text(size: 0.7em, fill: gray)[#label]
    }
  })
})

= Overview

`irinquia` is a statically-typed, native-first, S-expression language. This document serves as the normative surface syntax specification and elaborator reference for `irinquia`.

The language design adheres to three core tenets:
1. *Pure S-Expression Aesthetics*: Programs are composed exclusively of S-expressions. The delimiters `(...)` and `[...]` are syntactically equivalent and interchangeable, requiring only pairwise delimiter matching.
2. *Zero Compiler Magic*: Every high-level construct---from places and lenses to signatures, algebras, and affine lifetimes---is either a direct surface reflection of the core type theory (`docs/formal.typ`) or a syntactic desugaring performed by standard elaborator macros (`elab`).
3. *Abstract Implementation Freedom ("留白给后端")*: The syntax describes substructural capabilities, modalities, regions, and control-flow invariants without prescribing concrete physical memory layouts or forcing artificial ABI packaging (such as mandating product tuples for multi-value returns or continuations).

---

= 1. Lexical Conventions

== Delimiters and Equivalence

The paired delimiters `(` `)` and `[` `]` are interchangeable:
```scheme
(define [fib [n Int]] Int
  (if [= n 0] 0 [fib (- n 1)]))
```
Delimiters must be balanced and match their specific closing counterpart.

== Comments

- *Line comments*: Initiated with `;` and extend to the next newline.
- *S-expression comments*: `#; <expr>` discards the immediately following S-expression during tokenization.
- *Block comments*: `#| ... |#` discard all enclosed characters and support arbitrary balanced nesting.

== Identifiers

Identifiers are sequences of Unicode alphanumeric characters and punctuation symbols excluding delimiters `()[]'`, whitespace, and double quotes.
- Constituent characters include: `+`, `-`, `*`, `/`, `<`, `=`, `>`, `!`, `?`, `:`, `~`, `&`, `_`, `%`, `$`, `^`.
- Identifiers are case-sensitive: `foo`, `Foo`, and `FOO` are distinct symbols.
- By convention:
  - Types and Signatures use `UpperCamelCase` (e.g. `Int32`, `String`, `Ord`, `Add`).
  - Values, functions, and variables use `kebab-case` (e.g. `vec-len`, `string:split`).
  - Destructive / mutating operations end with `!` (e.g. `set!`, `vector:push!`).
  - Predicates end with `?` (e.g. `null?`, `empty?`).
  - Namespaced qualifiers use colons (e.g. `std:raw:alloc`, `vec:lease-at`).

== Keywords and Tags

Identifiers prefixed with `#:`, such as `#:forall`, `#:type`, `#:mod`, `#:reg`, `#:abi`, `#:escape`, `#:drop`, `#:no-drop`, and `#:as`, are parsed as syntactic tags.

== Literals

- *Integers*: Decimal (`123`, `-42`), hexadecimal (`#x1F`, `#xDEADBEEF`), binary (`#b101010`), octal (`#o755`).
- *Floats*: Standard decimal and scientific notation (`3.14159`, `-0.001`, `1.0e10`).
- *Booleans*: `#t` (true) and `#f` (false).
- *Characters*: Prefixed with `#\`: `#\a`, `#\A`, `#\newline`, `#\space`, `#\tab`, `#\null`, `#\x0041`.
- *Strings*: Enclosed in double quotes `"..."` supporting standard escape sequences (`\"`, `\\`, `\n`, `\r`, `\t`, `\xHH`, `\uHHHH`).

---

= 2. Top-Level Forms & Declarations

== Value and Global Bindings (`define`)

```scheme
;; Untyped / type-inferred binding
(define x 42)

;; Explicitly typed binding
(define [pi Float64] 3.141592653589793)

;; Destructive global reassignment
(set! x 100)
```

== Function Definitions (`define`)

Function definitions allow optional rank-1 universal quantifications (`#:forall`), explicit parameter type annotations, and explicit return type annotations:

```scheme
;; Standard monomorphic function
(define (add [a Int] [b Int]) Int
  (+ a b))

;; Parameterized / generic function with bounds
(define #:forall ([T (Ord T T) (Num T)])
    [(gcd [a T] [b T]) T]
  (let loop (([a T] (max a b)) ([b T] (min a b)))
    (if (= b 0) a (loop b (rem a b)))))
```

== Algebraic Data Types (`define-type`)

All custom concrete types are Sum-of-Products (SOP) algebraic data types:

```scheme
;; 1. Product type with named fields
(define-type Point
  (Point [x Int32] [y Int32]))

;; 2. Abbreviated single-constructor tuple struct
(define-type (Point3D [Int32] [Int32] [Int32]))

;; 3. Coproduct (disjoint sum / variant)
(define-type (Option T)
  (None)
  (Some [value T]))

;; 4. Foreign C-ABI layout annotation
(define-type Point2D #:abi C
  (Point2D [x Float64] [y Float64]))
```

The `#:abi C` annotation enforces standard platform C struct layout, alignment, and padding. It requires all constituent fields to be C-compatible (primitive scalar, C-ABI product, or empty coproduct).

== Signatures and Algebras (`define-sig`, `define-alg`)

To eliminate ad-hoc polymorphism, global trait engines, and open-world search cascades, `irinquia` uses an explicit ML-style Signature and Algebra system:

```scheme
;; 1. Signature definition
(define-sig (Add Self Rhs)
  (#:type Out)
  [(add [Self] [Rhs]) Out])

;; 2. Algebra definition
(define-alg (Add Point Point) #:as add-point
  (type Out Point)
  (define (add a b)
    (Point (+ (. a x) (. b x))
           (+ (. a y) (. b y)))))
```

- `#:as name`: Specifies the explicit algebra instance name. Omitting `#:as` auto-generates an internal name.
- Algebras are resolved deterministically from the lexical environment and the active row context ($O(1)$ dictionary lookups). If multiple matching algebras inhabit the row for the same type, a compile-time ambiguity error is raised.

== Delimited Effects & Bipartite Protocols (`define-protocol`, `define-effect`)

```scheme
;; Single-shot delimited effect abbreviation
(define-effect #:forall (S) [(state-get) S])
(define-effect #:forall (S) [(state-replace [S]) S])

;; Multi-state Bipartite Protocol automaton
(define-protocol #:forall (T) (std:ref:transit-place [ref (Ref 1 T)])
  (handler operation [(transit [val T]) write])
  (body write #:no-drop [(done) #:fin]))
```

== Macro Definitions (`define-macro`)

Macros are compile-time syntax transformers operating directly on S-expressions:

```scheme
(define-macro (with-state init . body)
  (extract-keyed-args (body #:get #:set)
    (quote-hygiene (cell (get get) (set set))
      (let ((cell ,init))
        (with-handler
            (((state-get #:cont k) #:as get (continue k cell))
             ((state-replace v #:cont k) #:as replace (continue k (replace cell v))))
          ,@body)))))
```

---

= 3. Types, Modalities & Regions

== The $2 times 4 = 8$ Modality Contract Lattice

Every value, closure capture, reference, and continuation is governed by a modality contract $m = (l, u)$ pairing lower obligation $l in {l_0, l_1}$ with upper permission bound $u in {u_0, u_epsilon, u_1, u_omega}$:

#table(
  columns: (1fr, 1.2fr, 1.2fr, 3.5fr),
  align: (center, center, center, left),
  stroke: 0.5pt + luma(180),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Alias*], [*(l, u)*], [*Notation*], [*Semantic Contract*],
  [`Zero`], [$(l_0, u_0)$], [$0$], [Erased / moved / consumed. No obligation, no permission.],
  [`Bor`], [$(l_0, u_epsilon)$], [$epsilon$], [Shared read borrow. Fractional read share, droppable.],
  [`Aff`], [$(l_0, u_1)$], [$1$], [Affine. At most once, exclusive access, droppable.],
  [`Any`], [$(l_0, u_omega)$], [$omega$], [Unrestricted. Copyable, duplicable, shared access.],
  [`Dep`], [$(l_1, u_0)$], [$l_1 u_0$], [Deprived linear. Suspended linear obligation during exclusive lease.],
  [`Deg`], [$(l_1, u_epsilon)$], [$l_1 u_epsilon$], [Degraded linear. Suspended linear obligation during shared view.],
  [`Lin`], [$(l_1, u_1)$], [$l_1 u_1$], [Strict linear. Must be consumed exactly once.],
  [`Rel`], [$(l_1, u_omega)$], [$l_1 u_omega$], [Relevant. Must be consumed at least once; copyable.]
)

Contract satisfaction preorder:
$ (l_1, u_1) sqsubseteq (l_2, u_2) <==> (l_2 <=_L l_1) and (u_1 <=_U u_2) $

== Type Expressions

```ebnf
TypeExpr ::= PrimitiveType
           | TypeVar
           | "(" TypeName TypeExpr* ")"
           | "(" "fn" "(" TypeExpr* ")" ("#:mod" ModalExpr)? ("#:reg" RegionExpr)? TypeExpr ")"
           | "(" "Ref" RegionExpr? ModalExpr? TypeExpr ")"
           | "(" "Tag" RegionExpr? ModalExpr? ProtocolExpr StateId ")"
           | "(" "Cont" RegionExpr? ModalExpr? ProtocolExpr StateId TypeExpr ")"
           | "(" "Row" RowField* ( "|" RowVar )? ")"
           | "Top" | "Bot" | "Unit"
```

- `(Ref r m T)`: Reference to type `T` allocated in lexical region `r` with modality `m`.
  - When `r` is omitted, it defaults to the nearest enclosing lexical scope ($r = 0$).
  - When `m` is omitted, it defaults to `Aff` ($u_1$, mutable) or `Bor` ($u_epsilon$, shared) depending on borrow prefix.
- `(fn (A B) #:mod (l u) #:reg r C)`: Function closure taking arguments `A` and `B`, returning `C`, confined to region `r` with closure capture contract `(l u)`. Closures are non-escaping ($r = 0$) by default.

== Lexical Regions and Bounds

- `r = 0`: Downward entity, confined to current stack frame.
- `r > 0`: Escaping entity, capable of surviving outer region levels.
- `topReg`: The non-exiting static lifetime ($r = infinity$).

Generics parameterize over regions, modalities, and signatures:
```scheme
(define #:forall ([T] [r (Region s)] [m (Modal (1 1))])
    [(process [item (Ref r m T)]) Unit]
  ...)
```

---

= 4. Expressions & Core Control Flow

== Conditionals (`if`)

```scheme
(if condition then-expr else-expr)
```
The condition must evaluate to a boolean (`#t` or `#f`). Both branches must produce unified types and matching effect row states.

== Local Bindings (`let`)

```scheme
;; 1. Standard parallel let
(let (([x Int] 10)
      (y 20))
  (+ x y))

;; 2. Named let (tail recursion only)
(let loop ((count 10) (acc 0))
  (if (= count 0)
      acc
      (loop (- count 1) (+ acc count))))
```

== Coproduct Elimination (`elim`)

Coproducts are destructured through canonical, non-backtracking `elim` blocks:

```scheme
(elim opt
  ((Some val) (+ val 1))
  ((None)     0))
```

== Lambdas and Applications

```scheme
;; Downward non-escaping closure (default)
(define inc (lambda ([x Int]) (+ x 1)))

;; Escaping closure explicitly annotated
(define make-adder
  (lambda ([x Int])
    (lambda #:escape ([y Int]) (+ x y))))
```

== Process Abort (`abort-process`)

```scheme
(abort-process "unrecoverable internal invariant violation")
```
Terminates the operating system process immediately without stack unwinding or linear cleanup invocation.

---

= 5. References, Places & Optics

== 1. Borrowing Primitives (`&`, `&!`, `&*`)

Creating a reference from an existing binding is always explicit:
- `(& val)` or `.&`: Shared read-only borrow (`view`). Generates `(Ref r Bor T)`. The source variable's permission is suspended to `Deg` ($l_1, u_epsilon$) or `Bor`.
- `(&! val)` or `.&!`: Exclusive mutable borrow (`lease`). Generates `(Ref r Aff T)`. The source variable's permission is suspended to `Dep` ($l_1, u_0$).
- `(&* ref)`: Syntactic reborrow coercion. Narrows region lifetime ($r_"dst" <=_F r_"src"$) and/or freezes mutability (`Aff` to `Any`), with identity operational erasure ($|(&* r)| = |r|$).

== 2. Reference Operations (`get`, `replace`, `set!`)

- `(get ref)` or `(. ref *)`: Privileged comonoid projection ($!e$). Strictly requires the referent type to be copyable ($u_omega <=_U "upper"("tyMod"(A))$).
- `(replace ref new-val)`: Universal $1$-in-$1$-out state replacement ($S times A -> S times A$). Conserves resources without duplication or destruction. Valid for arbitrary modalities (including strict linear resources).
- `(set! ref new-val)`: Derived destructive assignment. Syntactically desugared to:
  ```scheme
  (drop (replace ref new-val))
  ```
  Requires the referent type to be droppable ($"lower"("tyMod"(A)) <=_L l_0$).

== 3. Dot Notation (`.`)

The dot notation `(. target accessor ...)` is a lightweight, zero-magic surface sugar.

=== Accessor Resolution Rules

An `accessor` can be:
1. *A Product Component (`field`)*:
   Directly projects the struct field offset.
   - *By-Value Copyability Rule*: Reading a field by value via `(. target field)` strictly requires:
     $ u_omega <=_U "upper"("tyMod"("FieldType")) $
     If the field carries a linear (`Lin`) or exclusive affine (`Aff`) modality, reading it by value triggers a compile-time error, directing the developer to borrow (`&`/`&!`) or lease (`lease`).
2. *Explicit Dereference (`*`)*:
   Dereferences a reference: `(. r *)` $\implies$ `(get r)`.
3. *Explicit Borrow (`&`, `&!`)*:
   Borrows the target: `(. c &)` $\implies$ `(& c)`.
4. *Uniform Function Call Syntax (UFCS)*:
   Any function call form `(fn-name args...)` or function identifier `fn-name` is treated as UFCS: the target is inserted as the first argument:
   $ \text{(. target (f arg1 arg2))} \quad \Longrightarrow \quad \text{(f target arg1 arg2)} $
   $ \text{(. target f)} \quad \Longrightarrow \quad \text{(f target)} $

```scheme
;; Example of UFCS and product field access:
(. matrix (matrix:slice 0 10) (matrix:transpose) (matrix:ref 1 2))
```

== 4. The `lease` Pattern and Place Transit

A place transition is an effect-backed delimited protocol that enables in-place mutation of encapsulated, temporary, or computed states (e.g., bitfields, copy-on-write trees, transactional cells) without ABI struct bloat.

=== Syntax & Usage

```scheme
(let (((lease cont ref) (. vec (vec:lease-at 3))))
  (set! ref 42)
  (transit cont))
```

=== Desugaring & Bipartite Protocol

The pattern `((lease cont ref) expr)` in `let` expands to an effect handler intercepting the standard bipartite place protocol `std:ref:transit-place`:

```scheme
;; Concrete protocol definition
(define-protocol #:forall (T) (std:ref:transit-place [ref (Ref 1 T)])
  (handler operation [(transit [val T]) write])
  (body write #:no-drop [(done) #:fin]))

;; Elaborator desugaring of (let (((lease cont ref) expr)) body ...)
(with-handler
    (((std:ref:transit-place ref-val #:cont resume-k)
      (let ((ref ref-val)
            (cont resume-k))
        body ...)))
  expr)
```

=== Invalidation Rule (No Use-After-Transit)

Once `(transit cont)` is executed:
1. The continuation `cont` is resumed and consumed.
2. The reference `ref` is marked as consumed: its modality in context $\Gamma$ is set to `Zero` ($u_0$).
3. Any subsequent access to `ref` in the remaining lexical scope statically triggers a compile-time error (`use of invalidated lease reference`).

---

= 6. Effect Handlers & Bipartite Protocols

Delimited control in `irinquia` is formulated as turn-based dialogue games on bipartite automata $G = (Q_B, Q_H, q_0, Sigma_"act", delta, Omega)$.

== Handler Installation (`with-handler`)

```scheme
(with-handler
    (((state-get #:cont k)
      (continue k current-state))
     ((state-replace new-val #:cont k)
      (continue k (replace current-state new-val))))
  (let ((x (perform (state-get))))
    (perform (state-replace (+ x 1)))))
```

== Control Primitives

- `(perform (eff-name args...))`: Suspends the body, captures the single-shot continuation $k$, and transitions to the handler.
- `(continue k val)`: Resumes the captured continuation $k$ with payload `val`. $k$ carries single-shot modality contract $"upper"("tyMod"(k)) <=_U u_1$ (non-reentrant).
- `(cleanup k)`: In-band stack slice reclamation. If a handler aborts without calling `continue`, evaluating `cleanup` triggers the registered `#:drop` cleanup path of the captured stacklet, guaranteeing zero resource leaks.

---

= 7. Elaborator Pipelines & Chaining Macros

== Thread-First Pipeline (`->`)

The threading macro `->` threads an expression as the first argument through a sequence of forms:

```scheme
(-> data
    (process-step1 10)
    (process-step2 "tag")
    (format-output))

;; Desugars to:
(format-output
  (process-step2
    (process-step1 data 10)
    "tag"))
```

=== Automatic Reborrow Insertion

When passing a reference through pipeline steps that expect a narrower lifetime or different borrow modality, the elaborator automatically inserts `(&* ...)` coercions at each stage.

== Mutation Cascade (`doto`)

The `doto` macro evaluates an initial expression, binds it to a temporary local place, and executes a series of side-effecting operations sequentially, finally returning the target:

```scheme
(doto (Canvas:new 800 600)
  (set-background! Color:Black)
  (draw-line! (Point 0 0) (Point 100 100))
  (render!))
```

---

= 8. Consolidated EBNF Grammar

```ebnf
Program         ::= TopLevelForm*

TopLevelForm    ::= DefVal | DefFn | DefType | DefSig | DefAlg 
                  | DefProtocol | DefEffect | DefMacro

;; Bindings & Functions
DefVal          ::= "(" "define" BindingTarget Expr ")"
                  | "(" "set!" BindingId Expr ")"
BindingTarget   ::= BindingId | "[" BindingId TypeExpr "]"

DefFn           ::= "(" "define" Quantifiers? "(" FnName Param* ")" TypeExpr? Expr+ ")"
Quantifiers     ::= "#:forall" "(" QuantParam* ")"
QuantParam      ::= TypeVar
                  | "[" TypeVar SigBound* "]"
                  | "[" RegionVar "(" "Region" RegionBound? ")" "]"
                  | "[" ModalVar "(" "Modal" ModalBound ")" "]"

Param           ::= BindingId | "[" BindingId TypeExpr "]"

;; Type Definitions
DefType         ::= "(" "define-type" TypeHead TypeBody* ")"
TypeHead        ::= TypeName
                  | "(" TypeName ("#:abi" AbiTag)? QuantParam* ")"
TypeBody        ::= "(" VariantName FieldDecl* ")"
FieldDecl       ::= "[" FieldName TypeExpr "]" | "[" TypeExpr "]"

;; Signatures & Algebras
DefSig          ::= "(" "define-sig" "(" SigName SigParam* ")" SigItem* ")"
SigItem         ::= "(" "#:type" AssociatedType+ ")"
                  | "[" "(" MethodName Param* ")" TypeExpr "]"

DefAlg          ::= "(" "define-alg" "(" SigName TypeExpr* ")" ("#:as" AlgName)? AlgItem* ")"
AlgItem         ::= "(" "type" AssociatedType TypeExpr ")" | DefFn

;; Protocols & Effects
DefProtocol     ::= "(" "define-protocol" Quantifiers? "(" ProtoName ProtoParam* ")" ProtoNode* ")"
ProtoNode       ::= "(" ProtoSide StateId ProtoOption* ActionDecl* ")"
ProtoSide       ::= "body" | "handler"
ProtoOption     ::= "#:drop" | "#:no-drop"
ActionDecl      ::= "[" "(" ActionName Param* ")" StateId "]"

DefEffect       ::= "(" "define-effect" Quantifiers? "[" "(" EffectName Param* ")" TypeExpr "]" ")"

;; Expressions
Expr            ::= Literal
                  | BindingId
                  | IfExpr
                  | LetExpr
                  | ElimExpr
                  | LambdaExpr
                  | AppExpr
                  | BorrowExpr
                  | DotExpr
                  | PerformExpr
                  | ContinueExpr
                  | CleanupExpr
                  | HandlerExpr
                  | PipelineExpr

IfExpr          ::= "(" "if" Expr Expr Expr ")"
LetExpr         ::= "(" "let" ("(" BindingDecl* ")" | LoopId "(" BindingDecl* ")") Expr+ ")"
BindingDecl     ::= "(" BindingPattern Expr ")"
BindingPattern  ::= BindingId
                  | "[" BindingId TypeExpr "]"
                  | "(" "lease" ContId RefId ")"

ElimExpr        ::= "(" "elim" Expr CoproductClause+ ")"
CoproductClause ::= "(" "(" VariantName PatternVar* ")" Expr+ ")"

LambdaExpr      ::= "(" "lambda" ("#:escape")? Quantifiers? "(" Param* ")" Expr+ ")"
AppExpr         ::= "(" Expr Expr* ")"

;; References & Optics
BorrowExpr      ::= "(" "&" Expr ")"
                  | "(" "&!" Expr ")"
                  | "(" "&*" Expr ")"

DotExpr         ::= "(" "." Expr Accessor+ ")"
Accessor        ::= FieldName
                  | "*"
                  | "&"
                  | "&!"
                  | "(" FunctionName Expr* ")"

;; Effects
PerformExpr     ::= "(" "perform" ("#:escape")? "(" EffectName Expr* ")" ")"
ContinueExpr    ::= "(" "continue" ContId Expr? ")"
                  | "(" "transit" ContId Expr? ")"
CleanupExpr     ::= "(" "cleanup" ContId ")"
HandlerExpr     ::= "(" "with-handler" "(" HandlerClause* ")" Expr+ ")"
HandlerClause   ::= "(" "(" ActionName Param* ("#:cont" ContId)? ")" ("#:as" Name)? Expr+ ")"

;; Pipelines
PipelineExpr    ::= "(" "->" Expr ThreadStep+ ")"
                  | "(" "doto" Expr DotoStep+ ")"
ThreadStep      ::= FunctionName | "(" FunctionName Expr* ")"
DotoStep        ::= "(" MethodName Expr* ")"
```
