# `irinquia` Syntax Specification

`irinquia` is a statically-typed, native-first, S-expression language. This document serves as the normative surface syntax specification for `irinquia` (see [formal.typ](./formal.typ) for the formal core semantics and [compiler.md](./compiler.md) for the compiler architecture).

The language design adheres to three core tenets:
1. **Pure S-Expression Aesthetics**: Programs are composed exclusively of S-expressions. The delimiters `(...)` and `[...]` are syntactically equivalent and interchangeable, requiring only pairwise delimiter matching.
2. **Uniform Surface Forms**: High-level constructs—places, lenses, signatures, algebras, continuation dispatch, and affine lifetimes—are first-class surface forms with exact source locations and static type rules.
3. **Abstract Implementation Independence**: The surface syntax specifies substructural capabilities, modalities, regions, and control-flow invariants independently of concrete machine layouts or ABI packaging.

---

# Part I — Core Language

## 1. Lexical Conventions

### Delimiters and Equivalence

The paired delimiters `(` `)` and `[` `]` are strictly equivalent and interchangeable everywhere (the parser never uses bracket vs. paren shape to disambiguate forms; value and `let` binding type annotations use `#:of Type`, while parameter and field annotations stay positional as `(name Type)`):
```scheme
(define [fib [n Int]] Int
  (if [= n 0] 0 [fib (- n 1)]))
```
Delimiters must be balanced and match their specific closing counterpart.

### Comments

- **Line comments**: Initiated with `;` and extend to the next newline.
- **S-expression comments**: `#; <expr>` discards the immediately following S-expression during tokenization.
- **Block comments**: `#| ... |#` discard all enclosed characters and support arbitrary balanced nesting.

### Identifiers

Identifiers are sequences of Unicode alphanumeric characters and punctuation symbols excluding delimiters `()[]'`, whitespace, and double quotes.
- Constituent characters include: `+`, `-`, `*`, `/`, `<`, `=`, `>`, `!`, `?`, `~`, `&`, `_`, `%`, `$`, `^`, with `:` reserved exclusively as the hierarchical path separator (never inside atomic definition identifiers, which also may not begin with an ASCII digit `0`–`9` so suffixed numeric literals tokenize unambiguously). In documentation examples (such as `std:Drop` or `std:ref:TransitPlace`), `:` prefixes indicate canonical module origin.
- Identifiers are case-sensitive: `foo`, `Foo`, and `FOO` are distinct symbols.
- By convention:
  - Types and Signatures use `UpperCamelCase` (e.g. `Int32`, `String`, `Ord`, `Add`); ADT variants/constructors also use `UpperCamelCase` and resolve in value/pattern positions disjoint from type positions.
  - Values, functions, and variables use `kebab-case` (e.g. `vec-len`, `string:split`).
  - Destructive / mutating operations end with `!` (e.g. `set!`, `vector:push!`).
  - Predicates end with `?` (e.g. `null?`, `empty?`).
  - Qualified path references use `:` (e.g. `std:raw:alloc`, `vec:at`, `Color:Black`, `Ord:compare`).

### Keywords and Tags

Identifiers prefixed with `#:`, such as `#:forall`, `#:row`, `#:with`, `#:type`, `#:of`, `#:alg`, `#:mod`, `#:reg`, `#:abi`, `#:link-name`, `#:pub`, `#:opaque`, `#:priv`, `#:escape`, `#:cont`, `#:drop`, `#:no-drop`, `#:resume`, `#:ret`, `#:return`, `#:fin`, `#:as`, `#:as-ty`, `#:as-type`, `#:ambient`, `#:erasable`, `#:id`, `#:fn`, `#:from`, `#:partial`, `#:effect`, `#:manual-proof`, `#:mode`, `#:hybrid`, `#:flat`, `#:stacklet`, `#:passive`, `#:alloc`, `#:start`, `#:qualified`, `#:using`, `#:excluding`, `#:renaming`, `#:shadow`, `#:shadowable`, `#:no-prelude`, are reserved built-in syntactic tags; other `#:`-prefixed identifiers are parsed as user-defined keyword tags (`KwTag`, disallowed from repeating the same `KwTag` in a single call). The 6 modality names (`zero`, `aff`, `any`, `dep`, `lin`, `rel`) use lowercase.

### Literals

- **Integers**: Decimal (`123`, `-42`, `1_000_000`), hexadecimal (`#x1F`, `#xDEAD_BEEF`), binary (`#b101010`), octal (`#o755`), with optional width suffixes (`i8`, `i16`, `i32`, `i64`, `isize`, `u8`, `u16`, `u32`, `u64`, `usize`, e.g. `42u8`, `#x1Fu32`).
- **Floats**: Standard decimal and scientific notation (`3.14159`, `-0.001`, `1.0e10`), with optional width suffixes (`f32`, `f64`, e.g. `3.14f32`).
- **Booleans**: `#t` (true) and `#f` (false).
- **Characters**: Prefixed with `#\`: `#\a`, `#\A`, `#\newline`, `#\space`, `#\tab`, `#\null`, `#\x0041`.
- **Strings**: Enclosed in double quotes `"..."` supporting standard escape sequences (`\"`, `\\`, `\n`, `\r`, `\t`, `\xHH`, `\uHHHH`).

---

## 2. Top-Level Forms & Declarations

### Value and Global Bindings (`define`)

```scheme
;; Compile-time / static global constants (type inferred or explicitly annotated via #:of)
(define x 42)
(define pi #:of Float64 3.141592653589793)
```

Top-level `(define name (#:of Type)? expr)` value bindings in the native backend evaluate as pure compile-time constants in `(global-reg)` with empty `#:row`; effectful or dynamically initialized state belongs in `main`, `with-alg`, or `define-alg`.

A value target is a bare name, so a target that is a *list* is a function header — in either delimiter style. The old bracketed annotation `(define [name Type] expr)` therefore now reads as a one-parameter header named `Type`; write `#:of` for value annotations and `(name Type)` for parameters and fields.

### Function Definitions (`define`)

Function definitions allow optional rank-1 universal quantifications (`#:forall`), open capability row annotations (`#:row`), explicit parameter type annotations, and explicit return type annotations:

```scheme
;; 1. Standard monomorphic function (unified [(f params...) Ret] header)
(define [(add [a Int] [b Int]) Int]
  (+ a b))

;; 2. Monomorphic function consuming an ambient Signature capability (open Row)
(define #:row ((State Int))
    [(increment-counter) Unit]
  (set-state (+ (get-state) 1)))

;; 3. Parameterized / generic function with pure #:forall quantifiers and open #:row capabilities
(define #:forall (T) #:row ((Ord T) (Num T) (Logger))
    [(gcd-logged [a T] [b T]) T]
  (log "Computing gcd...")
  (let loop ([a #:of T (max a b)] [b #:of T (min a b)])
    (if (= b 0) a (loop b (rem a b)))))

;; 4. Keyword arguments: Row-backed & optional value defaults
(define #:forall (T)
    [(sort [xs (List T)]
           [#:ord #:row (Ord T)]          ; optional Row-injection kwarg (omitted => ambient Row)
           [#:reverse Bool #f])            ; optional value kwarg (default evaluated in callee body)
     (List T)]
  ...)

(sort my-list #:ord (alg (Ord Int) (a b) (Ord:compare b a)) #:reverse #t)

;; 5. First-class static algebra parameter (Signature used directly as a Kind)
(define #:forall (T [A (Ord T)])
    [(sort-with [ord A] [xs (List T)]) (List T)]
  (with-alg (ord) (sort xs)))
```

- **Evaluation Order & Unit Value**: Function arguments, tuple/constructor fields, and `let` initializers always evaluate strictly **left-to-right**, independent of platform calling conventions (including `#:abi C`). Bare `()` is **not** a valid expression literal; use the standard library `(Unit)` constructor when a `Unit` value is required.
- **Type Inference & Native Completeness**: `irinquia` supports Rank-1 polymorphism together with higher-rank `forall` over **erasable quantifiers** (`Region`, `Modal`, `SigRow`, and $u_0$ erased types, checked bidirectionally from explicit annotations). In Native mode, exported (`#:pub`) top-level `define` declarations specify complete explicit signatures (`[(name params...) Ret]`, `#:forall` quantifiers, and explicit `#:row` requirements) for stable module interfaces; local `let` bindings are always **monomorphic** (no implicit `let`-generalization), and `letrec` bindings generalize only when explicitly annotated with `#:forall`. In Native mode, every expression must statically resolve either to a generalized Rank-1 scheme or to a concrete type: unsolved ambiguous type variables (`(Ord:compare (default) (default))`), unresolved `.` target types, unknown `Cont` states in `continue`, and ambiguous omitted `(ref:dyn ...)` or `(call/alg ...)` headers are static errors.
- **Value Keyword Arguments (`[#:kw Type]`, `[#:kw Type default]`)**: Required value kwargs omit the default expression; optional value kwargs evaluate `default` in the callee's body prologue when omitted at the call site. Rules: (1) `default` expressions may not consume preceding `lin`/`aff` parameters so both supplied and omitted branches enter the body with identical parameter modalities; (2) defaults on `define-sig` methods are fixed in the `define-sig` header; and (3) `define` functions carrying value `#:kw` parameters are wrapped explicitly in `(lambda ...)` when passed to higher-order `Fn` positions. Keyword parameters (`#:kw Type` and `#:kw #:row`) appear exclusively on named `define` and `define-sig` method headers.
- **Row-Capability Keyword Arguments (`[#:kw #:row RowField]`)**: Capability kwargs merge into the function's `#:row`; `(f args... #:kw alg)` evaluates positional arguments in the outer `Row` first, then installs `alg` via a call-scoped `with-alg`.
- **Single-Method Algebra Sugar (`SAM`)**: When a signature declares a single passive method, `define-alg`, `(alg ...)`, and inline `with-alg` signature blocks support two concise forms: an inline parameter list and body `(alg (Ord Int) (a b) (Ord:compare b a))`, or explicit function wrapping `(alg (Ord Int) #:fn rev-cmp)` / `(define-alg (Ord Int) #:as rev-ord #:fn rev-cmp)`. Passing a function at a signature position always uses one of these explicit algebra forms; if the signature includes `(#:type ...)` declarations, SAM requires those associated types to be unambiguously determined from the body, `#:fn` expression, or context.
- **C-ABI Functions (`define #:abi C`) & Foreign Imports (`extern #:abi C`)**: Foreign-callable functions marked `#:abi C` (and capture-free `(fn #:abi C (Args...) Ret)` pointers) use the platform C calling convention with C-compatible parameter/return types and explicitly passed arguments (lexically known static passive `define-alg` instances may be used inside their bodies). External C symbols are imported via bodyless `(extern #:abi C [(sym [param Type] ...) Ret (#:link-name "...")?] ...)`.

### Algebraic Data Types (`define-type`)

All custom concrete types are Sum-of-Products (SOP) algebraic data types:

```scheme
;; 1. Product type with named fields
(define-type Point
  (Point [x Int32] [y Int32]))

;; 2. Abbreviated single-constructor tuple struct
(define-type (Point3D [Int32] [Int32] [Int32]))

;; 3. Coproduct (disjoint sum / variant; type parameters live in #:forall)
(define-type #:forall (T) Option
  (None)
  (Some [value T]))

;; 4. Foreign C-ABI layout annotation
(define-type Point2D #:abi C
  (Point2D [x Float64] [y Float64]))

;; 5. Exported opaque ADT with declared intrinsic modality, algebra witness parameter & private fields
(define-type #:pub #:opaque #:mod lin #:forall (T) Vec
  (Vec [ptr RawPtr] [len USize] [cap USize]))

(define-type #:pub #:opaque #:forall (T [A (Ord T)]) Set
  (Empty)
  (Node [left (Box (Set T A))] [val T] [right (Box (Set T A))]))

(define-type #:pub User
  (User [id UInt64] [#:priv cap CapHandle]))
```

- **ABI Layout (`#:abi C`) & Recursive ADTs**: `#:abi C` specifies standard platform C struct layout, alignment, and padding, requiring all constituent fields to be C-compatible (primitive scalar, fixed-size `(Array T N)`, C-ABI product, capture-free `(fn #:abi C ...)`, or empty coproduct). Every `define-type` in the **native backend** has kind `Type` (statically known finite size): recursive or mutually recursive ADTs pass through at least one fixed-size indirection (`(Box T)`, `Vec`, `Ref`, `RawPtr`, etc.) to keep the type finite-sized (the GC image world also permits direct recursion for non-native types).
- **Declared Intrinsic Modality (`#:mod`)**: By default, a concrete ADT's intrinsic modality `tyMod` is the contract meet ($\sqcap$) of all its variant fields (`any` for fieldless enumerations). Attaching `#:mod m` explicitly overrides or restricts `tyMod`:
  - On transparent ADTs, `m` must be **at least as strict** as the structural field meet ($m \sqsubseteq \text{tyMod}_{\text{struct}}$), e.g., restricting a raw handle wrapper to `aff` or `lin` while forbidding weakening of inner `lin` obligations.
  - On `#:opaque` ADTs (whose invariants and cleanup boundaries are governed by the defining module's `manual-proof` / `std:raw` code), `#:mod m` sets `tyMod` directly—for example, `#:mod lin` on `(Vec T)` despite `RawPtr` fields, or `#:mod aff` on `(std:raw:Uninit T)` even when `T` is `lin`.
- **Visibility (Default Private, Explicit `#:pub`, `#:opaque`, Member `#:priv`)**: All top-level declarations (`define`, `define-type`, `define-sig`, `define-alg`) are **private by default** to their defining leaf module (sibling or child modules do not inherit private access) and are exported explicitly with **`#:pub`**:
  - On a `#:pub` `define-type`, constructors, `elim` patterns, and fields are exported with the type unless restricted by `#:opaque` or member-level `#:priv`.
  - `#:opaque` exports only the abstract type name externally; raw constructors, `elim`, and direct `.` field access remain private to the defining module (preserving `manual-proof` memory boundaries like `Vec`/`Box` and ADT invariants/thin-wrapper capabilities like `Set`; accessors remain ordinary `#:pub` functions invoked directly or via `->`, e.g. `(vec:len v)` or `(-> v (vec:len))`).
  - Member-level `#:priv` hides an individual field or coproduct variant on a `#:pub` ADT (disallowing outside construction and direct `.` projection/borrowing of internal wrapper handles), while keeping remaining public fields directly readable.
- **Singleton Algebra Types & Compile-Time Eraseability (`#:as`, `#:as-ty` / `#:as-type`, `#:erasable`, `(opaque ...)`)**: Each algebra carries its own concrete singleton type, keeping value-world (`kebab-case`) and type-world (`UpperCamelCase`) names strictly distinct:
  1. **`#:erasable` Algebras & Parameterized Functors via `define` + `(alg ...)`**: A 0-arity `define-alg` binds its static value via `#:as` (e.g. `asc-ord`) and its singleton type via `#:as-ty` / `#:as-type` (e.g. `AscOrd`). Parameterized and runtime-capturing algebras are ordinary `define` functions returning `(alg ...)`: writing `(define #:erasable #:forall (T) [(list-ord [#:elem #:row (Ord T)]) (opaque (Ord (List T)))] (alg ...))` reuses `[#:kw #:row ...]` for automatic or overridden witness passing and assigns one deterministic applicative return type determined by the functor and its concrete arguments (identical across calls with identical concrete element witnesses and distinct otherwise). Inline `with-alg` blocks or runtime-capturing `(alg ...)` values returned through `(opaque ...)` carry fresh identities bounded by `(min-reg)` over their captures.
  2. **Omission & Witness Binding**: At constructors/returns (e.g. `(set:empty)`), omitted type-level witness slots bind to the singleton type of the active entry in the caller/enclosing `#:row` (distinct witnesses `[A1]`/`[A2]` over the same `(Sig, Type*)` are passed via distinct type parameters `[A1 (Ord T)]` `[A2 (Ord T)]` or explicit `#:id` keys); inside `define-type` fields without explicit propagation, omitted witnesses bind to the definition module's instance. Different witness types across `if`/`elim` branches are distinct types and unify only when explicitly wrapped behind `(Ref r m (dyn Sig))` via `ref:dyn`.

### Signatures and Algebras (`define-sig`, `define-alg`)

`irinquia` organizes modular polymorphism, delimited effects, and session protocols via state-indexed Signatures and Algebras coupled with structural capability rows:

```scheme
;; 1. Passive Signature definition (all type/kind parameters live in #:forall)
(define-sig #:forall (A B) Add
  (#:type Out)
  [(add [lhs A] [rhs B]) Out])

;; 2. Algebra definition (#:as binds value name; #:as-ty / #:as-type binds singleton type)
(define-alg (Add Point Point)
  #:as add-point
  #:as-type AddPoint
  #:erasable
  (type Out Point)
  (define (add a b)
    (Point (+ (. a x) (. b x))
           (+ (. a y) (. b y)))))
```

- `#:as` / `#:as-ty` (`#:as-type`) / `#:ambient` / `#:id` / `#:erasable`: On `define-alg` (0-arity static models and `#:partial` templates) and `with-alg` bindings, `#:as` binds an algebra value name (e.g., `asc-ord` / `desc-ord`) and keeps it out of the default `(Sig, Type*)` `Row` slot so named strategies can be exported or bound as ordinary values for explicit `with-alg` / `#:kw` / `#:from`, while `#:as-ty` / `#:as-type` (on `define-alg`) binds its distinct singleton type (e.g., `AscOrd`). `#:id id` is strictly a **Row-installation / slot-key modifier** (on `with-alg` installations, `#:row` requirements, or root-`Row` installation of a `define-alg`—never part of an `(alg ...)` expression or `(opaque Sig)` type), automatically scoped to its defining/introducing module path (`cur-mod:id`) without creating a separate global namespace or `define-id` declaration. It installs the algebra under `(cur-mod:id, Sigma)` in `Row`; when active, its members resolve via `id:op` / `id:Assoc` namespace prefixes (as well as `(#:id id op ...)` and `(call/alg #:id id ...)`) through ordinary module prefix/suffix rules (`id`, `mod:id`, `alias:id`, `#:renaming`). Private/local `#:id` keys stay module-private, while `#:id` keys on `#:pub` declarations (`define-alg #:pub #:id ...` or `#:pub` function `#:row` entries) or `(export ...)` export alongside the module's normal symbols. Adding `#:ambient` also inserts the algebra into the default `(Sig, Type*)` `Row` slot alongside `#:as` or `#:id` (unnamed 0-arity passive `define-alg` enters the ambient root `Row` automatically). Marking `#:erasable` on `define-alg` or `define` asserts zero runtime captures. On `define-alg`, `#:shadowable` marks an algebra as overridable at import time, and `#:shadow` explicitly replaces an existing conflicting default `(Sig, Type*)` `Row` key.
- `define-alg` vs. `(alg ...)` vs. `with-alg` vs. `(opaque ...)`: Top-level `define-alg` defines static concrete 0-arity models and `#:partial` functor templates. Parameterized functors and runtime-capturing factories are ordinary `define` functions constructing `(alg ...)` values and returning `(opaque SigExpr ...)` (marked `#:erasable` when capture-free), while `with-alg` activates any `#:erasable`, `(opaque ...)`, `(Ref r m (dyn SigExpr))` / `(Box (dyn SigExpr))`, or inline `(alg ...)` / `((SigName ...) ...)` block into `Row` (establishing a lexical prompt scope when `#:cont` is present).
- **Capability Rows & Deterministic Resolution Rules**:
  1. **Automatic Row Inference & Type-Indexed Key Contraction**: Invoking operations from a signature $(\Sigma, \vec{\tau})$ adds a requirement to the enclosing capability row $\rho$. Multiple requirements merge ($\rho_1 \cup \rho_2$); identical type-indexed keys $(\Sigma, \tau_1, \dots, \tau_n)$ contract into a single Row slot with accumulated modality usage ($U_1 + U_2$), matching witness sharing across the signature header (distinct handlers over identical types use explicit `#:id` keys). Functions omitting `#:row` infer an open capability row $\langle \Sigma_1, \dots, \Sigma_k \mid \rho \rangle$.
  2. **Exact Shapes & Module-Scoped `#:id` Keys**: Standard Row entries are indexed strictly by exact first-order shape keys $(\Sigma, \tau_1, \dots, \tau_n)$ (including generic type parameters) with optional explicit witness type pinning `(SigName TypeArg* #:alg A)`. Polymorphic operations use method-level `#:forall` on the signature item, and derived instances are constructed explicitly via functors into `with-alg`. Explicit higher-rank **erasable** quantifiers (`(forall ([r (Region)] ...) SigKind)` over `Region`, `Modal`, `SigRow`, or $u_0$ erased types) are permitted on `Row` signature entries and `SigKind` classifiers and checked bidirectionally. Separately, `#:id`-tagged entries are indexed by `(canonical-mod:id, Sigma)` pairs using the ordinary module symbol/path namespace (so distinct modules never collide on identical bare `id` names).
  3. **Intra-Level Shape Disjointness**: Within the same `with-alg` binding list (or a function's `#:row` declaration), any two entries for the same signature $\Sigma$ must have distinct shape keys $(\Sigma, \tau_1, \dots, \tau_n)$ modulo `#:with` equations (or distinct `(canonical-mod:id, Sigma)` keys). Colliding keys are rejected immediately at the declaration.
  4. **Lexical Innermost-Wins & Selective `dep` Suspension**: Across nested `with-alg` scopes, lookup resolves from innermost to outermost. When an inner algebra matches the same `(Sig, Type*)` (or exact `(canonical-mod:id, Sigma)`) key as an outer entry, that outer entry is deprived to `dep` $(l_1, u_0)$ for the inner scope and restored on exit.
  5. **Definition-Site Resolution & Acyclic Forward Associated Types**: Generic bodies resolve signature operations statically at their definition site against their declared `#:row` / `#:forall` signatures. Associated type refinements (`#:with ((Assoc TypeExpr)+)`) narrow the signature kind by **forward substitution** (not part of the `Row` lookup key): each refinement type `TypeExpr` may reference only types resolved in the enclosing scope or earlier entries in the same `#:with` clause (forbidding cyclic refinements). Every signature method exposes enough primary structure or explicit `#:id` to determine its key arguments (unless pinned lexically by an enclosing `call/alg` header). Ambiguous associated-type references across multiple `#:id` or algebra parameters are static errors and disambiguate explicitly via `id:Assoc` / `mod:id:Assoc` / `A:Assoc`.
  6. **Ambiguity Check**: At a function boundary, any unsolved type variable remaining in an inferred `Row` entry `(Sig ?T ...)` that does not appear in the function's parameter or return types (for example, `(Ord:compare (default) (default))`) is rejected statically, requiring an inline type annotation `(: expr Type)`.
  7. **Open Row Polymorphism, Lexical Capture & Explicit `#:row` Shadowing**:
     - **Open Row Default**: All functions, closures (`lambda` / `fn`), `define-sig` methods, `define` functors, and `with-alg` scopes are **open-row** ($\langle \dots \mid \rho \rangle$). Writing `#:row ((Sig1 ...) ...)` declares required capabilities with an implicit open tail `| rho` (writing `| rho` explicitly names that tail variable when shared across parameters).
     - **Lexical Resolution vs. Explicit `#:row` Shadowing**: An omitted capability requirement `(Sig T*)` resolves first against the enclosing lexical `Row` (inner `with-alg` $\to$ outer `with-alg` $\to$ module root `Row` from `import`), expanding the function's inferred `#:row` tail only when absent lexically. Conversely, listing `(Sig T*)` explicitly in a `define` or `lambda` header's `#:row` (or `[#:kw #:row (Sig T*)]`) introduces a formal caller-supplied capability parameter that **shadows** any matching entry in enclosing `with-alg` or module root scopes inside its body (so a closure or `(alg ...)` returned from `with-alg` that needs the caller's capability writes `#:row ((Sig T*))` explicitly).

### Unified Bipartite Signatures (`define-sig`)

A `define-sig` declares a **state-indexed substructural signature** governing alternating Primal ($Q_P$) and Dual ($Q_D$) dialogue games, uniformly covering passive interfaces, single-return effects (`#:effect`), and multi-state protocols:

```scheme
;; 1. Passive functional signature (direct calls)
(define-sig #:forall (T) Ord
  [(compare [lhs T] [rhs T]) Ordering])

;; 2. Zero-parameter signature: mixed ordinary functions + single-return #:effect (2-state G_2)
(define-sig CheckpointedTask
  #:cont CheckpointTag
  [(step-count) USize]                       ; Passive method: direct C-ABI call
  [(record-metric [k String] [v Int64]) Unit]
  [#:effect (checkpoint [snap Snapshot]) Bool]) ; 2-state effect: shares normal call syntax

;; 3. Multi-state bipartite protocol automaton
(define-sig #:forall (Conn) DbSession
  #:cont SessionTag
  (#:type RowData)
  [(log-note [c (Ref (min-reg) any Conn)] [msg String]) Unit] ; State-orthogonal passive helper
  (primal idle
    [(begin-tx [c (Ref (min-reg) aff Conn)]) tx-starting])
  (dual tx-starting
    [(started) in-tx]
    [(busy [err TxErr]) idle])
  (primal in-tx #:no-drop
    [(exec [sql String]) #:ret (Result RowData TxErr)] ; State-scoped #:ret self-loop (no #:cont)
    [(commit) tx-committing]
    [(rollback) tx-rolling-back])
  (dual tx-committing
    [(should-retry? [err TxErr]) #:ret Bool]          ; Symmetric Dual #:ret self-loop (no #:cont)
    [(committed) #:fin]
    [(conflict) in-tx])
  (dual tx-rolling-back
    [(rolled-back) #:fin]))
```

### Modules, Imports & Ambient Root Rows

`irinquia` organizes code as a rooted module hierarchy where every public binding has a unique canonical root path (e.g. `std:collections:vec:len`):
- **Module Forms & Prelude**: `(module mod:path #:no-prelude? #:shadowable?)`, `(import mod:path ImportMod*)`, `(export ImportItem+)` (for re-exporting imported symbols/algebras to parent or external modules), and `#:pub` / `#:shadowable` / `#:shadow` on top-level declarations (top-level declarations are private by default). Unless `#:no-prelude` is specified, every module implicitly imports `std:prelude` first. Defining-module privacy (default-private top-level declarations, `#:opaque`, and member `#:priv`) applies strictly per leaf module unit.
- **Selective Import Controls**: `import` supports selective filtering and qualified-only access:
  - `#:as alias`: Binds a local module prefix alias (`alias:sym`).
  - `#:qualified` (or `#:using ()`): Imports only the module namespace/alias for path access without merging symbols into unqualified suffix lookup or passive algebras into the importing module's root `Row`.
  - `#:using (...)`, `#:excluding (...)`, `#:renaming ((old new) ...)`: Selectively includes, excludes, or renames imported symbols and algebras (matching symbol names, `#:id` keys, or `(SigName TypeExpr*)` shapes).
- **Non-Transitive Import of Passive Algebras into the Root `Row`**: Surface modules automatically merge concrete 0-arity **passive** `define-alg` definitions that an imported module itself declares `#:pub` or explicitly re-exports via `(export ...)` (respecting `#:using` / `#:excluding` / `#:renaming`) into the importing module's ambient root `Row` when the algebra is unnamed, marked `#:ambient`, or tagged with `#:id`. Third-party algebras privately imported by that module stay private to it, and `#:as`-named `define-alg` (without `#:ambient`/`#:id`), active protocol algebras (`#:cont`), `#:partial` templates, and `define` functor factories export as ordinary symbols:
  - **Without `#:id`**: Installed into root `Row` under key `(Sig, Type*)`.
  - **With `#:id`**: Installed under canonically path-qualified key `(cur-mod:id, Sigma)` in the module's normal symbol space (never colliding with identically named `#:id` keys from other modules).
  - **Import-Time Collision Law**: Conflicts are checked strictly **when inserting into `Row`**. If a later `import` (or local `define-alg`) attempts to insert an already-present default `(Sig, Type*)` key, compilation rejects it immediately unless the prior entry/module (such as `std:prelude`) is marked `#:shadowable` or the incoming `import` / `define-alg` specifies `#:shadow` (two distinct modules' `#:id` keys carry different canonical module paths and therefore never collide on import).
- **Lexical Prefix & Suffix Path Resolution**: Atomic definitions exclude `:`; paths with `:` resolve strictly lexically from bindings and imports:
  1. Local bindings take highest precedence; next, paths starting with an explicit `import #:as alias` (`alias:sym`) or root module path match that exact namespace prefix.
  2. Unprefixed paths (`len`, `vec:len`, `Ord:compare`, `Color:Black`, `DbSession:tx-opening:started`, `mod:id:op`, `mod:id:Assoc`) perform leaf-aligned suffix matching over public exports of explicitly `import`ed non-`#:qualified` modules and active `#:id` row entries (extending uniformly through `TypeName:VariantName`, `SigName:method`, `SigName:StateId:action`, and `#:id` algebra prefixes `id:op` / `id:Assoc`).
  3. Exactly **one** match succeeds; `0` matches report undefined identifier; $\ge 2$ matches report static ambiguity (requiring a longer prefix or `alias:`).

### Surface Abstractions

Resource scoping and control abstractions (such as `with-state`) are expressed as ordinary functions taking downward closures paired with `with-alg` and `#:row`. Surface constructs (`->`, `doto`, `when`, `unless`, `cond`, `and`, `or`, `(: expr Type)`, `.`, `let` with `lease`, `end-reg`, `begin #:return`, `with-alg*`, `(continue k ...)`, `set!`) are first-class language forms with exact source locations and static type rules.

---

## 3. Types, Modalities & Regions

### The $2 \times 3 = 6$ Modality Contract Lattice

Every value, closure capture, reference, and continuation is governed by a modality contract $m = (l, u)$ pairing lower obligation $l \in \{l_0, l_1\}$ with upper permission bound $u \in \{u_0, u_1, u_\omega\}$:

| Alias | $(l, u)$ | Notation | Semantic Contract |
| :---: | :---: | :---: | :--- |
| `zero` | $(l_0, u_0)$ | $0$ | Erased / moved / consumed. No obligation, no permission. |
| `aff` | $(l_0, u_1)$ | $1$ | Affine. At most once, exclusive access, droppable. |
| `any` | $(l_0, u_\omega)$ | $\omega$ | Unrestricted. Copyable, duplicable, shared access. |
| `dep` | $(l_1, u_0)$ | $l_1 u_0$ | Unfulfilled obligation with zero remaining permission. |
| `lin` | $(l_1, u_1)$ | $l_1 u_1$ | Strict linear. Must be consumed exactly once. |
| `rel` | $(l_1, u_\omega)$ | $l_1 u_\omega$ | Relevant. Must be consumed at least once; copyable. |

Borrow freezing is tracked orthogonally via lexical borrow tags (`loans`) in the typing context rather than extra modality elements. Contract satisfaction preorder:
$$(l_1, u_1) \sqsubseteq (l_2, u_2) \iff (l_2 \le_L l_1) \land (u_1 \le_U u_2)$$

### Type Expressions

```ebnf
TypeExpr ::= PrimitiveType
           | TypeVar
           | "(" "Array" TypeExpr IntLit ")"
           | "(" TypeName TypeArg* ")"
           | "(" "fn" ("#:abi" AbiTag)? FnStage+ TypeExpr ")"
           | "(" "forall" "(" QuantParam* ")" ("#:mod" ModalExpr)? ("#:reg" RegionExpr)? TypeExpr ")"
           | "(" "opaque" SigExpr ("#:mod" ModalExpr | "#:reg" RegionExpr)* ")"
           | "(" "opaque" "(" QuantParam+ ")" ("#:mod" ModalExpr | "#:reg" RegionExpr)* TypeExpr ")"
           | "(" "dyn" SigExpr ")"
           | "(" "Ref" RegModSpec? TypeExpr ")"
           | "(" "Cont" RegModSpec? ProtocolExpr StateId TypeExpr? ")"
           | "(" "Row" RowField* ( "|" RowVar )? ")"
           | "Top" | "Bot"

TypeArg    ::= TypeExpr
             | RegionExpr
             | ModalExpr
             | "#:reg" RegionExpr
             | "#:mod" ModalExpr
RegModSpec ::= RegionExpr ModalExpr
             | ("#:reg" RegionExpr | "#:mod" ModalExpr)+
FnStage    ::= "(" TypeExpr* ")" ("#:mod" ModalExpr)? ("#:reg" RegionExpr)? ("#:row" RowExpr)?
RowExpr    ::= "(" RowField* ( "|" RowVar )? ")"
RowField   ::= "(" SigName TypeArg* ("#:alg" TypeExpr)? ")"
             | "(" "#:id" AlgId SigName TypeArg* ")"
             | "(" "#:id" AlgId AnonSigExpr ")"
SigExpr    ::= "(" SigName TypeArg* ")"
             | AnonSigExpr
AnonSigExpr ::= "(" "sig" SigItem* ( "|" SigRowVar )? ")"
```

- **Primitive Types, `std:prelude` `Unit`, & Numeric Literal Defaults**: Built-in primitive scalars comprise `Int` / `ISize` / `USize`, signed/unsigned fixed-width integers `Int8` / `Int16` / `Int32` / `Int64` / `UInt8` / `UInt16` / `UInt32` / `UInt64`, floats `Float32` / `Float64`, `Bool`, `Char`, `String`, `Top`, `Bot`, and `RawPtr`. `Unit` is a single-constructor ADT `(define-type Unit (Unit))` provided by `std:prelude` (with value `(Unit)` / `unit`; `()` is **never** a value literal). Unsuffixed integer and float literals take their type from surrounding type expectations, defaulting to `Int` and `Float64` when unconstrained. `(Array T N)` is a fixed-length value array of `N` elements (C-ABI compatible when `T` is), while dynamically sized slices live in the standard library as `(Slice r m T)`.
- `(Ref r m T)` / `(Ref #:reg r #:mod m T)` (also supporting `(Ref T)` or omitting either `#:reg` or `#:mod` individually, e.g., `(Ref #:mod aff T)` or `(Ref (min-reg) aff T)`; same positional `[r m]` and keyword `#:reg`/`#:mod` forms apply to `Cont` and standard-library ADT `(Dyn r m T)`, distinct from built-in `(dyn Sig)`): Reference to type `T` allocated in lexical region `r` with modality `m`. `Ref` parameterizes over `[T Unsized]`, permitting `(Ref r m (dyn Sig))` alongside sized referents (bare value bindings and by-value `get`/`!` require sized `Type`).
  - When `m` is omitted (`(Ref T)` or `(Ref #:reg r T)`), `m` defaults to `aff` ($u_1$, mutable) or `any` ($u_\omega$, shared) depending on the borrow prefix (`(.&! ...)`/`(&! ...)` vs `(.& ...)`/`(& ...)`).
  - `(Cont r m Sig q [Ans])` unifies both sides of a protocol continuation: when `q` is a `primal` node ($q_P$), `Ans` is omitted and it denotes Primal's upward prompt-entry continuation into the enclosing `with-alg` algebra; when `q` is a `dual` node ($q_D$), `Ans` specifies the target answer type returned when Dual resumes the captured caller slice.
- **Uniform Region Omission via `(min-reg)`**: Whenever region slot `r` (or an omitted `[r (Region)]` argument on a region-parameterized `define-type`) is omitted on *any* region-bearing type (`Ref`, `fn`, `Cont`, `Dyn`, or user ADT), it uniformly resolves to the **innermost lexical scope region visible at that site** (`(min-reg)`):
  - At top-level `define-type` declarations (outside any runtime frame), the innermost enclosing region is `(global-reg)`.
  - Across a `define`, `lambda`, or `define-sig` method header, omitted region positions share the implicit call-site entry region $\rho_{\text{call}}$ (`∀ (rho_call (Region))`), instantiated at each call site to the caller's region (with explicit `(&* ...)` narrowing outer arguments as needed; explicit `#:forall` region parameters distinguish multiple outer lifetimes).
  - In expressions, `(min-reg)` denotes the **innermost enclosing `let` or local borrow frame**: binding `(let ((p (.&! x))) body...)` allocates the borrow over `body...`, while an un-bound inline call borrow `(foo (.&! x))` scopes `(min-reg)` around the sub-call expression. To borrow into a wider enclosing scope across nested `let` frames, bind the borrow in that outer `let` or specify `#:reg (reg-of anchor)` explicitly via `(.& #:reg r ...)` / `(.&! #:reg r ...)`.
- **Function Pointers (`(fn ...)`), Function/Closure Singletons, and `Fn` Signatures**:
  - **Unique Concrete Types**: Every top-level `define` function and every `(lambda ...)` expression carries its own unique concrete type—a static singleton type for top-level `define` functions and capture-free `lambda`s, and a unique closure environment type for capturing `lambda`s—implementing the `std:prelude` `Fn` signature for its exact call header. Generic functions accept any callable statically via `#:forall (F) #:row ((Fn (F A B) C))` (or by passing a concrete `Fn` algebra via `[A (Fn ...)]`).
  - **`(fn (A B) #:row ((Sig1 ...) ...) C)` (and `(fn #:abi C (A B) C)`)**: Explicit **capture-free runtime function pointer** (`(global-reg)`, `any`, also implementing `Fn`). Converting a capture-free `define` function or capture-free `lambda` into a homogeneous `(fn ...)` pointer (e.g. for C FFI or merging branches `(if c (fn:ptr f) (fn:ptr g))`) is explicit via `(fn:ptr expr)` (capturing closures are statically rejected).
  - **`Fn` Signatures (`(Fn (F A B) C)`)**: Provided by `std:prelude` and resolved to cached ordinary signatures keyed by the full call header—with the callee (`F`, `(Ref r any F)`, or `(Ref r aff F)`) passed explicitly as the first argument of the first `FnStage`, alongside argument types, return type, and any erasable `Region`/`Modal` quantifiers.
  - **Escaping Closures & Dynamic Erasure**: Unmarked `(lambda ...)` defaults to non-escaping region `(min-reg)`, while `(lambda #:escape ...)` permits escaping captures (returning an opaque `Fn` algebra via `(opaque (Fn ...) #:reg r)`). Heterogeneous closures are erased explicitly by wrapping them in an `(alg ...)` behind `(Ref (min-reg) any (dyn ...))` or `(Box (dyn ...))`.
  - Multiple `FnStage` prefixes `(fn (A) #:mod m1 #:reg r1 (B) C)` desugar to curried nested function types.
- `(forall (QuantParam+) #:mod m #:reg r_c A)`: Higher-rank polymorphic type over **erasable quantifiers** (`Region`, `Modal`, `SigRow`, and $u_0$ erased types), checked bidirectionally from type annotations (carrying capture modality and region qualifiers when quantifying over regions). The same erasable `forall` form applies uniformly to `Row` signature requirements and `SigKind` classifiers (e.g., `#:row ((forall ([r (Region)]) (Write (Ref r aff W))))` or `#:row ((forall ([r (Region)]) (Fn ((Ref r aff F) A) Unit)))`).
- `(opaque SigExpr #:mod m #:reg r)`: Return-position opaque concrete algebra type of kind `SigExpr` (erasing its `#:as-ty` identity while denoting a single concrete monomorphic algebra type; `#:mod` defaults conservatively to `lin` and `#:reg` to `(min-reg)` when omitted). All control-flow return paths must yield the same underlying concrete algebra. Exact dual to universal algebra quantification `[A SigExpr]` in `#:forall` (and static counterpart to `(dyn SigExpr)`).
- **Nominal `define-sig` vs. Anonymous Structural `(sig (#:tail s | #:closed)? SigItem*)`**: Named `define-sig` declarations are **nominal** and closed (used for ambient `Row` lookup and active `#:cont TagName` protocols). Anonymous `(sig ...)` expressions are **structural** collections of signature items checked under order-independent structural equivalence (with invariant matching). By default an anonymous `(sig SigItem*)` is **open** with an implicit fresh member-row tail (matching any algebra providing at least those items); `#:tail s` references a member-row variable `s` introduced via `#:forall ([s SigRow])` when shared across parameters/returns (as in row-polymorphic partial functors and `#:from` composition), and `#:closed` marks an exact closed structural signature. Placing an anonymous `(sig ...)` in `Row` uses an explicit `#:id` key.
- **`(dyn Sig)` & `Unsized` Kind (`Type <: Unsized`)**: Bare type variables `[T]` and ADTs (including `#:opaque` ADTs) default to kind `Type` (statically known size and alignment, passable by value). `(dyn Sig)` has superkind `Unsized` (`Type <: Unsized`) and lives behind an unsized-capable pointer whose parameter is marked `[T Unsized]` (such as `(Ref r m (dyn Sig))` or stdlib `(Box (dyn Sig))`, inheriting lifetime `r` and modality `m` from that wrapper). `(ref:dyn [SigExpr] ref-expr)` casts `(Ref r m ConcreteAlg)` to `(Ref r m (dyn Sig))` while preserving `r` and `m`.
- `Bot`: First-class bottom type produced by non-returning control-flow forms (`abort-process`, local tail-state jumps inside multi-node `call/alg` or `named let`, and lexical returns from `define #:return` / `begin #:return`). Composite types are invariant; value-flow `Bot` expressions adapt to any expected type, `Bot` branches are excluded from branch `Row` agreement, and trailing statements after a `Bot` expression in sequential `begin` blocks are statically rejected. (By contrast, `(continue k ...)` carries `k`'s target answer type `Ans` on forward resumption—returning `Unit` along `drop-ret` for `#:drop`—and sits in tail position inside Dual clauses.)

### Lexical Regions and Bounds

Regions represent lexical lifetimes ordered by nesting depth:

- **Omitted region / `(min-reg)`**: Evaluates to the innermost enclosing `let` or local borrow frame in expressions, or a shared implicit call-site entry region $\rho_{\text{call}}$ in `define`/`lambda`/`define-sig` signatures; `(min-reg r1 r2 ...)` yields the region lattice meet ($r_1 \cap r_2 \cap \dots$).
- **`(global-reg)`**: The non-exiting static lifetime.
- **Named Regions (`[r (Region ...)]`) & `(reg-of x)`**: Bind explicit region parameters (with optional `<=` bounds) and refer to the region of an existing lexical binding `x`.
- **Explicit Region Cut (`(end-reg RegionExpr Expr+)`)**: Terminates all local lexical regions up through `RegionExpr` (such as `(min-reg)` or `(reg-of anchor)`) uniformly for the duration of `Expr+`, popping both shared (`any`) and exclusive (`aff`) borrow tags on host bindings immediately while revoking aliases, packed ADTs, closures, and protocol continuations referencing any cut region.
- **`#:escape` & Handler `#:reg`**: Marks escaping closures (`lambda #:escape`), continuations (`#:cont #:escape k`), and handlers (`with-alg (... #:escape)` / `#:reg r`) permitted to outlive the enclosing local frame.

Generics parameterize over regions, modalities, and signatures (including associated-type sharing equations via `#:with`):
```scheme
(define #:forall (T [r (Region <= s)] [m (Modal <= lin)])
    #:row ((Add T T #:with ((Out Int))))
    [(process [item (Ref r m T)]) Unit]
  ...)
```

---

## 4. Core Expressions & Control Flow

### Conditionals (`if`)

```scheme
(if condition then-expr else-expr)
```
Conditions evaluate to `Bool` (`#t` or `#f`). Non-`Bot` branches must produce unified types and matching capability row states. (Derived control-flow forms `when`, `unless`, `cond`, `and`, and `or` live in `std:prelude`, see Section 7.)

### Local Bindings (`let`, `letrec`)

```scheme
;; 1. Sequential let (let* semantics: left-to-right, monomorphic, body required)
(let ([x #:of Int 10]
      [y (+ x 20)])
  (+ x y))

;; 2. Named let (tail-recursive multi-exit loop -> with-alg_0 + fix)
(let loop ((count 10) (acc 0))
  (if (= count 0)
      acc
      (loop (- count 1) (+ acc count))))

;; 3. Mutually recursive local join blocks (non-first-class, tail-call only -> pure CFG blocks)
(letrec (([(even? [n Int]) Bool] (if (= n 0) #t (odd? (- n 1))))
         ([(odd?  [n Int]) Bool] (if (= n 0) #f (even? (- n 1)))))
  (even? 10))
```
`(let ((p1 e1) (p2 e2) ...) body...)` is **sequential (`let*`)**: it desugars to right-folded nested single-binding `let`s (equivalently nested IIFEs `((lambda (p1) ((lambda (p2) body...) e2)) e1)` lowered directly to join points without closure allocation), evaluating initializers strictly left-to-right and pushing a fresh LIFO lexical region per binding. A `let` form always requires at least one body expression, and local `let` bindings are always **monomorphic** (no implicit `let`-generalization). Both `named let` and `letrec` are local tail-call jump loops with early tail-call borrow cutoff; `letrec` bindings generalize only when explicitly annotated with `#:forall`.

### Pattern Matching (`elim`) & Reference Framing (Destructuring)

Coproducts, single-constructor products, and scalar literals are destructured through canonical, non-backtracking `elim` blocks (with single-constructor irrefutable patterns also usable directly in `let` bindings), supporting scalar constant patterns (`IntLit`, `BoolLit`, `CharLit`, `StringLit`), an optional trailing wildcard clause `(_ expr+)` whenever omitted variants' fields are trivially droppable or carry `std:Drop` (mandatory for open scalar types like `Int`/`Char`/`String`), and field-named patterns `[field pat]` for selecting a subset of struct fields:

```scheme
;; 1. Value coproduct elimination
(elim opt
  ((Some val) (+ val 1))
  ((None)     0))

;; 2. Whole-to-Parts Affine Framing: distributing (Ref r m ...) across ADT / Product fields
(elim (.&! opt)
  ((Some r-val) (set! (&* r-val) (+ (get (&* r-val)) 1)))
  ((None)       (Unit)))

(let (((Point rx ry) (.&! p)))
  (swap! rx ry))
```
When applied to `(Ref r m ADT)` (with `[m (Modal >= aff <= any)]`), `elim` / `let` destructuring consumes the parent `Ref` and distributes `(Ref r m ...)` pointwise across constructor fields in the **same region `r` and modality `m`** (respecting `#:opaque` / `#:priv` encapsulation; omitted sub-references drop trivially since `Ref` has lower obligation $l_0$).

### Type Annotations (`:`), Lambdas, and Contextual Application Typing

Any expression may carry an inline type annotation `(: expr Type)`:

```scheme
;; Unique concrete closure type (explicitly converted to (fn (Int) Int) via (fn:ptr inc))
(define inc (lambda ([x Int]) (+ x 1)))
(define inc-ptr #:of (fn (Int) Int) (fn:ptr inc))

;; Escaping capturing closure returns an opaque concrete Fn algebra
(define [(make-adder [x Int]) (opaque (Fn (Int) Int) #:reg (global-reg))]
  (lambda #:escape ([y Int]) (+ x y)))

;; Inline annotation & bidirectional argument typing for higher-order calls
(map my-points (lambda (p) (. p x))) ; my-points resolves first -> propagates Point into p
(Ord:compare (: (default) Int) (default))
```

In an application `(f a1 a2 ...)`, known types from non-`lambda` arguments flow top-down into unannotated `lambda` parameters in the same call. Every `(lambda ...)` carries its own unique concrete type implementing `Fn`; converting a capture-free `define` function or `lambda` to a `(fn ...)` pointer uses explicit `(fn:ptr ...)`, unmarked capturing `lambda` stays downward in `(min-reg)`, and escaping with captures uses `(lambda #:escape ...)` (returning `(opaque (Fn ...) #:reg r)` or explicitly wrapped in `(Box (dyn ...))`).

### Process Abort (`abort-process`)

```scheme
(abort-process "unrecoverable internal invariant violation")
```
Evaluates to `Bot` and terminates execution immediately (stopping the isolated module/unit in the image world, or the OS process in the native world) without stack unwinding or linear cleanup invocation.

---

## 5. Core Reference Primitives & `manual-proof` Boundaries

### 1. Borrowing Primitives (`.&`, `.&!`, `.*`, `&*`, `ref:proj`, `ref:dyn`)

Creating a reference from an existing binding or place path `(. target field ...)` is always explicit:
- `(.& [#:reg r] val)` (alias `(& [#:reg r] val)`): Shared read-only borrow (`view`) in region `r` (defaulting to `(min-reg)`). Generates `(Ref r any T)`. Attaches a `.shared` borrow tag in region `r` to the source binding (freezing by-value moves and `.excl` borrows while still permitting further `.shared` borrows).
- `(.&! [#:reg r] val)` (alias `(&! [#:reg r] val)`): Exclusive mutable borrow (`lease`) in region `r` (defaulting to `(min-reg)`). Generates `(Ref r aff T)`. Attaches an `.excl` borrow tag in region `r` to the source binding (freezing all access and further borrows until region `r` exits).
- `(ref:proj ref field)`: Consumes/narrows an existing `(Ref r m Struct)` to `(Ref r m Field)` while **preserving its outer region `r` and modality `m`** (unlike `(.& ...)` / `(.&! ...)`, which allocate a fresh borrow in `(min-reg)` unless `#:reg r` is specified).
- `(ref:dyn [SigExpr] ref-expr)`: Casts `(Ref r m ConcreteAlg)` to `(Ref r m (dyn Sig))` while preserving `r` and `m`.
- `(.* ref)` (alias `(get ref)`): Privileged dereference.
- `(&* val)`: Syntactic reborrow coercion. Narrows region lifetime ($r_{\text{dst}} \le_F r_{\text{src}}$) and/or freezes mutability (`aff` to `any`), traversing trivially-expandable composite structures fieldwise.
- **Borrow Region, Tail-Call Cutoff & Early Region Cut (`end-reg`)**: `(.& val)` and `(.&! val)` create references (always lower bound $l_0$, leaving cleanup obligations on the host value) scoped at the type level to `(min-reg)`—the innermost enclosing `let` or local borrow frame—unless a wider enclosing region is supplied explicitly via `#:reg r`. For **tail calls**, argument-evaluation and local borrow regions terminate *after evaluating the call's arguments and before performing the tail jump*, freeing those local frames early and rejecting any escape into the evaluated arguments. Borrow restoration obeys one uniform lexical mechanism across both shared (`any`) and exclusive (`aff`) borrows:
  1. **Natural `let`-Region Exit**: Borrows scoped to `(min-reg)` pop their borrow tags automatically upon exiting the enclosing `let` or local borrow region. Explicit outer `#:reg r` borrows additionally require $r \le_F \text{reg\_def}(x)$ (ensuring the borrowed binding outlives `r`) and keep the borrow tag active for the remainder of target region `r`.
  2. **Explicit Early Region Cut (`(end-reg r expr+)`)**: Wrapping the remainder of a scope in `(end-reg r expr+)` terminates all local regions $\le_F r$ (such as `(min-reg)` or `(reg-of anchor)`) uniformly across both shared (`any`) and exclusive (`aff`) loans: inside `expr+`, outer host bindings pop their borrow tags immediately while all aliases, packed ADTs, closures, tags, and continuations referencing any cut region are statically disabled. After a non-divergent `end-reg` branch reaches a merge point, any subsequent use of bindings whose types still mention the severed region(s) is statically rejected.
  3. **Immobility & Suspended Protocol Frames**: While a binding carries any active borrow tag, by-value moves on the binding are statically rejected. Protocol frames suspended across `call/alg` / `#:effect` points likewise freeze internal places, while explicit self-referential structures are isolated via `manual-proof` constructors and safe `lease` scopes.

### 2. Core Reference Operations (`get`, `replace`) & `manual-proof`

- `(get ref)` or `(.* ref)`: Privileged dereference. Strictly requires the referent type to be copyable ($u_\omega \le_U \text{upper}(\text{tyMod}(A))$).
- `(replace ref new-val)`: Universal $1$-in-$1$-out state replacement ($S \times A \to S \times A$). Conserves resources without duplication or destruction. Valid for arbitrary modalities (including strict linear resources).
- `#:manual-proof` and `(manual-proof [StringLit] BlockBody)`: Explicit boundary separating **external proof obligations** from **internal discharge**:
  - **External obligation (`#:manual-proof`)**: `(define #:manual-proof ...)`, `[#:manual-proof (m ...) Ret]`, `(define-sig #:manual-proof ...)`, and `extern #:abi C` declare an invariant the compiler cannot check automatically. Marking a function `#:manual-proof` does **not** unlock its own body; unchecked calls inside its body still require an explicit `(manual-proof ...)` block.
  - **Internal discharge**: `(manual-proof [StringLit] BlockBody)` (with an optional leading rationale string) unlocks `#:manual-proof` calls, `extern #:abi C`, and `std:raw` primitives within its lexical scope; `(define-alg #:manual-proof ...)` / `(alg #:manual-proof ...)` discharges a signature-level `#:manual-proof` obligation. Neither ever disables modality, region, borrow, or protocol checking.

*(Surface place sugars `.` and `set!` live in `std:prelude`, Section 7; `lease`/`transit!`, `std:Drop`, `std:raw`, and container APIs live in Section 8.)*

---

## 6. Signatures, Protocols & Algebras

Interaction in `irinquia` is formulated as turn-based dialogue games on pointed bipartite graphs $(G, q_0)$ ($G = (Q_P, Q_D, q_0, \Sigma_{\text{act}}, \delta, \Omega)$) between two polarized participants:
- **Dual** ($Q_D$): The reactive service/responder implementing algebra handlers (negative polarity).
- **Primal** ($Q_P$): The active driver/initiator invoking operations and handling external choice responses (positive polarity).

A `define-sig` declares a pointed bipartite protocol with initial state $q_0$, while static algebras (`define-alg`, `with-alg` entries in `Row`) and dynamic algebra references (`(Ref r m (dyn Sig))` / `(Box (dyn Sig))`) serve as **entry interfaces** exposing basepoint transitions $\Sigma_{\text{act}}(q_0)$ and state-orthogonal passive methods $\Sigma_{\text{pass}}$. Once a protocol session is entered via `call/alg`, intermediate Primal nodes $q_P \in Q_P$ remain scoped to that `call/alg` session.

### 1. Bipartite Protocol Definitions (`define-sig`)

```scheme
(define-sig #:forall ([Item Type]) AsyncStream
  #:cont StreamTag

  (primal consumer-ready
    [(pull) stream-producing])

  (dual stream-producing
    [(yield [item Item]) consumer-ready]
    [(finish) #:fin]))
```

- **Edges Are Methods; Side Follows the Target Node**:
  - Protocol nodes are abstract type-level states, while operations/methods are directed edges; every edge executes on the **side of its target node** (edges targeting `primal` run on Primal; edges targeting `dual` run on Dual).
  - The first `primal` node is the initial state $q_0 \in Q_P$.
  - Cross-side edges `[(action params...) target-node | #:fin]` transfer control to the opposite side (`Bot` on the sender, passing `#:cont k` to the receiver as the target node's edge selector).
  - Self-loop edges `[(op params...) #:ret Type]` ($q \to q$) start and end at the same node on either `primal` or `dual`: they execute as synchronous state-scoped methods returning `Type` without switching protocol state or passing `#:cont k` (implemented as `define` items in the Dual algebra for `primal` nodes and as peer clauses in `call/alg` for `dual` nodes under `Any` capture scaling).
  - **`#:effect` Shorthand & Initiator Subgraphs**: `[#:effect (op params...) Ret]` is top-level 2-state round-trip sugar ($q_P \to q_D \to q_P$). Inside a multi-state protocol signature, top-level `[#:effect ...]` attaches to the initial state $q_0$ as a 2-state round-trip subgraph disjoint from the main protocol nodes.
  - Active protocol signatures declare `#:cont TagName` to name the prompt tag used for `Row` lookup; passive single-state signatures omit `#:cont` (`#:mode #:passive`).
- **`#:drop` / `#:no-drop`**: Symmetrically controls whether a `primal` or `dual` node $q_s$ admits the auto-generated `drop` bridge edge. When permitted (`#:drop`, default), taking `drop` targets an opposite-side cleanup state $q_{\bar{s},\text{drop}}$ (running `std:Drop` destructors, optional Dual `(#:drop ...)` clauses, and ambient `#:row` effects on $\bar{s}$) whose sole outgoing edge `drop-ret` returns `Unit` to a local terminal state $q_{s,\text{drop-ret}}$ on the dropping side $s$ so $s$-side locals and any scope-exit return value remain live in $s$'s region. Omitting `#:cont` on a handler binds `_k`, and exiting scope implicitly with `k` live invokes `drop` at scope exit.

### 2. Algebras, Partial Functors & Execution Modes (`define-alg`, `alg`, `with-alg`, `with-alg*`)

```scheme
(define #:forall ([r (Region)])
    [(make-packet-stream [q (Ref r aff PacketQueue)])
     (opaque (AsyncStream Packet) #:mod aff #:reg r)]
  (alg (AsyncStream Packet)
    #:mode #:hybrid

    (node stream-producing
      ((pull #:cont k)
       (let ((pkt (dequeue! (&* q))))
         (if (null? pkt)
             (continue k finish)
             (continue k yield pkt)))))))
```

- **Algebra Forms & Scoped Installation (`with-alg`, `with-alg*`)**: `define-alg` defines static 0-arity models, SAM single-method implementations, and `#:partial` functor templates. Parameterized functors and runtime-capturing factories are ordinary `define` functions constructing ID-agnostic `(alg SigHead ...)` values and returning `(opaque Sig ...)` (marked `#:erasable` when capture-free), or referenced behind `(Ref r m (dyn Sig))` / `(Box (dyn Sig))`. `with-alg` (and sequential `with-alg*`, which expands to nested `with-alg`) activates any algebra expression over a lexical scope, installing it into `Row` under either the default `(Sig, Type*)` key or an installation-site `#:id` slot `(cur-mod:id, Sig)` (plus optional `#:ambient`) and establishing a prompt delimiter when active (`#:cont`), optionally pinning an outer handler target region via `#:reg r` (or `#:escape`):
  ```scheme
  (with-alg ((make-prefix-logger "[INFO]")
             (list-ord #:elem asc-ord))
    (log-info "sorted!")
    (sort xs))
  ```
- **Partial Algebras & Repeatable `#:from Expr`**:
  - `define-alg #:partial` expands into an `#:erasable` member-row-polymorphic functor taking a trailing rest algebra over an anonymous structural signature `(sig #:tail s ...)` and returning `(sig #:tail s <provided...> ...)` (preserving fixed `(type ...)` equations). General parameterized partial functors written with `define` accept runtime values, borrows, or `#:row` capabilities alongside a trailing `(sig #:tail s ...)` parameter and return `(opaque (sig #:tail s ...) #:mod m #:reg r)` (or a closed nominal `(opaque NominalSig ...)`).
  - Repeating `#:from f1 #:from f2` inside `define-alg`, `(alg ...)`, or `with-alg` expands strictly right-associatively to `(f1 (f2 (alg <inferred-rest-sig> <local-items...>)))`: member-row checking enforces pairwise disjointness across all `#:from` layers and local items, and at the outermost nominal `SigHead` boundary the closed item set is checked for exact membership and completeness against the target `define-sig`.
  ```scheme
  (with-alg (((DbSession PgConn)
              #:from (make-tx-base "[DB]")
              #:from tx-rollback-base
              (define (exec [sql String]) (run-sql sql))
              (node tx-opening ...)
              (node tx-committing ...)))
    ...)
  ```

#### Execution Modes & Custom Allocators (`#:mode`, `#:alloc`)

| Mode | Contract & Constraints |
| :---: | :--- |
| `#:mode #:hybrid` | **Default**. Supports both acyclic segments and bounded/recursive nesting across suspension points. |
| `#:mode #:flat` | Executes without stacklet allocation; statically rejects unbounded recursion across suspension points (acyclic and bounded cyclic alternation are allowed). |
| `#:mode #:stacklet` | Supports unbounded call depths across suspension points; accepts optional `#:alloc` implementing `StackletAllocator`. |
| `#:mode #:passive` | Prompt-free direct calls; default for signatures without `#:cont`. |

```scheme
(with-alg (((make-packet-stream (.&! queue)) #:mode #:flat)) (stream-worker))
(with-alg (((make-packet-stream (.&! queue)) #:mode #:stacklet #:alloc my-slab #:escape)) (stream-worker))
(with-alg* ((make-prefix-logger "[DBG]") ((ParseSource) ...)) (run-loop))
```
*(See Section 8.5 for the `StackletAllocator` signature used by `#:alloc`.)*

### 3. Primal Interaction (`call/alg`), Continuations (`continue`) & Local Tail Automata

```scheme
(call/alg (DbSession DbConn) #:start (idle 0)
  (node (idle retries)
    (log-note (.& conn) "attempting tx")
    (call/alg (begin-tx conn)
      [(started) (in-tx 0)]
      [(busy _e) (if (< retries 3) (idle (+ retries 1)) #f)]))
  (node (in-tx attempts)
    (elim (exec "UPDATE accounts ...")
      ((Ok _rows)
       (call/alg (commit)
         [(should-retry? _err) (< attempts 2)] ; Dual #:ret self-loop
         [(committed) #t]
         [(conflict) (in-tx (+ attempts 1))]))
      ((Err _e)
       (call/alg (rollback) [(rolled-back) #f])))))
```

- **Ordinary Call Syntax**: Passive signature methods `[(m ...) Ret]` and top-level `[#:effect (op ...) Ret]` operations are invoked via ordinary function application `(m args...)` / `(op args...)`. Explicit `#:id`-keyed entries are invoked either through the ID's namespace prefix `(my-id:op args...)` (or `(mod:my-id:op args...)`) or explicitly via `(#:id my-id op args...)` / `(call/alg #:id my-id ...)`.
- **Protocol Automata (`call/alg`)**: Multi-state protocols use `call/alg` on the Primal side—either as a single advancing step `(call/alg (initial-edge args...) [(branch-edge-1 params...) body-1...] ...)` or as a multi-node Primal automaton `(call/alg (SigName ...) #:start (q0 args...) (node (q_P params...) body...) ...)`, where the outer `(SigName ...)` header pins the active protocol instance in `Row` and threads its linear protocol continuation implicitly through `node` clauses.
- **Continuation Transfer (`continue`) & Method Sugar (`(method k args...)`)**:
  Continuations are first-class single-shot values (`Cont`, $\text{upper}(\text{tyMod}(k)) \le_U u_1$) transferred explicitly via `continue`:
  - `(continue k #:resume val)`: Resumes a 2-state `[#:effect ...]` continuation with payload `val` (type `Ans`).
  - `(continue k branch-tag val...)` (or `(continue k Sig:(node:)branch-tag val...)`): Dispatches control along outgoing Dual edge `branch-tag` with payload `val...` (type `Ans`). Bare `branch-tag` is unambiguous whenever `k`'s type `(Cont r m Sig q_D Ans)` is known.
  - `(method k args...)`: Every cross-side transition edge `Sig:(node:)method` also acts as a polymorphic shorthand `(lambda (k args...) (continue k Sig:(node:)method args...))` following ordinary path resolution rules (`#:resume` and `#:drop` are `continue`-only tags).
  - `(continue k #:drop)`: Invokes the symmetric `drop` / `drop-ret` teardown bridge (`Unit`), returning to the current block.
- **Tail-Position & Early Return**: Forward `continue` transfers sit in tail position inside Dual handler clauses (`call/alg` returns through its unified `branches...`, yielding `Bot` only when every branch diverges or tail-loops). `call/alg` `node` clauses, `named let` loops, and `letrec` bindings are local tail-call jump points invoked strictly in **tail position** (with tail-call region cutoff before the jump). `(define #:return ret (name args...) body...)` / `(begin #:return ret body...)` bind a strictly downward, non-escaping return continuation `(ret val)` (`Bot`).

### 4. Dynamic Protocol Objects (`(Ref r m (dyn Sig))` / `(Box (dyn Sig))`)

Because `(dyn Sig)` has kind `Unsized`, dynamic dispatch operates through `(Ref r m (dyn Sig))` or heap `(Box (dyn Sig))`. Mutable or session state lives inside the algebra's captured environment, and `(ref:dyn (.&! st))` casts `(Ref r m ConcreteAlg)` into `(Ref r m (dyn Sig))` while preserving `r` and `m`:

```scheme
(define #:forall ([r (Region)])
    [(consume-stream [s (Ref r aff (dyn (AsyncStream Packet)))]) Unit]
  (with-alg (s)
    (call/alg (pull)
      [(yield pkt) (process-packet pkt)]
      [(finish)    (print "Stream completed\n")])))

(let ((st (make-packet-stream (.&! queue))))
  (consume-stream (ref:dyn (.&! st))))
```

Here `consume-stream` consumes `s` (`aff`, $l_0, u_1$) by installing it via `with-alg` for the prompt-delimited protocol interaction (while a passive read-only signature can use shared `(Ref r any (dyn Sig))`), leaving the concrete `st` host alive on the caller's stack for subsequent borrows or clean drop after `consume-stream` returns.

---

# Part II — Standard Library & Prelude (`std:prelude`, `std:*`)

## 7. Prelude Forms & Surface Sugars (`std:prelude`)

These forms are provided by `std:prelude` (expressible as ordinary user-level types, signatures, and elaborator sugars rather than privileged core primitives):
- **Core Prelude Types & Signatures**: `Unit` (`(define-type Unit (Unit))` with value `(Unit)` / `unit`) and `Fn` (cached ordinary callable signatures keyed by full call header `(Fn (F A B) ... C)`).
- **Short-Circuit Control Flow (`when`, `unless`, `cond`, `and`, `or`)**:
  ```scheme
  (when condition stmt-1 stmt-2)
  (unless condition stmt-1)
  (cond ((< x 0) -1) ((= x 0) 0) (else 1))
  (and (has-key? (.& map) k) (update! (.&! map) k))
  ```
  Conditions evaluate to `Bool`. In `(cond ...)`, non-`Bot` branches must produce unified types and matching capability row states. `(when cond body...)` / `(unless cond body...)` evaluate `body...` when `cond` is `#t` / `#f` and yield `(Unit)` otherwise. `(and e1 e2 ...)` and `(or e1 e2 ...)` short-circuit left-to-right (`#t` / `#f` on 0 args) with sequential borrowing across operands and branch joining at short-circuit exits.

### 1. Place Projection (`.`) & Place Assignment (`set!`)

- **Dot Notation (`.`)**: `(. target accessor ...)` is a **static place and product-projection lens** (function and method chains use `->` or `doto`):
  - **Visible Product Field (`field`)**: Projects a struct field on a statically known product type when visible (`#:opaque` types and `#:priv` fields restrict `.` projection to the defining module). Reading via `(. target field)` copies by value ($u_\omega \le_U \text{upper}(\text{tyMod}(\text{FieldType}))$) without consuming a local binding when sibling fields are `lin`.
  - **Explicit Dereference (`*` / `.*`)**: `(. r *)` / `(. r .*)` $\Longrightarrow$ `(get r)`. When `*` is followed immediately by `field` on `r : (Ref r m Struct)`, `(. r * field)` projects directly to the field before copying, checking $u_\omega$ only on `FieldType`.
  - **Borrowing Projected Paths**: Wrap paths in prefix `(.& [#:reg r] (. target field ...))` / `(.&! [#:reg r] (. target field ...))`, or use `(ref:proj r field)` to preserve an incoming reference's outer region `r`.
  ```scheme
  (define id (. u id))                               ; copy any field even if u has lin siblings
  (let ((r-pos (.&! (. player pos))))                ; let-bound borrow in (min-reg)
    (define r-x (ref:proj r-pos x))                  ; narrow Ref r_outer aff Pos -> Ref r_outer aff Int32
    (-> matrix (matrix:slice 0 10) (matrix:transpose) (matrix:ref 1 2)))
  ```
- **Place Assignment (`set!`)**: `(set! place new-val)` expands to `replace` + `drop/auto`:
  - **Existing `(Ref r aff T)`**: `(set! ref new-val)` $\Longrightarrow$ `(drop/auto (replace ref new-val))`.
  - **Local variable binding `x`**: `(set! x new-val)` $\Longrightarrow$ `(drop/auto (replace (.&! x) new-val))` (subject to active borrow/deprivation checks on `x`).
  - **Static `.` place path**: `(set! (. p x) new-val)` / `(set! (. r * x) new-val)` $\Longrightarrow$ `(drop/auto (replace (.&! (. p x)) new-val))` (requiring visible fields and `aff` references along the path).
  - **Custom places**: Extensible via place protocols (e.g. `lease` / setter signatures).

### 2. Pipelines & Chaining (`->`, `doto`)

- **Thread-First Pipeline (`->`)**: Threads an expression as the first argument through a sequence of forms (insert `(&* ...)` explicitly when narrowing a reference region or freezing `aff` to `any`):
  ```scheme
  (-> data
      (process-step1 10)
      (process-step2 "tag")
      (format-output))
  ;; Expands to: (format-output (process-step2 (process-step1 data 10) "tag"))
  ```
- **Mutation Cascade (`doto`)**: Evaluates an initial expression, binds it to a temporary local place `tmp`, executes each step sequentially—passing `(&! tmp)` (or `(& tmp)`) when the step's first parameter expects a `(Ref ...)`—and returns `tmp`:
  ```scheme
  (doto (Canvas:new 800 600)
    (set-background! Color:Black)
    (draw-line! (Point 0 0) (Point 100 100))
    (render!))
  ```

---

## 8. Standard Library Facilities (`std:*`)

### 1. Staged Place Transit (`lease`, `transit!`, `std:ref:TransitPlace`)

Pure standard-library lens facility for non-trivial computed, packed, copy-on-write, or checked places (e.g. bitfields, `CowTree` paths, checked invariant wrappers), modeled as a 4-step bipartite protocol (`init -> send -> operate -> write -> #:fin`):

```scheme
(define-sig #:forall (T) std:ref:TransitPlace
  #:cont transit-place
  (primal init
    [(mk-lease) send])
  (dual send
    [(send [ref (Ref (min-reg) aff T)]) operate])
  (primal operate
    [(commit) write])
  (dual write #:no-drop
    [(done) #:fin]))

;; Usage & expansion of (let (((lease ref) alg-expr)) body ...)
(let ((t (.&! tree)))
  (let (((lease ref) (cow:lease-at t key)))
    (set! (&* ref) new-val)
    (transit! ref)))

;; Expands to:
(with-alg (alg-expr)
  (call/alg (mk-lease)
    [(send ref) body ...]))
```

1. **Place Injection & Fallible Acquisition**: `alg-expr` captures its target container/key in its closure environment (keeping the outer container `dep`-locked for the `let` block). If `dual send` cannot acquire a staging slot, it finishes cleanly without running `body ...`.
2. **Optional Commit (`operate` is droppable)**: Exiting `body ...` normally or unwinding without calling `transit!` discards/rolls back the staging buffer.
3. **Linear-Safe `transit!`**: `(transit! ref)` consumes `ref` by move (working cleanly even when `T` is `lin` or `aff`) and expands to `(call/alg (commit) [(done) (Unit)])`. The 2-arg form `(transit! ref val)` expands to `(begin (set! (&* ref) val) (transit! ref))` when `T` is droppable or implements `std:Drop`.
4. **Mandatory Return (`dual write #:no-drop`)**: After persisting the committed value, `dual write` resumes Primal via `(continue k done)` so `body ...` computes and returns its own answer type cleanly.

### 2. Container Indexing & Disjoint Framing (`Vec`, `Slice`, `Box`)

Containers whose elements reside directly in memory (`Vec`, `Slice`, `Array`, `Box`) unify shared and mutable indexing into modality-polymorphic functions returning `(Option (Ref r m T))` with `[m (Modal >= aff <= any)]` (e.g. `(vec:at (.& vec) 3)` for `any`, `(vec:at (.&! vec) 3)` for `aff`):
```scheme
(let ((v (.&! vec)))
  (elim (vec:at v 3)
    ((Some slot) (set! (&* slot) 42))
    ((None)      ...)))
```
Simultaneous disjoint multi-element borrows split `(Slice r m T)` via `slice:split-at`, `slice:split-first`, and `vec:disjoint-at` (checking `i != j` and bounds once at the split point). Transparent structs split simultaneously via `elim`/`let` on `(Ref r m S)`, and compound `#:opaque` containers expose explicit `split-*` helpers.

### 3. Dynamic Modality (`Dyn`), Shared Containers & Concurrency

- **Scoped Shared Mutation**: Multi-callback or cross-closure shared mutable state in a lexical scope is modeled with `with-alg` handlers in `Row`.
- **Dynamic Modality Checking (`(Dyn r m T)`)**: Standard-library runtime-modality container wrapping `(std:raw:Uninit T)` with runtime `{oblig, upper, readers}` tracking, accessed sequentially via exclusive `(.&! box)`:
  1. When `T` is trivially droppable ($l_0$), `(Dyn (global-reg) aff T)` checks upper bounds/borrows at runtime with trivial reclamation.
  2. When `T` has `(std:Drop T)` (or is constructed with an explicit cleanup callback `dispose` in region `r`), the container stays `lin` ($l_1$) and implements `std:Drop` to dispose remaining values automatically on exit.
  3. When neither `std:Drop` nor `dispose` is supplied for a `lin` payload `T`, the container stays `lin` without `std:Drop`, forcing explicit resolution via `(dyn:finish! box)` (returning `(Option T)`).
- **Shared Heap & Sync Primitives (`Rc`, `Arc`, `Mutex`, `std:Send`, `std:Share`, `spawn`)**: Shared containers expose fallible borrow / `lease` interfaces yielding `(Option (Ref r aff T))` based on runtime refcount or lock checks. Passive marker signatures (`std:Send` / `std:Share`) separate thread-safe containers (`Arc`, `Mutex`) from single-thread `Rc`, while OS thread entry closures (e.g. `spawn`) require capture-free `(fn () ...)` (or `(spawn-with arg f)` / `(Box (dyn Task))` / outer scoped region bound for joined threads) and `std:Send` captures, keeping local-region `with-alg` continuations confined to their originating thread.

### 4. Raw `manual-proof` Primitives (`std:raw`)

Low-level libraries isolate unchecked operations inside `(manual-proof ["reason"] Expr+)` / `#:manual-proof` using `std:raw`:
- `(std:raw:Uninit T)`: Uninitialized/conditionally moved storage slot with static modality `aff` ($l_0$) even when `T` is `lin`.
- `(std:raw:transmute [TargetType] expr)` (and inferred 1-arg `(std:raw:transmute expr)`): Type, modality, or region reinterpretation inside `manual-proof`.
- Raw memory/pointer operations: `std:raw:alloc`, `std:raw:dealloc`, `std:raw:ptr-read`, `std:raw:ptr-write`, and `std:raw:ptr-offset`.

### 5. Compiler-Hooked Standard Signatures (`std:Drop`, `AutoDrop`, `StackletAllocator`)

These signatures live in `std` and are hooked by scope exit, `#:drop`, `set!`, or `#:alloc`:
- **Linear Destructors (`std:Drop`)**:
  ```scheme
  (define-sig #:forall ([T (Modal <= rel)]) std:Drop
    [(drop [val T]) Unit])
  ```
  The bound `[T (Modal <= rel)]` restricts `std:Drop` to `lin` and `rel` types ($l_1$). When an $l_1$ binding with an active `(std:Drop T)` instance in `Row` goes out of scope, unwinds via `#:drop`, or is overwritten via `set!`, `(std:Drop:drop val)` is synthesized at the end of its lexical region (after evaluating the block's result). `std:Drop` is an ordinary signature whose body may freely invoke active `#:row` protocols; $l_0$ (`aff`/`any`) values—including `(Ref r m T)` handles—reclaim trivially on scope exit.
- **Generic Container Cleanup (`(drop/auto val)` & `(AutoDrop T)`)**: Handles arbitrary modalities uniformly (used by `set!` and generic containers such as `(define-alg #:forall (T) #:row ((AutoDrop T)) (std:Drop (Vec T)) ...)`):
  - When $\text{lower}(\text{tyMod}(T)) \le_L l_0$ (`aff` or `any`, including `[T (Modal >= any)]` / `[T (Modal >= aff)]`), `(AutoDrop T)` holds trivially and `(drop/auto val)` evaluates to `(Unit)`.
  - When $\text{lower}(\text{tyMod}(T)) = l_1$ (`lin` or `rel`), `(AutoDrop T)` delegates to `(std:Drop T)` in `Row`.
  - On unconstrained generic `U` in container definitions (`define-type #:forall (U) Vec`), `(AutoDrop U)` propagates as a deferred constraint triggered only when `(Vec U)` is actually dropped.
- **Custom Stacklet Allocators (`StackletAllocator`)**: Used by `with-alg` `#:alloc` under `#:mode #:stacklet` / `#:hybrid`:
  ```scheme
  (define-sig #:forall (T) StackletAllocator
    [(alloc-stacklet [alloc (Ref (min-reg) aff T)] [size USize] [align USize]) (Option StackletView)]
    [(free-stacklet [alloc (Ref (min-reg) aff T)] [view StackletView]) Unit])
  ```

---

# Part III — Grammar Reference

## 9. Consolidated EBNF Grammar

```ebnf
(* `(`/`)` and `[`/`]` are interchangeable: every `(...)` below may be written
   `[...]` and vice versa, as long as the pair matches.  The grammar spells the
   delimiter of each production for readability only -- no production is
   recognized by its bracket shape (see §1 "Delimiters and Equivalence"). *)

Program         ::= TopLevelForm*

TopLevelForm    ::= ModuleDecl | ImportDecl | ExportDecl
                  | DefVal | DefFn | ExternDecl | DefType | DefSig | DefAlg

;; Modules
ModuleDecl      ::= "(" "module" ModulePath ("#:no-prelude")? ("#:shadowable")? ")"
ImportDecl      ::= "(" "import" ModulePath ImportMod* ")"
ImportMod       ::= "#:as" ModuleAlias
                  | "#:qualified"
                  | "#:using" "(" ImportItem* ")"
                  | "#:excluding" "(" ImportItem* ")"
                  | "#:renaming" "(" RenamePair+ ")"
                  | "#:shadow"
ImportItem      ::= SymbolName | SigHead | "(" "#:id" AlgId ")"
RenamePair      ::= "(" SymbolName SymbolName ")"
ExportDecl      ::= "(" "export" ImportItem+ ")"

;; Bindings & Functions
DefVal          ::= "(" "define" ("#:pub")? ("#:shadowable")? ("#:shadow")? BindingId ("#:of" TypeExpr)? Expr ")"

DefFn           ::= "(" "define" ("#:pub")? ("#:shadowable")? ("#:shadow")? ("#:manual-proof")? ("#:erasable")? ("#:abi" AbiTag)? ("#:return" ReturnId)? Quantifiers? ("#:row" RowExpr)? FnHeader BlockBody ")"
ExternDecl      ::= "(" "extern" "#:abi" AbiTag ExternFn+ ")"
ExternFn        ::= "[" "(" FnName ExternParam* ")" TypeExpr ("#:link-name" StringLit)? "]"
ExternParam     ::= TypeExpr | "[" BindingId TypeExpr "]"
FnHeader        ::= "(" FnName DeclParam* ")"
                  | "(" "(" FnName DeclParam* ")" TypeExpr ")"   (* return type inline *)
Quantifiers     ::= "#:forall" "(" QuantParam* ")"
QuantParam      ::= TypeVar
                  | "[" TypeVar KindExpr "]"
                  | "[" RegionVar ("Region" | "(" "Region" RegionBound? ")") "]"
                  | "[" ModalVar ("Modal" | ModalConstraint) "]"
                  | "[" SigRowVar "SigRow" "]"

SigKind         ::= "(" SigName TypeArg* ("#:with" "(" SharingEq+ ")")? ")"
                  | "(" "sig" ("#:tail" SigRowVar | "#:closed")? SigItem* ("#:with" "(" SharingEq+ ")")? ")"
                  | "(" "Fn" FnStage+ TypeExpr ")"
                  | "(" "forall" "(" QuantParam+ ")" SigKind ")"
SharingEq       ::= "(" AssociatedType TypeExpr ")"
RegionBound     ::= "<=" RegionExpr
ModalConstraint ::= "(" "Modal" ModalBound+ ")"
ModalBound      ::= ("<=" | ">=") ModalExpr
ModalExpr       ::= "zero" | "aff" | "any" | "dep" | "lin" | "rel"
                  | "(" ("0" | "1") ("0" | "eps" | "1" | "omega") ")"
RegionExpr      ::= RegionVar
                  | "(" "global-reg" ")"
                  | "(" "min-reg" RegionExpr* ")"
                  | "(" "reg-of" BindingId ")"
KindExpr        ::= "Type"
                  | "Unsized"
                  | "Region" | "(" "Region" RegionBound? ")"
                  | "Modal" | ModalConstraint
                  | "SigRow"
                  | SigKind
SigExpr         ::= "(" SigName TypeArg* ("#:with" "(" SharingEq+ ")")? ")"
                  | AnonSigExpr
AnonSigExpr     ::= "(" "sig" ("#:tail" SigRowVar | "#:closed")? SigItem* ("#:with" "(" SharingEq+ ")")? ")"
ProtocolExpr    ::= "(" SigName TypeArg* ")"

FnParam         ::= BindingId
                  | "[" BindingId TypeExpr "]"
DeclParam       ::= FnParam
                  | "[" KwTag TypeExpr Expr? "]"
                  | "[" KwTag "#:row" RowField "]"
SigParamSpec    ::= DeclParam
                  | "[" TypeExpr "]"

(* Parameter and field annotations are positional: `(name Type)`.  `#:of` never
   appears in a parameter list or a field declaration -- it annotates bindings
   (`let`, `define` values) only, and both compilers reject it there. *)

;; Type Definitions
DefType         ::= "(" "define-type" ("#:pub")? ("#:opaque")? ("#:mod" ModalExpr)? Quantifiers? TypeSpec ")"
TypeSpec        ::= TypeName ("#:abi" AbiTag)? TypeBody*
                  | "(" TypeName ("#:abi" AbiTag)? FieldDecl+ ")"
AbiTag          ::= "C"
TypeBody        ::= "(" ("#:priv")? VariantName FieldDecl* ")"
FieldDecl       ::= "[" ("#:priv")? FieldName TypeExpr "]" | "[" ("#:priv")? TypeExpr "]"

;; Signatures & Algebras
DefSig          ::= "(" "define-sig" ("#:pub")? ("#:manual-proof")? Quantifiers? SigName SigOpt* SigItem* ")"
SigOpt          ::= "#:cont" TagName
SigItem         ::= SigTypeDecl
                  | SigMethodDecl
                  | SigEffectDecl
                  | ProtoNode
SigTypeDecl     ::= "(" "#:type" AssociatedType KindExpr? ")"
SigMethodDecl   ::= "[" ("#:manual-proof")? Quantifiers? "(" MethodName SigParamSpec* ")" TypeExpr "]"
SigEffectDecl   ::= "[" "#:effect" "(" EffectName SigParamSpec* ")" TypeExpr "]"

SigHead         ::= SigExpr
SamBody         ::= "(" FnParam* ")" BlockBody
                  | "#:fn" Expr
DefAlg          ::= "(" "define-alg" ("#:pub")? ("#:manual-proof")? ("#:partial")? Quantifiers? ("#:row" RowExpr)? SigHead DefAlgOpt* (SamBody | AlgItem*) ")"
DefAlgOpt       ::= "#:mode" ModeTag
                  | "#:as" AlgName
                  | ("#:as-ty" | "#:as-type") TypeName
                  | "#:ambient"
                  | "#:erasable"
                  | "#:id" AlgId
                  | "#:from" Expr
                  | "#:shadowable"
                  | "#:shadow"
ModeTag         ::= "#:hybrid" | "#:flat" | "#:stacklet" | "#:passive"
AlgExprOpt      ::= "#:mode" ModeTag
                  | "#:from" Expr
AlgItem         ::= "(" "type" AssociatedType TypeExpr ")"
                  | DefFn
                  | DefEffectFn
                  | AlgNodeDef
                  | "(" "#:drop" BlockBody ")"
DefEffectFn     ::= "(" "define" "#:effect" "(" EffectName FnParam* ("#:cont" ("#:escape")? ContId)? ")" BlockBody ")"
AlgNodeDef      ::= "(" "node" StateId HandlerClause* ")"
HandlerClause   ::= "(" "(" ActionName FnParam* ("#:cont" ("#:escape")? ContId)? ")" BlockBody ")"

;; Bipartite Protocol Nodes (within define-sig; [#:effect ...] is strictly top-level sugar)
ProtoNode       ::= "(" ProtoPolarity StateId ProtoOption* ProtoItem* ")"
ProtoPolarity   ::= "primal" | "dual"
ProtoOption     ::= "#:drop" | "#:no-drop"
ProtoItem       ::= "[" "(" ActionName SigParamSpec* ")" ProtoTarget "]"
ProtoTarget     ::= StateId | "#:fin" | "#:ret" TypeExpr

;; Expressions & Blocks
BlockBody       ::= BlockItem* Expr
BlockItem       ::= InternalDef | Expr
InternalDef     ::= "(" "define" BindingPattern ("#:of" TypeExpr)? Expr ")"
                  | "(" "define" ("#:manual-proof")? ("#:return" ReturnId)? Quantifiers? ("#:row" RowExpr)? FnHeader BlockBody ")"

Expr            ::= Literal
                  | BindingId
                  | IfExpr
                  | WhenExpr
                  | UnlessExpr
                  | CondExpr
                  | LogicExpr
                  | LetExpr
                  | BeginExpr
                  | EndRegExpr
                  | ManualProofExpr
                  | SetExpr
                  | AbortExpr
                  | ElimExpr
                  | AnnExpr
                  | LambdaExpr
                  | AppExpr
                  | BorrowExpr
                  | DotExpr
                  | TransitExpr
                  | AlgExpr
                  | CallAlgExpr
                  | ContinueExpr
                  | WithAlgExpr
                  | PipelineExpr

IfExpr          ::= "(" "if" Expr Expr Expr ")"
WhenExpr        ::= "(" "when" Expr BlockBody ")"
UnlessExpr      ::= "(" "unless" Expr BlockBody ")"
CondExpr        ::= "(" "cond" CondClause+ ("(" "else" BlockBody ")")? ")"
CondClause      ::= "(" Expr BlockBody ")"
LogicExpr       ::= "(" ("and" | "or") Expr* ")"
LetExpr         ::= "(" "let" ("(" BindingDecl* ")" | LoopId "(" BindingDecl* ")") BlockBody ")"
                  | "(" "letrec" "(" LetRecDecl* ")" BlockBody ")"
LetRecDecl      ::= "(" Quantifiers? FnHeader BlockBody ")"
BeginExpr       ::= "(" "begin" ("#:return" ReturnId)? BlockBody ")"
EndRegExpr      ::= "(" "end-reg" RegionExpr BlockBody ")"
ManualProofExpr ::= "(" "manual-proof" StringLit? BlockBody ")"
SetExpr         ::= "(" "set!" Expr Expr ")"
AbortExpr       ::= "(" "abort-process" Expr ")"
BindingDecl     ::= "(" BindingPattern ("#:of" TypeExpr)? Expr ")"
                  | "(" "#:mod" ModalExpr BindingPattern ("#:of" TypeExpr)? Expr ")"
BindingPattern  ::= BindingId
                  | "(" "lease" RefId ")"
                  | "(" VariantName PatternArg* ")"
PatternArg      ::= BindingId
                  | "_"
                  | ScalarLit
                  | "(" VariantName PatternArg* ")"
                  | "[" FieldName PatternArg "]"
ScalarLit       ::= IntLit | BoolLit | CharLit | StringLit

ElimExpr        ::= "(" "elim" Expr ElimClause+ WildcardClause? ")"
ElimClause      ::= "(" (ScalarLit | "(" VariantName PatternArg* ")") BlockBody ")"
WildcardClause  ::= "(" "_" BlockBody ")"
AnnExpr         ::= "(" ":" Expr TypeExpr ")"

LambdaExpr      ::= "(" "lambda" ("#:escape")? Quantifiers? "(" FnParam* ")" ("#:mod" ModalExpr)? ("#:reg" RegionExpr)? ("#:row" RowExpr)? BlockBody ")"
AppExpr         ::= "(" Expr (Expr | KwTag Expr)* ")"
                  | "(" "#:id" AlgId MethodName (Expr | KwTag Expr)* ")"
                  | "(" "fn:ptr" Expr ")"
ContinueExpr    ::= "(" "continue" Expr ContSelector Expr* ")"
ContSelector    ::= "#:resume"
                  | "#:drop"
                  | ActionName
                  | ((ModulePath | ModuleAlias) ":")? SigName ":" (StateId ":")? ActionName

;; References & Optics
BorrowExpr      ::= "(" (".&" | "&") ("#:reg" RegionExpr)? Expr ")"
                  | "(" (".&!" | "&!") ("#:reg" RegionExpr)? Expr ")"
                  | "(" ".*" Expr ")"
                  | "(" "&*" Expr ")"
                  | "(" "ref:proj" Expr FieldName ")"
                  | "(" "ref:dyn" SigExpr? Expr ")"

DotExpr         ::= "(" "." Expr Accessor+ ")"
Accessor        ::= FieldName
                  | "*" | ".*"

TransitExpr     ::= "(" "transit!" RefId Expr? ")"

;; Protocol Automata & Scoped Handlers
AlgExpr         ::= "(" "alg" ("#:erasable")? Quantifiers? SigHead AlgExprOpt* (SamBody | AlgItem*) ")"
CallAlgExpr     ::= "(" "call/alg" ("#:id" AlgId)? "(" ActionName Expr* ")" CallAlgBranch+ ")"
                  | "(" "call/alg" ("#:id" AlgId)? SigHead? "#:start" "(" StateId Expr* ")" PrimalNode+ ")"
CallAlgBranch   ::= "(" "[" BranchTag FnParam* "]" BlockBody ")"
                  | "(" "(" BranchTag FnParam* ")" BlockBody ")"
PrimalNode      ::= "(" "node" "(" StateId FnParam* ")" BlockBody ")"

WithAlgExpr     ::= "(" ("with-alg" | "with-alg*") "(" AlgBinding+ ")" BlockBody ")"
AlgBinding      ::= Expr
                  | "(" Expr WithOpt+ ")"
                  | "(" Quantifiers? SigHead WithOpt* (SamBody | AlgItem*) ")"
WithOpt         ::= "#:mode" ModeTag
                  | "#:alloc" Expr
                  | "#:escape"
                  | "#:reg" RegionExpr
                  | "#:from" Expr
                  | "#:as" AlgName
                  | "#:ambient"
                  | "#:id" AlgId

;; Pipelines
PipelineExpr    ::= "(" "->" Expr ThreadStep+ ")"
                  | "(" "doto" Expr DotoStep+ ")"
ThreadStep      ::= FnPath | PipeBuiltin | "(" PipeOp PipeArg* ")"
DotoStep        ::= PipeBuiltin | "(" PipeOp PipeArg* ")"
PipeOp          ::= FnPath | PipeBuiltin | "#:id" AlgId MethodName
PipeBuiltin     ::= "." Accessor+ | ".&" | "&" | ".&!" | "&!" | ".*" | "&*"
PipeArg         ::= Expr | KwTag Expr
```

*(Lexical rule: atomic definition terminals `*Id` / `*Name` / `FieldName` / `VariantName` / `StateId` exclude `:` and leading ASCII digits `0`–`9`; expression/type/pattern references allow `:`-qualified paths via module prefix `alias:` or leaf-aligned suffix matching.)*
