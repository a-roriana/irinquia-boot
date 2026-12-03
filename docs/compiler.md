# `irinquia` Compiler Architecture & Elaborator Design

> **Note for Rust bootstrap work (`irinquia-boot`)**: This document describes the **self-hosted** `irinquia` compiler. For the temporary Rust bootstrapper (`src/`), read **[`boot.md`](./boot.md)** first — do **not** implement `Elab`, nanopass fusion, or full substructural checking in Rust.

This document specifies the frontend elaboration, typing, substructural checking, and nanopass lowering architecture bridging [syntax.md](./syntax.md) (`Syntax`), [formal.typ](./formal.typ) (`ANF Core Calculus`), and [src/ir.rs](../src/ir.rs) (`Codegen IR`).

---

## 1. Architectural Overview: Narrow-Waist `Elab` + Core Nanopasses

`irinquia` splits the compiler cleanly around the small Core calculus ([formal.typ](./formal.typ)) into two complementary halves:

```text
Surface AST (src/parse.rs)
   |
   v  [1] Lean-4-Style Type-Directed Elab (Signatures + Worklist, intuitionistic context)
Typed Core IR (formal.typ: ANF Core + with-alg/fix + CallSig + Resume + Absurd)
   |
   v  [2] Fine-Grained Chez-Style Core Nanopasses (fused via Pass Fusion)
Codegen IR (src/ir.rs)  -->  Native (src/llvm.rs) / GC Image (src/image/)
```

### Why This Split?

1. **No Untyped Macro Phase & No Pre-Typecheck Desugaring Soup**:
   - `irinquia` has no `define-macro` and no separate AST-shrinking passes *before* typing. Surface forms such as `->`, `doto`, `when`, `set!`, `lease`, `.` dot notation, `with-alg*`, `call/alg`, `(continue k ...)`, SAM single-method algebras, capability/default kwargs, and sugary `(method k args...)` continuation transfers are implemented as modular **`TermElab` rules** attached to the core elaborator, always carrying their exact original source `Span` and `DiagOrigin`.
2. **Core IR as a Narrow Waist for Pass Fusion**:
   - Once `Elab` emits `Core IR` (lowering `fn`/`lambda`, `let`, `named let`/`letrec` into `with-alg_0` + `fix`, and `std:Drop`/`#:drop` bridges), all surface sugars have disappeared. The entire substructural checker (usage tuples `(U, K, B, C)`, borrow deprivation $L$, `end-reg` cuts, modality intervals, `(min-reg)` regions, protocol checks), protocol lowering (`#:flat` / `#:hybrid` / `#:stacklet`), and modality/region erasure run as **dozens of tiny single-concern Nanopasses over `Core IR`**, fused together by **pass fusion**.

---

## 2. Replacing Lean's Monad Stack with `irinquia` Signatures

In Lean 4, term elaboration (`TermElabM`) is built over a deep monad transformer stack (`ReaderT` + `StateRefT` + `ExceptT` + `IO`) for lexical context, mutable metavariable state, and `postpone` control flow. `irinquia` eliminates monad transformers completely by expressing those exact capabilities via **Signatures, Capability Rows (`#:row`), nested `with-alg` scopes, and 1-shot delimited continuations (`Cont`)**:

| Lean 4 Mechanism | `irinquia` Equivalent | Key Advantage in `irinquia` |
| :--- | :--- | :--- |
| `ReaderT LocalContext` (scope, `expected?`, `Span`, `Row`) | **`ElabCtx`** signature installed via nested `with-alg` | Lexical scoping is enforced by the language; inner contexts deprive outer entries cleanly and restore automatically on block exit or `#:drop`. |
| `StateRefT MetaState` (`MVars`, Union-Find, worklist) | **`MetaStore`** passive signature (`aff` `Ref` cell) | Compiles directly to C-ABI / direct pointer mutations (`#:mode #:passive`) with zero heap closures per step. |
| `ExceptT` `throw postponement` + manual `SavedContext` | **`ElabSuspend`** (`[#:effect (wait-mvar [m MVarId]) Ty]`) | Captures the paused `TermElab` handler in a real 1-shot continuation `k : Cont` at the exact suspension point; `synthesizeMVars` resumes via `(continue k #:resume resolved-ty)` without re-running earlier sibling work, or discards cleanly via `(continue k #:drop)`. |
| `ExceptT` / error logging | **`Diag`** signature (structured log with `Span` + `DiagOrigin`) | Accumulates non-fatal errors across independent branches while using `Bot` only for genuinely unrecoverable aborts. |
| Opaque monad permissions | Explicit **open `#:row ((...))` capability annotations** | All `#:row` annotations remain open (`| rho`); helpers annotate required ambient capabilities (`#:row ((MetaStore))`, `#:row ((ElabCtx) (MetaStore) (ElabSuspend) (Diag))`), while `#:abi C` enforces the no-hidden-row-register ABI boundary and `spawn` enforces `(global-reg)` capture bounds (`std:Send`). |

- **Checkpoint Scope Discipline**: `with-alg` for `ElabSuspend` runs at block/definition checkpoints (and **inside** each user `with-alg` scope before its `RowScope` exits), ensuring suspended `RowResolve` tasks always execute with their exact enclosing user capability Row intact before the stacklet slice unwinds.

---

## 3. Core `Elab` Engine & `SyntheticMVar` Holes

### Head Dispatch, `Parse` Protocol & Typed Syntax Rules

When `elab-term` inspects a list `(head elems...)`, `head` determines dispatch purely lexically: if `head` resolves to a built-in `TermElab` entry in `ElabTable` (unshadowed by a local binding), `Elab` runs that form's parser and elaborator; otherwise it elaborates `(head elems...)` as an ordinary `AppExpr` (positional arguments plus unordered `#:kw val` pairs).

Because `irinquia` has no monad-transformer `Parser T` wrapper, `TermElab` form parsing runs directly in `#:row ((Parse))` over a single coarse-grained bipartite protocol signature whose LIFO backtracking transaction supports both in-memory `Slice<Syntax>` and streaming/buffered inputs without exposing a copyable `Mark`:

```scheme
(define-sig Parse
  #:cont ParseTag
  [(peek) (Option Syntax)]
  [(next) (Option Syntax)]
  [#:effect (fail [span Span] [msg String]) Bot]

  (primal ready
    [(begin-try) trying])
  (dual trying
    [(entered) in-try])
  (primal in-try
    [(commit)   finishing]
    [(rollback) finishing])
  (dual finishing #:no-drop
    [(done) #:fin]))
```

Inside a dedicated `(syntax-rules ...)` scope (keeping DSL combinators isolated from the host `irinquia` namespace, while exporting only the generated SOP ADTs `Foo` and `Foo:parse` functions):
- **`(rule Name (Ctor items...) ...)`** unifies the typed ADT definition and its direct-style `#:row ((Parse))` parser into a single product `(TypeDef, Parser)`. Single-variant rules generate a Product ADT; multi-variant rules generate a Coproduct ADT.
- **`(comb (name params...) body)`** defines reusable parameterized combinators (such as `(comb (kw-list tag elem) (kw tag (list (many elem))))`) without introducing extra ADTs.
- **Mechanical `#:row ((Parse))` type mapping (zero hidden unwrapping)**: unnamed items must have type `Unit` (matched literals `'sym` / `#:kw`, discarded); every named field `[f P]` has the exact type `T` of `P` under `#:row ((Parse))`:
  - `(flag tag)` $\to$ `Bool`
  - `(kw tag p)` / `(opt p)` $\to$ `(Option T)` (`kw` commits after `tag` so malformed arguments report exact diagnostics)
  - `(kw* tag p)` / `(many p)` / `(many1 p)` $\to$ `(List T)`
  - `(or p1 p2 ...)` $\to$ `T`
  - `(list items...)` consumes one `(...)`/`[...]` list to EOF under a child `Parse` cursor and lifts its named fields into the enclosing constructor
  - `(bag items...)` matches unordered options (`flag`/`kw`/`opt` at most once, `kw*` 0..N times preserving order, nested `bag` rules interleaved, other fields required once)
- **Host escape hatch (`,expr`)**: `,expr` switches back to the outer host `irinquia` namespace to invoke any ordinary `#:row ((Parse))` custom parser function directly inside `[field ,expr]`.

### Bidirectional `expected?` + Worklist Unification

`TermElab` functions share the uniform signature:

```scheme
(define #:row ((ElabCtx) (MetaStore) (ElabSuspend) (Diag))
    (elab-term [stx Syntax] [expected (Option Ty)]) CoreExpr
  ...)
```

This hybrid **Bidirectional + Constraint-Unification** design solves two tensions at once:
1. **Unification power for rank-1 & GC mode**: Fresh `MVar`s (`?α`), first-order Rémy `Row` unification, and $O(n\alpha(n))$ Union-Find congruence closure for `#:with` sharing equations give order-independent inference even when type annotations are omitted (GC image world).
2. **Bidirectional stability for higher-rank extensions**: Passing `expected : Option Ty` top-down guides predicative erasable higher-rank `forall` types and `SigBound`s (`Region`, `Modal`, and $u_0$ erased types—never instantiated into HM `?α` metavariables), `(dyn Sig)` existential packing, and `Bot` bridging cleanly without higher-order unification.

### The Three `SyntheticMVarKind` Holes

Whenever an elaborator lacks an input type, it does not guess or fail prematurely; it suspends on `wait-mvar` (or registers a lightweight hole `?h` in `CoreExpr`) across three minimal task kinds:

1. **`PostponedDot(recv_core, sym, expected?)`**  
   Waits until `recv_core`'s type resolves from `?α` to a concrete product or `Ref` type (`Point`, `(Ref r m Point)`, etc.), then lowers to static product projection (`Core::FieldProj` / `Core::ProjRef` + `!`).
2. **`RowResolve(sig_key, expected_ty, row_scope)`**  
   Waits until `(Sigma, tau_1, ..., tau_n)` resolves, then checks local lexical `row_scope` first and falls back in $O(1)$ to the module's flat `RootTable` hash index (without placing imported root algebras inside Rémy `Row` tails or backtracking), binding dictionary/continuation slots *before* exiting the checkpoint.
3. **`BotCoerce(expr_core, actual_ty, expected_ty)`**  
   Handles expression-level `Bot` coercion into `Core::Absurd` without contaminating type unification (detailed in Section 4).

Because `(continue k selector args...)` is syntactically distinct from `AppExpr`, ordinary applications never delay raw un-elaborated argument syntax (`PostponedApp` is unnecessary; callable-signature resolution reuses `RowResolve`). Each continuation `k : (Cont ... Sig q_D Ans)` uniquely determines `(Sig, q_D)`—which is always statically known inside `node` blocks and well-annotated native functions (`[k (Cont ...)]`)—while optional `Sig:(node:)method` qualification covers unannotated first-class continuations with zero type magic (and untyped GC-world code may adapt dynamically at runtime). In addition, named Dual edge paths `Sig:(node:)method` elaborate under standard path resolution as zero-capture sugar `(lambda (k args...) (continue k Sig:(node:)method args...))`, directly beta-reducing at `(method k args...)` call sites with zero closure allocation or overhead.

### Critical Invariant: Intuitionistic `Elab` vs. Substructural Nanopasses

Because `wait-mvar` suspends and wakes sub-tasks out of lexical source order:
- **`Elab` is strictly intuitionistic over `ValueType` and `Row` shapes.**
- `Elab` leaves region (`r`) and modality (`m`) slots on `Ref` / `fn` / `Cont` as constraint variables/annotations and does **not** run substructural usage or borrow checking during `Elab`.
- Only after `synthesizeMVars` empties all holes and produces a complete, resolved `Core IR` AST do the deterministic **Core Nanopasses** perform substructural usage/borrow checking, `end-reg` cuts, `with-alg_0`/`fix` join invariants, `(min-reg)` / `<=_F` solving, and explicit cleanup verification.

---

## 4. First-Class `Bot` Type Handling

Built on `c-absurd` (`v : Bot ==> absurd(v)`) and `tyMod(Bot) = Any` from [formal.typ](./formal.typ), `Elab` and Core passes enforce four compact rules:

1. **No Structural Subtyping**: Composite constructors (`Option Bot`, `fn () Bot`, `Ref ... Bot`) are invariant. Only value-flow positions (`if`/`elim`/`call/alg` branches, arguments, return positions) emit a `BotCoerce(expr, actual_ty, expected_ty)` hole.
2. **Never Unify Unsolved `?α` to `Bot`**:
   - If `actual_ty == Bot`, `BotCoerce` fills the hole with `Core::Absurd(expr, expected_ty)` **without constraining `expected_ty`**—even if `expected_ty` is an unsolved `?β` (so `(if cond (abort-process "err") 42)` yields `Int` regardless of branch order).
   - If `actual_ty` solves to any non-`Bot` type, `BotCoerce` reduces to standard `unify(actual_ty, expected_ty)`.
   - At generalization / top-level checkpoints, any `?β` that only received `Bot` flows and zero non-`Bot` constraints defaults cleanly to `Bot`.
3. **Branch `Row` Agreement Ignores `Bot` Branches**: In `(if c (rollback) (exec sql))`, the diverging `(rollback)` branch never falls through after `if`, so `join-branch-row` excludes `Bot` branches and propagates the outgoing `Row` state of the surviving branch(es).
4. **Sequential Tail Invariant & Two `Bot` Resource Regimes**:
   - In sequential `(begin e1 e2 ...)`, any non-tail expression evaluating to `Bot` triggers a static unreachable-code error, avoiding ambiguous linear usage in dead trailing statements.
   - Downstream `check-usage` distinguishes **control-transfer `Bot`** (`call/alg` advancing edges, forward `(continue k ...)` transfers, `define #:return` escapes — linear $l_1$ obligations in the active frame must still be consumed or discharged via `std:Drop`) from **immediate halt `abort-process`** (terminates without stack unwinding or `std:Drop`).

---

## 5. Post-`Elab` Core Nanopass Pipeline (`Core IR -> Codegen IR`)

Once `Elab` emits complete `Core IR`, the remaining frontend verification and lowering work decomposes into fine-grained single-concern Core nanopasses composed via **pass fusion**:

- **Control-Flow & Substructural Verification**: tail-position & post-`Bot` dead-code checks, linear/affine leftover-modality & borrow-tag verification (`end-reg` cuts, active loan freezing), and modality interval checks.
- **Regions, Cleanup & Coercions**: `(min-reg)` / $\rho_{\text{call}}$ / $\le_F$ verification (`StrengthenTy`, `CapturesWf`), `std:Drop` and `(&* ...)` insertion, and field copyability checks.
- **Lowering & Erasure**: downward `#:return` escape lowering, protocol automaton lowering (`#:flat` / `#:hybrid` / `#:stacklet`), modality/region erasure (`lowerTy`, `lowerCtx`), and translation to [src/ir.rs](../src/ir.rs).

---

## 9. Stdlib elaboration (`Elab` hook) — decoupled surface sugar

The self-hosted compiler owns **no stdlib syntax**.  Every stdlib surface form
is a source-to-source rule installed through the `Elab` signature:

```scheme
;; selfhost/elab_hook.irq  — the compiler's only extension point
(define-sig #:pub Elab
  [#:effect (elab-claim   [head String]) Bool]
  [#:effect (elab-rewrite [head String] [form String]) String])
```

* `selfhost/driver.irq`'s `load-file`/`file-arena` call `elab-source`, which
  tokenizes once, offers each `(`/`[`-headed form to `elab-claim` (memoised per
  distinct head), and splices `elab-rewrite`'s text back in **before** the
  final `tokenize`/`parse-all`.  Rewritten text therefore carries correct
  spans and needs no arena surgery in `std/`.
* `selfhost/main.irq` installs **`elab-none`** (claims nothing) → the bare
  compiler rejects every stdlib sugar as an unknown head.
* `compiler.irq` installs **`elab-entry`**, whose handlers delegate to the
  imported `std/elab` rule sets → the assembled compiler.

Rule sets (all pure S-expression text rewrites, written in core Irinquia only):

| module | heads | notes |
| :-- | :-- | :-- |
| `std/elab/sugar.irq` | `when`, `unless`, `cond`, `and`, `or`, `->`, `doto` | nested-`if` desugarings; `doto` binds `__doto` |
| `std/elab/ref.irq` | `let` (lease pattern), `transit!` | `(let (((lease r) e)) …)` → `(with-alg (e) (call/alg (mk-lease) ((send r) …)))` |
| `std/elab/build.irq` | `project` | the `(project …)` manifest → the two `define`s of `std/build.irq:6-7`; **~510 lines moved out of `selfhost/elab_unit.irq`** |
| `std/elab/base.irq` | — | shared S-expression text toolkit (`sx-parts`, `sx-args`, `sx-call`, …) |

`std/elab.irq` re-exports `elab-all-claim` / `elab-all-rewrite` (first rule
that actually changes the form wins; an unchanged result means "not mine").

Because the hook splices *text*, a rewritten form is re-tokenized and re-parsed
by `selfhost/sexp.irq`.  That parser stays total — a bad delimiter recovers into
an empty list node — but it records every problem in the arena's `errs` /
`err-ats` tables (`parse-error`), and `selfhost/driver.irq` reports them and
exits before elaborating (`strict-syntax`, called from `load-file`,
`file-arena` and `--roundtrip`).  A `(...)` closed by `]`, an unclosed list or a
stray closer is therefore a hard error in Stage 1/2 exactly as in Stage 0's
`src/parse.rs`, never a silently truncated program.

### `#:lang drop` — the destructor hook is data, not a name

`selfhost/` never spells `std:Drop`.  `std/raw.irq` declares

```scheme
(define-sig #:pub #:forall (T) #:lang drop std:Drop [(drop [val T]) Unit])
```

`register-sig` records the marker in `Globals.sg-lang`, and `drop-impl`
(`selfhost/elab_ref.irq`) looks up `sig-drop-find` instead of
`sig-find-flat p "std:Drop"`.  `drop/auto` stays a core, type-directed form.

### Removed from the core

`when`, `cond`, `and`, `or` (and the `PRIM-AND`/`PRIM-OR` primitive names),
`lease`/`transit!` plus their `syn-*` builders, and the whole `proj-*`
`(project …)` desugarer no longer exist in `selfhost/`.
