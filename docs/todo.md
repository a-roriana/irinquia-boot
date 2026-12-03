# Design & Implementation Backlog (`TODO`)

Deferred design discussions and follow-up items that have **zero impact on current bootstrap or Core implementation**. Revisit when relevant.

---

## 1. Protocol Ergonomics & Symmetry (Surface Sugar)

### 1.1 Symmetric Flattening for Acyclic / Linear Protocol Subgraphs
- **Pain point**: In 4-state scoped transaction protocols (e.g., `std:ref:TransitPlace` `send -> operate -> write`, or `Parse` `trying -> in-try -> finishing`), local state created in an earlier Dual turn (such as `saved` cursor position or a staging buffer) cannot live as a plain `let` variable across separate top-level `(node ...)` clauses, forcing manual state stacks in the algebra closure or awkward header-passing.
- **Key observation**: In [`formal.typ`](./formal.typ) (Section 7), `resume(cont_D(k), beta, v)` already splices `Prompt(p, G, q_P', H) :: F_slice` onto Dual's **current stack `F`**. Thus Dual already has a stack frame across turns (`H` for the next state can capture `saved` as a downward `r = 0` closure).
- **Direction**: Support symmetric direct-style flattening on **both** Primal and Dual for acyclic/linear segments (while cyclic loops on either side continue to use tail-recursive `(node (q params...) ...)`), including how `#:drop` clauses attach in flattened form.

### 1.2 Symmetric Terminal Return-Bridge Sugar
- **Pain point**: Protocols like `std:ref:TransitPlace` (`write -> done -> #:fin`) and `Parse` (`finishing -> done -> #:fin`) repeatedly define a dummy terminal `dual` state whose sole purpose is returning a value (`Unit` / `Type`) back to the sender and ending the protocol.
- **Open questions**:
  - Must be **symmetric** on both `primal` and `dual` sides.
  - **Naming**: Needs a clear protocol/continuation-flavored syntax (avoiding ad-hoc `#:fin-ret` and avoiding ambiguity with one-way `#:fin`).
  - **Desugaring**: Edges with different return types must desugar to distinct anonymous states (cannot share one state); verify clean interaction with linear-subgraph flattening above.

---

## 2. Self-Hosted `Elab` Syntax-Parsing DSL
- Preliminary design recorded in [`docs/compiler.md`](./compiler.md) (Section 3: Head dispatch, 4-state LIFO `Parse` protocol, `(syntax-rules ...)` namespace isolation, `rule` as `(TypeDef, Parser)` product, `comb`, `,expr` host escape hatch).
- Deferred until self-hosted compiler implementation (Rust bootstrapper `irinquia-boot` hardcodes everything per [`docs/boot.md`](./boot.md)).

---

## 3. Documentation Sync (`docs/lang.md`)
- Remaining optional future additions in [`docs/lang.md`](./lang.md): erasable higher-rank `forall` and lowering-mode tags (`#:mode #:flat` / `#:hybrid` / `#:stacklet`).

---

## 4. Formalization (`prf/`)
- **In progress**: Closing the final 4 `sorry`s in [`prf/Theorems.lean`](../prf/Theorems.lean) (`typing_subst` and the `SupportedFrag` bridge `erase_preserves_typing` / `typing_implies_config_typing_lin_cov` / `typing_soundness_no_trap`).

---

## 5. Compiler Lowering: Replace `end-reg` with Innermost `pop`
`prf/` and [`docs/formal.typ`](./formal.typ) are already refactored to pure `popLocal` + `bot`-only `tAbsurd` exemption; remaining compiler/surface work (`src/`):

- **Innermost `pop` & slot hoisting**:
  - Replace surface `end-reg` with innermost scope `pop`, lowering values computed inside a borrow scope that must outlive it via outer uninitialized slot hoisting (`MaybeUninit` / definite-init + `set!`).
- **`Bot` branch loan exemption**:
  - Apply the same `bot`-only (`tAbsurd`) `loans` and `l1` exemption in the compiler's typechecker (and keep non-`bot` branches strictly aligned, with no special IIFE lowering privilege).
