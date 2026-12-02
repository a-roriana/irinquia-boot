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
- **Cleanup**: Unused legacy `Cut` (`may`/`must` flow sets) in [`prf/Region.lean`](../prf/Region.lean) can be removed once convenient.

---

## 5. Replace `end-reg_k` (`Ctx.cut`) with Pure Innermost `pop`
Planned Core simplification—replace arbitrary `end-reg_k` / `Ctx.cut` directly with lexical innermost `pop`:

- **Pure innermost `pop` (`pop-reg`)**:
  - Instead of killing arbitrary depth `k` via `Ctx.cut` (`survivesCut` / `u0` / `kill` morphisms), region exit only pops the innermost scope frame completely (exiting `k` frames = consecutive `pop`s).
  - Unrelated values computed inside a borrow scope that must survive past `pop` are handled by hoisting uninitialized slot declarations outside the borrow frame with definite-initialization / `MaybeUninit` + in-place `set!` (preserving evaluation order without selective partial killing).
  - This eliminates non-innermost cutting fragility, `u0` zombies, `kill` morphisms, and the unrelated-inner-handler `with-alg-act` cut issue in one stroke.
- **`Bot` branch loan exemption**:
  - Exempt diverging `Bot` branches (`tAbsurd`, non-resuming aborts / `Q_{D,fin}` escapes) from `loans` alignment with the surviving branch (only enforce `l1` obligation discharge on non-halt control transfers), so one-branch `pop` does not coerce sibling branches (matching explicit lexical scoping).
