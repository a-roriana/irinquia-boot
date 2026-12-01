# `irinquia-boot` Session Handoff & Multi-Repo Workspace Migration Guide

> Snapshot baseline: commit `8daad50` on `main` (`sync/main`).

## 1. Verified Baseline (`HEAD = 8daad50`)

- **Native / Selfhost / TCO (`ulimit -s 8192` default 8 MB stack)** — **65/65 passed, 0 failed, 0 warnings**:
  - `nix develop --command cargo test --features native -- --test-threads=1`
  - Unit tests (`src/lib.rs`): `17 passed`
  - `tests/lower_tests.rs`: `19 passed` (includes `lowers_sequential_let_bindings` and `rejects_bare_unit_literals_and_accepts_the_unit_constructor`)
  - `tests/native_e2e_tests.rs`: `11 passed`
  - `tests/selfhost_tests.rs`: `15 passed` (includes 5+1 `selfhost/elab.irq` split, `selfhost_letrec_mutual_recursion`, `selfhost_define_sig_alg_example_and_bare_unit_rejection`, Stage 2 self-compile, `json_check`, `registered=31 / traversals=9`)
  - `tests/tco_tests.rs`: `3 passed` (Stage 0 + Stage 1 `(countdown 1000000)` + mutual `even?`/`odd?` + no `tail call` inside `_setjmp` frames)
- **Lean 4.35 Formalization (`prf/`)**:
  - `nix develop --command bash -c 'cd prf && lake build --no-ansi'` → **38/38 jobs built (0 errors)**
  - `python3 prf/scripts/axiom_audit.py` → **`TCB isolation: 0 problem(s)`**, `1,017` declarations audited, `0` custom axioms, `0 Classical.choice`, strict allowlist `{"propext", "Quot.sound"}`.
  - **Exactly 7 `sorry` remaining** in `prf/Theorems.lean` (all other 74+ theorems, including `step_deterministic`, `step_simulates_proto`, `stepStar_simulates_proto`, `typing_shiftReg`, `usage_preserves_coverAll`, `usage_preserves_lin_cov`, `usage_preserves_cont_1shot`, `unified_program_typable`, and all Layer 1 `MainSoundness` theorems are proved with zero `sorryAx`).
- **Docs**:
  - `docs/syntax.md`, `docs/compiler.md`, `docs/formal.typ`, `docs/formal.pdf`, and `README.md` are synced to the redesigned specs & surface syntax.
  - `docs/lang.md` is user-owned; **do not edit `docs/lang.md` unless explicitly requested**.
  - Standalone Chinese translations written outside the repo: `/home/legilla/dev/lang.md`, `/home/legilla/dev/desc.org`.

---

## 2. Locked Design Decisions

### Surface Language (`docs/syntax.md`, Stage 0 `src/`, Stage 1/2 `selfhost/`)
1. **Unified function headers**: `(define [(f [x T] ...) Ret] body...)` and `[(f [x T] ...) Ret]` in `letrec` (matching `(define [x T] expr)`).
2. **Sequential monomorphic `let`**: `(let ((a e1) (b e2)) body...)` has `let*` semantics (strictly left-to-right, right-folded nested IIFEs, body mandatory, never implicitly generalized). `letrec` generalizes only when explicitly annotated with `#:forall`.
3. **No bare `()` expression literal**: bare `()` is rejected; use `(Unit)` from the standard library.
4. **Fixed evaluation order**: function arguments, fields, and `let` initializers always evaluate strictly left-to-right, independent of calling convention (`#:abi C`).
5. **Local mutability**: lexical-region-confined local mutation (`(.&! x)`, `replace`, `set!`) does not pollute `#:row` purity.
6. **Self-hosted compiler structure**:
   - `selfhost/elab.irq` is a thin 5+1 hub importing `elab_base.irq`, `elab_expr.irq`, `elab_unit.irq`, `elab_algebra.irq`, `elab_ref.irq` in original line order.
   - `selfhost/passes.irq` fuses all passes into `registered=31, traversals=9` (`check-passes=13, check-traversals=3`).
   - `src/llvm.rs` runs `default<O1>` + `OptimizationLevel::Less`, keeping Stage 1/2/3 bootstrap well within default 8 MB stack (`ulimit -s 8192`).
   - `selfhost/emit_llvm.irq` + `runtime/irq_llvm.c` (`irq_llvm_tail`) mark tail calls only in functions with no `_setjmp` and no continuation-context `alloca`.

### Lean Formalization (`prf/`)
1. **2×3 `Modality` product** (`prf/Modality.lean`): `Lower = l0 | l1` × `Upper = u0 | u1 | uomega` (pure QTT `{0, 1, ω}`, `ueps`/`bor`/`deg` removed), with `Modality.use`, `Modality.discharged`, `Modality.isErased`, `Modality.le`.
2. **Input-output leftover context** (`prf/Usage.lean`, `prf/Typing.lean`): `Typing Δ Γ_in t a Γ_out` with orthogonal `loans : List (Loan d)` borrow tags (replaces the old 4-field `Usage (U, K, B, C)`).
3. **Strict TCB isolation** (enforced mechanically by `prf/scripts/axiom_audit.py`):
   - Root `prf/*.lean` spec modules (all 13 files besides `Theorems.lean` & `Irinquia.lean`) have **0 `Proofs.*` imports, 0 `sorry`, 0 `theorem`/`lemma`/`axiom`**.
   - Every identifier in every theorem signature (before `:=`) in `prf/Theorems.lean` resolves purely into root `prf/*.lean`.
   - `prf/Proofs/*.lean` strictly uses `namespace Irinquia.Proofs`, with **0 `instance`/`Coe`/`notation`/`infix`/`macro`/`syntax`/`opaque`/`axiom`**.
   - Pure Lean 4.35, no Mathlib, `theorem` (not `lemma`), strict `#print axioms` allowlist `{"propext", "Quot.sound"}`.

---

## 3. Immediate Next Steps

### A. Finish the Last 7 Lean Proofs (`prf/Theorems.lean`)
Do **not** alter or weaken any root `prf/*.lean` definition or `Theorems.lean` signature. Implement the remaining 7 proofs in `prf/Proofs/TypingMeta.lean` and `prf/Proofs/FaithfulBridge.lean`:
1. `typing_weakening` (`prf/Theorems.lean:157`)
2. `typing_subst` (`prf/Theorems.lean:178`)
3. `erase_preserves_typing` (`prf/Theorems.lean:374`)
4. `usage_preserves_linearity` (`prf/Theorems.lean:390`)
5. `usage_preserves_binderOK` (`prf/Theorems.lean:399`)
6. `typing_implies_config_typing_lin_cov` (`prf/Theorems.lean:426`)
7. `typing_soundness_no_trap` (`prf/Theorems.lean:433`)

Done criteria:
```bash
nix develop --command bash -c 'cd prf && LAKE_NO_CACHE=1 lake build --no-ansi && python3 scripts/axiom_audit.py'
```
exits 0 with 0 warnings, `AXIOM AUDIT CLEAN`, and `TCB ISOLATION CLEAN`.

### B. Multi-Repo Workspace Migration Checklist (Making `irinquia-boot` a Clean Subrepo)
When moving `irinquia-boot` under a multi-repo workspace (e.g., `workspace/irinquia-boot` alongside `workspace/blog` or other Irinquia projects):
1. **Standard library & module search paths**:
   - Add `IRQ_STD_DIR` / `-I <dir>` support to `src/driver.rs` (Stage 0) and `selfhost/main.irq` (Stage 1/2) so external repos can write `(import std/box)` instead of fragile relative paths like `(import ../irinquia-boot/std/box)`.
2. **Runtime & LLVM shim lookup**:
   - Ensure `src/runtime.rs` and `selfhost/main.irq` resolve `runtime/irq_runtime.c` / `irq_runtime.o` / `irq_llvm.o` via an env var (`IRQ_RUNTIME_DIR` / `IRQ_RUNTIME_O`) or installed share dir rather than assuming `cwd` is the `irinquia-boot` repo root.
3. **Flake packaging (`flake.nix`)**:
   - Export `packages.irq` (Stage 0 binary), `packages.stage2` (self-hosted compiler binary + bundled `std/` and prebuilt `irq_runtime.o`), and `lib.mkIrqApp` / `devShells.default` so sibling repos in the workspace can consume `irinquia-boot` cleanly as a path flake input (`inputs.irinquia.url = "path:../irinquia-boot"`).
   - Wire `checks.lean` to also run `python3 prf/scripts/axiom_audit.py` once the 7 remaining `sorry`s are cleared.
4. **Workspace isolation**:
   - Keep `Cargo.toml` standalone (or opt-in member if the parent workspace has a Cargo workspace), and keep `target/` and `prf/.lake/` gitignored inside `irinquia-boot`.
