# `irinquia` (`irinquia-boot`)

> **v0.1 Native Self-Hosted Preview** — A Scheme-syntax systems language with modality/region ownership, bipartite session/effect protocols, a Join-Point Nanopass self-hosted LLVM compiler, and a zero-axiom Lean 4 formalization of its Core calculus.

`irinquia` aims to combine low-level native control (zero-overhead protocols, explicit ownership, C-ABI interop) with an LLM-friendly, minimal S-expression syntax and minimal compiler magic: no ad-hoc polymorphism, no untyped macro phase, and no privileged stdlib containers.

---

## Highlights

- **Modality & Region Ownership**: Values carry a $2 \times 4$ modality contract `(lower, upper)` (`zero`, `bor`, `aff`, `any`, `dep`, `deg`, `lin`, `rel`) plus lexical regions (`(min-reg)`, `(global-reg)`, explicit `(end-reg r ...)`, and explicit `(&*)` reborrowing). Linear cleanup uses ordinary `(std:Drop T)` algebras.
- **Unified Signatures, Algebras & Bipartite Protocols**: Passive dictionaries, 1-shot algebraic effects, and multi-state `primal`/`dual` protocols share one `define-sig` / `define-alg` / `with-alg` / `call/alg` mechanism. Non-escaping `#:mode #:flat` protocols lower to zero-heap state machines.
- **`manual-proof` Audit Boundaries**: Unchecked low-level invariants separate external obligations (`#:manual-proof`, `extern #:abi C`) from explicit internal discharge (`(manual-proof ["reason"] body...)`) without disabling modality, region, borrow, or protocol checks.
- **Self-Hosted Join-Point Nanopass Compiler (`selfhost/`)**:
  - Join-Point Core IR → Pluggable **Nanopass Fuser** (**31 registered passes fused into 9 traversals**, `check-passes=13` in 3 traversals) → CFG Codegen IR → thin LLVM IR emitter.
  - Achieves a **3-stage byte-for-byte LLVM IR self-hosting fixed point** (`stage1 == stage2 == stage3`, 41,853 lines) and passes **58/58** native & self-hosted tests.
- **Zero-Axiom Lean 4 Formalization (`prf/`)**:
  - 28 `.lean` modules (18,050 lines), **804 audited theorems**, **0 `sorryAx`**, **0 `Classical.choice`**, 0 warnings.
  - Mechanizes the Core calculus: Layer-1 CEK machine with dynamic regions, linear resources, mutable references, fixpoints, and 1-shot delimited continuations (`¬ trapped` covering `.dangled`, `.leaked`, `.reentered`, `.stuck`), Layer-2 bipartite protocol metatheory, and a 24-rule Layer-2 → Layer-1 unified erasure bridge.

---

## Quick Example

Zero-heap `#:mode #:flat` protocol scanner and unprivileged `std:Drop` RAII heap box (from [`std/`](./std/) and [`examples/json_check.irq`](./examples/json_check.irq)):

```scheme
(define-type #:pub #:opaque #:mod lin (IntBox [ptr RawPtr]))

(define #:pub (intbox-new [v Int]) IntBox
  (let (([p RawPtr] (manual-proof "allocate 8 bytes for IntBox"
                      (raw-alloc 8))))
    (manual-proof "p is 8-byte aligned and freshly allocated"
      (ptr-write-i64 p v))
    (IntBox p)))

(define-alg #:pub (std:Drop IntBox)
  #:as intbox-drop
  (define #:effect (drop [b IntBox])
    (manual-proof "linear IntBox is dropped exactly once"
      (raw-dealloc (. b ptr)))))
```

---

## Reproducing Locally (Nix)

All builds, self-hosting fixed-point checks, and Lean 4 proofs are reproducible via the repository flake (`flake.nix`):

```bash
# 1. Verify the entire Lean 4 proof suite (0 warnings, 0 sorryAx, 0 Classical.choice)
nix build .#checks.x86_64-linux.lean
python3 prf/scripts/axiom_audit.py

# 2. Run the full Rust + Native + Self-Hosted test suite (58/58 tests)
nix develop -c cargo test --features native

# 3. Verify the 3-stage byte-for-byte self-hosting LLVM IR fixed point + 8/8 benchmarks
nix develop -c sh .pi/sh2b/fixpoint.sh
```

To inspect pass fusion statistics or run the standalone JSON validator example compiled by `stage2`:

```bash
# Inspect Nanopass Fuser pass groups & saved traversals
./.pi/sh2b/fp/stage2 --passes

# Compile and run the std/-backed JSON validator example
nix develop -c sh -c './.pi/sh2b/fp/stage2 examples/json_check.irq --build /tmp/json_check && /tmp/json_check'
```

---

## Repository Layout

| Directory | Contents |
| :--- | :--- |
| [`docs/`](./docs/) | Language overview ([`lang.md`](./docs/lang.md)), syntax specification ([`syntax.md`](./docs/syntax.md)), compiler architecture ([`compiler.md`](./docs/compiler.md)), and formal calculus ([`formal.typ`](./docs/formal.typ)) |
| [`prf/`](./prf/) | Lean 4 formalization (4-layer DAG: static core, dynamic CEK soundness + 1-shot continuations, unified erasure bridge, 4 canonical witnesses, [`Theorems.lean`](./prf/Theorems.lean) index) |
| [`selfhost/`](./selfhost/) | Self-hosted `irinquia` native compiler (Join-Point Core IR, Nanopass Fuser, CFG Codegen IR, thin LLVM emitter) |
| [`std/`](./std/) | v0.1 standard library modules (`raw`, `option`, `ord`, `box`, `list`, `stream`, `vec`) |
| [`examples/`](./examples/) | Standalone programs built on `std/` (`json_check.irq`, `std_selftest.irq`) |
| [`src/`](./src/) & [`runtime/`](./runtime/) | Temporary Rust `stage0` bootstrapper (`docs/boot.md`) and minimal C runtime |
| [`tests/`](./tests/) | Lowering, native e2e, and self-hosting integration test suites |

---

## Scope & Current Status (v0.1 Preview)

- **Formalization scope**: `prf/` verifies the Core calculus (Layer-1 runtime safety, Layer-2 bipartite protocol metatheory, and the 24-rule Layer-2 → Layer-1 erasure bridge). It is *not* a CompCert-style verified LLVM backend.
- **Compiler scope**: The native self-hosted pipeline (`selfhost/`) reaches a 3-stage LLVM IR fixed point and compiles `std/` v0.1 and `examples/json_check.irq`. The GC/image backend and broader standard library ecosystem remain under active development.
