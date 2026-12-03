# Bootstrap Compiler Guidelines (`irinquia-boot`, Rust)

> **READ THIS BEFORE WRITING ANY RUST COMPILER CODE.**
>
> `irinquia-boot` is a **temporary, disposable Rust bootstrap host**. Its sole purpose is to run and/or compile the **self-hosted `irinquia` compiler** until bootstrap succeeds, after which this Rust codebase will be retired.
>
> **[`compiler.md`](./compiler.md) specifies the self-hosted compiler (written in `irinquia`), NOT this Rust codebase.**

---

## 1. Core Principle: Hardcode Everything in Rust

Do **NOT** try to faithfully implement the advanced compiler architecture from [`compiler.md`](./compiler.md) or the full static type/substructural system from [`formal.typ`](./formal.typ) in Rust.

Instead, **hardcode** every surface feature directly in Rust in the simplest, most direct way that runs the self-hosted compiler:

| Area | Self-Hosted Compiler (`compiler.md`, in `irinquia`) | Rust Bootstrapper (`irinquia-boot`) |
| :--- | :--- | :--- |
| **Elaboration (`Elab`)** | Lean-4-style `TermElab` + `ElabSuspend` + `SyntheticMVar` worklist | **None.** Hardcode all surface forms (`->`, `doto`, `when`, `set!`, `lease`, `.`, `with-alg`, `algebra`, `continue`, `named let`, `letrec`, `#:from`, etc.) directly in Rust `match` arms. |
| **Pass Architecture** | Chez-style nanopasses + pass fusion | **None.** Direct AST evaluation (`src/image/`) or straightforward single/few-pass lowering. |
| **Type / Row / `forall` Checking** | Bidirectional + HM/Rémy row unification + Union-Find `#:with` | **Erase or minimal sanity checks.** Parse annotations cleanly, then ignore/erase `forall`, `Region`, `Modal`, `#:row`, and `#:with` unless needed for simple dispatch. |
| **Substructural / Borrow / Cut Checking** | Full `(U, K, B, C)`, `Loan`, `end-reg`, `StrengthenTy`, `CapturesWf` | **Do not implement in Rust.** Trust the bootstrap source; let the self-hosted compiler check itself once bootstrapped. |
| **Protocols & Effects (`with-alg`, `continue`, `#:drop`)** | Full bipartite `ProtoSchema` static verification + `#:flat`/`#:hybrid`/`#:stacklet` lowering | **Hardcoded runtime CEK stack slicing** in `src/image/effects.rs` (single-shot `consumed` flag + dynamic prompt lookup). |
| **Signatures & Algebras** | Static `RowResolve` + `RootTable` + SAM zero-coerce | **Simple flat lookup table / dynamic dispatch** in Rust. |
| **Modules / Visibility (`#:pub`, `#:as`, `#:ambient`)** | Strict default-private + non-transitive passive imports | **Simple flat module loader / env map** in Rust; don't waste time enforcing strict visibility/export diagnostics unless trivial. |
| **Codegen IR (`src/ir.rs`) & LLVM (`src/llvm.rs`)** | Full optimized lowering target | **Keep as-is / minimal.** Only touch `src/ir.rs` or `src/llvm.rs` when actually needed for native bootstrap codegen; do not chase every `formal.typ` nuance in `src/ir.rs`. |

---

## 1b. Intentional divergence: Stage 0 hardcodes, Stage 2 reads `std/elab`

**Stage 0 (`src/`) is unchanged by the stdlib-elaboration decoupling and stays
exactly as specified above.** The self-hosted side was split in two instead:

| | Bare `selfhost/main.irq` | Assembled `compiler.irq` |
| :-- | :-- | :-- |
| `Elab` algebra | `elab-none` (`selfhost/main.irq`) | `elab-entry` (`compiler.irq`) |
| stdlib sugars | **none** — `when`/`cond`/`and`/`or`/`->`/`doto`/`unless`/`lease`/`transit!`/`(project …)` are rejected as unknown heads | all of them, via the `std/elab/{sugar,ref,build}` rules installed with `with-alg` |
| build | `irq selfhost/main.irq -o bare` | `irq compiler.irq -o irq` (what `build.irq`, `flake.nix` and `tests/` build) |

Consequences for the bootstrap:

* **Stage 0 must keep desugaring every surface form itself.** `src/lower.rs`
  (`desugar`, `expand_projects`) is therefore *not* ported to `std/elab`; it is
  the only compiler that understands `->`, `doto`, `unless`, `(project …)` and
  friends natively, and it is what compiles `compiler.irq` into stage 1.
* Stage 1 (assembled) and stage 2 must agree with Stage 0 on every program,
  which is what `tests/selfhost_tests.rs` compares.
* The two entries differ only in which `Elab` algebra is installed with
  `with-alg`; `selfhost/` never imports `std/elab` (`selfhost/elab_hook.irq`
  owns the signature, `selfhost/main.irq` the no-op algebra).

---

## 2. What `irinquia-boot` Actually Needs to Do Well

1. **[`src/parse.rs`](../src/parse.rs)**: Accurately parse the surface syntax in [`syntax.md`](./syntax.md) (S-expressions, literals, `#:keywords`, comments, spans).
2. **Native Bootstrap Pipeline (`parse::Ast` $\to$ [`src/ir.rs`](../src/ir.rs) $\to$ [`src/llvm.rs`](../src/llvm.rs))**: Keep `src/llvm.rs` building and passing `cargo test --features native`, and provide a minimal hardcoded `Ast -> IrMod` lowerer covering only the subset needed to compile the self-hosted compiler to a native binary.
3. **Minimal Host Primitives**: Provide whatever hardcoded C-ABI/runtime hooks (file I/O, strings, vectors, maps, CLI args, process exit) the self-hosted compiler needs. (`src/image/` is optional/legacy and does not need further investment.)

---

## 3. Explicit "DO NOT" Checklist for Agents

- **DO NOT** build an extensible `TermElab` / macro / postponement / `MVar` framework in Rust.
- **DO NOT** build a full `(U, K, B, C)` substructural checker, borrow checker, or region solver in Rust.
- **DO NOT** build a Rémy row unifier or higher-rank `forall` typechecker in Rust.
- **DO NOT** refactor `src/ir.rs` to mirror every detail of `docs/formal.typ` or implement pass fusion in Rust.
- **DO NOT** over-engineer Rust abstractions, trait hierarchies, or diagnostics that will be thrown away once the self-hosted compiler bootstraps.

When in doubt: **write the dumbest, shortest hardcoded Rust `match` arm that passes `cargo test` and unblocks the self-hosted compiler.**
