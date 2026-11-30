# `irinquia`

> Native systems Lisp with $2 \times 4$ modality/region ownership, unified `define-sig` / `with-alg` effects and bipartite protocols, a self-hosted LLVM compiler (`selfhost/`), and a zero-axiom Lean 4 formalization of its Core calculus (`prf/`).

See [`docs/lang.md`](./docs/lang.md) for the language overview, [`docs/syntax.md`](./docs/syntax.md) for the syntax specification, [`docs/compiler.md`](./docs/compiler.md) for compiler architecture, and [`docs/formal.typ`](./docs/formal.typ) for the formal Core calculus.

---

## Example

A 1-shot algebraic effect (`define-sig` / `with-alg` / `call/alg` / `continue`) paired with explicit linear cleanup (`std:Drop`) and `manual-proof` boundary discharge (see [`std/box.irq`](./std/box.irq) and [`examples/json_check.irq`](./examples/json_check.irq)):

```scheme
(define-sig Counter
  [#:effect (next-step [step Int]) Int])

(define [(run-twice [step Int]) Int]
  (+ (call/alg (next-step step) ((k v) v))
     (call/alg (next-step step) ((k v) v))))

(define [(main) Int]
  (begin
    (println (int->str
      (with-alg ((algebra (Counter)
                   (define #:effect (next-step [step Int] #:cont k)
                     (continue k (* step 10)))))
        (run-twice 3))))
    (exit 0)))
```

Opaque RAII types such as `IntBox` in [`std/box.irq`](./std/box.irq) isolate raw memory access inside `(manual-proof ...)` and automatically invoke their `(std:Drop IntBox)` algebra when a `#:mod rel` binding exits scope.

---

## Bootstrapping from Source (Nix)

1. Enter the development shell (provides Rust/Cargo, LLVM 21, and Lean 4):

```bash
nix develop
```

2. Build Stage 0 (`irq`) and the C runtime / LLVM-C shim objects:

```bash
cargo build --features native
mkdir -p /tmp/irq-boot
cc -c -O2 -fno-strict-aliasing runtime/irq_runtime.c -o /tmp/irq-boot/irq_runtime.o
cc -c -O2 -fno-strict-aliasing -I"$(llvm-config --includedir)" runtime/irq_llvm.c -o /tmp/irq-boot/irq_llvm.o
export IRQ_RUNTIME_O=/tmp/irq-boot/irq_runtime.o
export IRQ_LD_EXTRA="/tmp/irq-boot/irq_llvm.o $(echo $(llvm-config --ldflags --libs)) -Wl,-rpath,$(llvm-config --libdir)"
```

3. Bootstrap Stage 1 → Stage 2 → Stage 3:

```bash
./target/debug/irq selfhost/main.irq -o /tmp/irq-boot/stage1
/tmp/irq-boot/stage1 selfhost/main.irq --build -o /tmp/irq-boot/stage2
/tmp/irq-boot/stage2 selfhost/main.irq --build -o /tmp/irq-boot/stage3
```

4. Compile and run an example with `stage2`:

```bash
/tmp/irq-boot/stage2 examples/json_check.irq --build -o /tmp/irq-boot/json_check
printf '{"ok": [1, true, null]}' > /tmp/irq-boot/sample.json
/tmp/irq-boot/json_check /tmp/irq-boot/sample.json
```

---

## Running Tests & Proofs

```bash
# Rust + native + self-hosting test suite
nix develop -c cargo test --features native -- --test-threads=1

# Lean 4 formalization + axiom audit (0 sorryAx, 0 Classical.choice)
nix develop -c bash -c 'cd prf && LAKE_NO_CACHE=1 lake build --no-ansi && cd .. && python3 prf/scripts/axiom_audit.py'
```

---

## Repository Layout

| Path | Contents |
| :--- | :--- |
| [`docs/`](./docs/) | Language overview ([`lang.md`](./docs/lang.md)), syntax spec ([`syntax.md`](./docs/syntax.md)), compiler design ([`compiler.md`](./docs/compiler.md)), Core calculus ([`formal.typ`](./docs/formal.typ)) |
| [`selfhost/`](./selfhost/) | Self-hosted compiler (`lex` → `sexp` → `elab` → `nanopass`/`passes` → `lower_cg` → `emit_llvm`) |
| [`std/`](./std/) | Standard library modules (`raw`, `option`, `ord`, `box`, `list`, `stream`, `vec`) |
| [`examples/`](./examples/) | Standalone examples (`json_check.irq`, `std_selftest.irq`) |
| [`prf/`](./prf/) | Lean 4 formalization and theorem index ([`Theorems.lean`](./prf/Theorems.lean)) |
| [`src/`](./src/) & [`runtime/`](./runtime/) | Temporary Rust Stage-0 bootstrapper ([`boot.md`](./docs/boot.md)) and C runtime |
| [`tests/`](./tests/) | Lowering, native e2e, and self-hosting test suites |
