// irinquia, formal language (ANF Core with Lexical Let-Regions & Bipartite Protocols).
//
// Build: typst compile --font-path <fonts> docs/formal.typ formal.pdf

#set document(title: "irinquia, formal language")

#let sqsubseteq = math.subset.eq.sq
#let bot = math.bot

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

`irinquia` is grounded in a lean call-by-value *ANF Core Calculus* (`Val` + `Expr`) combining substructural resource contracts, `let`-bound lexical lifetimes, unified recursive closures, and bipartite delimited control:

1. *Substructural Modality Contract Lattice*: Variable obligations, permissions, and reference aliasing/mutability are governed by a $2 times 3 = 6$-element product lattice $m = (l, u) in "Lower" times "Upper"$ over lower obligation $\{l_0 < l_1\}$ and pure QTT upper permission semiring $\{u_0 < u_1 < u_omega\}$.
2. *ANF Core & `let`-Bound Lexical Regions*: Every sequential binding `let x = e_1 in e_2` pushes lexical region `0` for `e_2` (`shift_R`) and pops it on exit via inductive type strengthening (`StrengthenTy`), preventing local references, downward/upward protocol continuations, and $r = 0$ closures from escaping without needing a separate `region` primitive.
3. *Input-Output Leftover-Context Subtraction & Orthogonal Borrow Tags*: Judgments thread a length-indexed context $Delta; Gamma_"in" tack.r_s t : A tack.l Gamma_"out"$ whose entries $x : (A, m, L)$ track each binding's remaining modality $m$ alongside orthogonal active borrow provenance tags $L$ (lists of `(reg, kind)` loans with `kind` $in \{"shared", "excl"\}$). Variable consumption subtracts permissions directly via `"use"`, scope exits enforce `"discharged"(m)` ($m."lower" = l_0$), branch convergence uses explicit leftover subsumption ($Gamma_1 <=_"ctx" Gamma_2$, with `"t-absurd"` exempting `loans` and $l_1$ obligations iff returning `bot`), closures seal captures via `"ClosureCtx"`, and pure lexical innermost exit (`"popLocal"` on `let`, `borrow_0`, and `with-alg-act`) releases depth-0 loans uniformly without non-lexical region cuts, fractional upper permissions, or per-variable `Lock` heuristics (outer-surviving values lower via slot hoisting / `MaybeUninit` + `set!`).
4. *Join-Point Recursion (`named let` & `letrec` Encoding)*: Surface `named let` and `letrec` bindings are non-first-class and tail-call only: they lower cleanly without privileged Core loop constructs via an enclosing downward `with-alg_0` (`exit_k` handlers to $Q_(D,"fin")$) around a `bot`-returning `fix` (whose `"Any"` closure capture blocks escaping linear/exclusive handles while permitting unrestricted/shared ones), compiling directly to pure CFG basic-block jumps with Rank-1 `let`-generalization into the body.
5. *Bipartite Protocols (`with-alg` / `call/sig` / `resume`) & Algebras-as-Objects*: Active protocols alternate between Primal ($Q_P$) and Dual ($Q_D$) turns over $G = (Q_P, Q_D, q_0, Q_(P,"fin"), Q_(D,"fin"), Sigma_"act", delta, Omega, "Payload")$. Dual terminal exits ($Q_(D,"fin")$) unify at a single handler return type $B_"ret"$, whereas Primal terminal exits ($Q_(P,"fin")$) partition by call transition $(q_P, alpha)$, letting distinct `[#:effect (op_i A_i) R_i]` cut-edge bridges carry distinct return types. Symmetric `#:drop` bridges unwind cleanly as unprivileged effectful transitions on both sides. First-class algebras (`algPass`, `algAct`) act as closure-like object values (`with-alg(v_alg)`); surface `opaque` return types desugar as compile-time module/function abstraction (RPIT, zero runtime packing), while `"dyn" Sigma` inhabits kind `Unsized` and is accessed strictly behind pointers (`ref_r^m ("dyn" Sigma)` via `to-dyn`).

#block(inset: 6pt, stroke: (left: 1.5pt + luma(140)), fill: luma(248))[
  *Calculus vs. Implementation Separation*: This ANF Core calculus, protocol lowering, and abstract machine provide a minimal foundation for proving type safety, region/borrow soundness, and linearity preservation. Backends may optimize freely via flat state machines (`#:mode #:flat`), loop CFG lowering, stacklet `sliceRegions`, or monomorphization provided observable behavior refines the calculus.
]

= Modality Contract Lattice

A modality $m = (l, u)$ pairs a lower consumption obligation $l$ with an upper permission bound $u$:

$
l in "Lower" &::= l_0 quad "(may be dropped, obligation 0)" \
             &| thick l_1 quad "(must be consumed, obligation 1)" \
u in "Upper" &::= u_0 quad "(erased / cannot be used, permission 0)" \
             &| thick u_1 quad "(exclusive / single use, permission 1)" \
             &| thick u_omega quad "(unrestricted / aliased use, permission" thin omega")"
$

The contract space forms a complete $2 times 3 = 6$ product lattice over $"Lower" times "Upper"$:

$
"Zero" &:= (l_0, u_0)     quad "(erased / consumed / disabled: no obligation, no permission)" \
"Aff"  &:= (l_0, u_1)     quad "(affine / exclusive: at most once, can be dropped)" \
"Any"  &:= (l_0, u_omega) quad "(unrestricted / shared: copyable, arbitrary use)" \
"Dep"  &:= (l_1, u_0)     quad "(deprived-linear: unsatisfied linear obligation with zero permission)" \
"Lin"  &:= (l_1, u_1)     quad "(linear: must be consumed exactly once)" \
"Rel"  &:= (l_1, u_omega) quad "(relevant: at least once, can be duplicated)"
$

== Complete Semiring, Lattice, and Leftover Operations

1. *Sequential Accumulation* ($m_1 + m_2$):
   $ (l_1, u_1) + (l_2, u_2) := (l_1 +_L l_2, u_1 +_U u_2) $
   where $l_0 +_L l_0 = l_0$, otherwise $l_1$; and for all $u, u' in "Upper"$:
   $ u_0 +_U u = u +_U u_0 = u, quad u +_U u' = u_omega "otherwise" $

2. *Multiplicative Action / Scaling* ($m_1 dot m_2$ and $u dot_U u'$):
   $ (l_1, u_1) dot (l_2, u_2) := (l_1 dot_L l_2, u_1 dot_U u_2) $
   where $l dot_L l' = l_1$ iff $l = l_1$ and $l' = l_1$, otherwise $l_0$; and $dot_U$ forms an associative, $+_U$-distributive semiring multiplication with identity $u_1$ and annihilator $u_0$:
   $
   u_0 dot_U u' = u' dot_U u_0 = u_0, quad u_1 dot_U u' = u' dot_U u_1 = u', quad u_omega dot_U u_omega = u_omega
   $

3. *Branching Join* ($m_1 union.sq m_2$):
   $ (l_1, u_1) union.sq (l_2, u_2) := (l_1 inter.sq_L l_2, u_1 union.sq_U u_2) $
   where $l_1 inter.sq_L l_1 = l_1$, otherwise $l_0$, and $u_1 union.sq_U u_2$ takes the least upper bound in $u_0 < u_1 < u_omega$.

4. *Contract Meet* ($m_1 inter.sq m_2$):
   $ (l_1, u_1) inter.sq (l_2, u_2) := (l_1 +_L l_2, u_1 inter.sq_U u_2) $
   where $u_1 inter.sq_U u_2$ takes the greatest lower bound in $u_0 < u_1 < u_omega$.

5. *Satisfaction Preorder* ($m_1 sqsubseteq m_2$):
   $ (l_1, u_1) sqsubseteq (l_2, u_2) <==> (l_2 <=_L l_1) and (u_1 <=_U u_2) $

6. *Leftover-Modality Subsumption* ($m_1 <=_"ctx" m_2$):
   $ m_1 <=_"ctx" m_2 <==> (m_1."lower" = m_2."lower" or (m_1."lower" <=_L m_2."lower" and m_1."upper" = u_omega)) and (m_2."upper" <=_U m_1."upper") $
   $m_1$ retains at least the remaining permissions of $m_2$ and preserves $l_1$ obligations (never dropping $l_1$, and permitting $l_0 arrow.squiggly l_1$ only when $m_1."upper" = u_omega$).

7. *Single-Use Subtraction (`use`), Discharge (`discharged`), Erasure (`isErased`), and Vacuous Divergence (`vac`)*:
   $
   "use"((l, u_0)) = "none", quad "use"((l, u_1)) = "some"((l_0, u_0)), quad "use"((l, u_omega)) = "some"((l_0, u_omega)) \
   "discharged"(m) <==> m."lower" = l_0, quad "isErased"(m) <==> m."upper" = u_0, quad "vac"(m) = (l_1, m."upper")
   $

== References: Deref vs. Replace, Alloc vs. Borrow

- On values/closures ($A ->_r^m B$, $forall_r^m$), $m = (l, u)$ specifies a consumption contract. On references ($"ref"_r^m thin A$), the handle is droppable ($l_0$) and $m$ governs aliasing via `"BorrowKind" ::= "shared" mid "excl"` with $"toRefMod"("shared") = "Any" = (l_0, u_omega)$ (shared read-only) and $"toRefMod"("excl") = "Aff" = (l_0, u_1)$ (exclusive mutable).
- *Privileged Dereference* (`!v`): Duplicates referent values ($S -> S times A$), requiring $u_1 <=_U "upper"(m_"ref")$ and $u_omega <=_U "upper"("tyMod"(A))$.
- *Universal Exchange* (`replace(v_1, v_2)`): Unitary tensor exchange ($S times A -> S times A$) requiring *no* droppability or copyability constraints on $A$. Destructive assignment $v_1 := v_2$ derives via discarding the old value (`"lower"("tyMod"(A)) = l_0`).
- *Standalone Allocation (`ref_r v`) vs. Borrowing (`borrow`)*: `ref_r v` returns a droppable handle (`"lower"("tyMod"(A)) = l_0` required), whereas `borrow` forms a lens to a stack binding whose linear cleanup remains hosted in the binding (`no` droppability restriction on $A$).

= Bipartite Protocol Graphs and Lowering

A session/effect protocol is a finite bipartite transition system:
$ G = (Q_P, Q_D, q_0, Q_(P,"fin"), Q_(D,"fin"), Sigma_"act", delta, Omega, "Payload") $
where:
- $Q_P$ and $Q_D$ are disjoint sets of active *Primal* (caller) and *Dual* (handler) states, with initial Primal state $q_0 in Q_P$.
- $Q_(D,"fin")$ are *Dual terminal exits* returning uniformly to the enclosing `with-alg` caller at *one shared answer type $B_"ret"$* (because `with-alg` does not statically know which starting edge $alpha_0 in Sigma_"act"(q_0)$ Primal takes).
- $Q_(P,"fin")$ are *Primal terminal exits* returned by `resume` back to a `call/sig` site. Because every `call/sig` statically specifies $(q_P, alpha)$, *Primal terminal types partition per call transition $(q_P, alpha)$* rather than unifying globally across $G$.
- Active states carry local alphabets $Sigma_"act"(q)$ and payload types $"Payload"(q, alpha)$ with transitions:
  $ delta : sum_(q_P in Q_P) Sigma_"act"(q_P) -> Q_D union Q_(D,"fin"), quad delta : sum_(q_D in Q_D) Sigma_"act"(q_D) -> Q_P union Q_(P,"fin") $
- Obligation map $Omega : Q_P union Q_D -> \{"MustCleanup", "Droppable"\}$ marks surface auto-drop availability on both sides.

*Entry Interfaces and No-Optic Session Boundary*: A signature defines a pointed polynomial/dialogue schema $(G, q_0)$ rather than a spatial data struct. At module and `Row` boundaries (including dynamic existential packages `(dyn Sigma)`), an algebra exposes only the basepoint entry interface $Sigma_"pass" union.sq Sigma_"act"(q_0)$ (interpreted as a CPS effect algebra $F(X) -> X$, coinciding via linear Yoneda with coalgebraic step interfaces when Dual resumes linearly without jumping to $Q_(D,"fin")$). Once entered, a running protocol admits *no runtime optic* (`"ref"`, `"borrow"`, `"proj-ref"`): intermediate Primal and Dual turns live strictly as linear bipartite continuations (`"cont"_r^m(G, q)`) confined to their delimited scope until reaching termination ($Q_(P,"fin") union Q_(D,"fin")$) or returning to $q_0$.

== Bridges, Symmetric Unprivileged `#:drop`, and `named let` Encoding

1. *Effects as Cut-Edge Bridges*:
   Each `[#:effect (op_i A_i) R_i]` on $q_0$ lowers to a cut-edge detour pair $q_0 arrow.r^(op_i : A_i) q_(D, op_i) arrow.r^(op_i"-ret" : R_i) q_0$. Removing the bridge disconnects $q_(D, op_i)$ from the rest of $G$; distinct starting edges may return distinct types $R_i != R_j$ while keeping Primal's `cont` intact at $q_0$. Cut-vertices hold no state (cross-call state resides in outer `let` bindings or store cells).
2. *Symmetric Unprivileged `#:drop` Bridges*:
   Teardown carries *zero special privilege* and is symmetric on both sides ($s in \{P, D\}$, peer $macron(s)$):
   $ q_s arrow.r^("drop" : 1) q_(macron(s),"drop") arrow.r^("drop-ret" : 1) q_(s,"drop-ret") in Q_s union Q_(s,"fin") $
   - On *Dual* dropping `k`: `"resume"(k, "drop", ())` transfers along `(q_D, "drop")` into Primal's machine-constructed cleanup closure `"dropCln"` over ordinary stack frames, returning `()` along `"drop-ret"` to $q_(D,"drop-ret")$ (`with-alg` exits at $B_"ret"$).
   - On *Primal* dropping an active `k_P`: `"call/sig"(k_P, "drop", ())` transfers along `(q_P, "drop")` into Dual's unprivileged `on q_(D,"drop")` cleanup handler, returning `()` along `"drop-ret"` to $q_(P,"drop-ret")$.
   In Core, continuations on both sides are strictly linear when cleanup is required; surface `"Droppable"` scopes desugar by inserting explicit `"drop"` transfers at scope exit.
3. *Symmetric `#:ret` Self-Loops & Passive `with-alg`*:
   `#:ret` compiles as synchronous same-node methods (`D_self(q_P)`, `D_dual(q_D)`). Passive algebras inject dictionaries directly into the ambient Row without prompt delimiters.
4. *`named let` & `letrec` Join-Point Encoding Without Core Loop Primitives*:
   A surface loop `(let loop ([x init]) body)` (or mutually recursive tail-only `letrec`) with exit paths $E_1, dots, E_m$ and outer loop-carried state `st` elaborates in the calculus using standard `with-alg_0` + `fix` with zero Core loop primitives:
   - `with-alg_0` binds an abort-only protocol $G_"exit"$ (`exit_k : "Payload"_k -> Q_(D,"fin")` returning unified $B_"ret"$) around `fix loop. lambda_0^("Any") (st, x). ... : bot` (or a tagged multi-entry `fix` dispatch for mutual `letrec` join blocks).
   - Back-edges / tail jumps invoke `loop (st, next_x) : bot` strictly in tail position without first-class escaping (any iteration-local `borrow_0` has already been popped via `"popLocal"` inside `lambda (st, x)`, never leaking into `fix`'s `"Any"` closure capture), lowering directly to pure basic blocks and enabling standard Rank-1 `let`-generalization across `letrec` call sites.
   - The $k$-th exit path calls `call/sig(k_0, exit_k, (st, locals_k)) : bot`, transferring `st` into `on exit_k (_k, (st, locals_k)) => E_k` where each $E_k$ consumes or drops outer resources independently without unifying across exit branches.

= Syntax

Types $A, B$ are classified by representation kinds $kappa ::= "Type" mid "Unsized"$ (with subkinding $"Type" <=_K "Unsized"$) and indexed by region depth $r in NN$ ($0$ = innermost `let` frame):

$
kappa &::= "Type" quad "(statically sized values & pointers)" mid quad "Unsized" quad "(dynamically sized DSTs)" \
A, B &::= & a quad mid quad 1 quad mid quad bot quad mid quad A times B quad mid quad A + B quad mid quad mu a. thin A \
         & | thick A ->_r^m B \
         & | thick forall (a :: kappa). thin A quad mid quad forall_r^m (rho <=_F "bound"). thin A \
         & | thick forall (m_1 sqsubseteq m_2). thin A quad mid quad forall (alpha <= Sigma). thin A \
         & | thick "algPass"_r^m (Sigma, "id") quad mid quad "algAct"_r^m (G, B_"ret", "id") \
         & | thick "dyn"(Sigma, B_"ret") \
         & | thick "ref"_r^m thin A \
         & | thick "cont"_r^m (G, q_P) quad mid quad "cont"_r^m (G, q_D, B_"ret") \
         & | thick chevron.l ell : (A_"alg", "flag") mid rho chevron.r
$

Bare type binders $a$ default to $"Type"$ (`Sized`), while `"dyn"(Sigma, B_"ret") :: "Unsized"` (abbreviated `"dyn"(Sigma)` when passive or answer-polymorphic via $forall b$) and cannot inhabit variable binders (`x : A`), closures, products/sums, or `!v`; pointer constructors such as `"ref"_r^m thin A` accept $A :: "Unsized"$ and produce sized fat pointers of kind `"Type"` (`data_ptr`, `vtable_ptr`). Surface `(opaque ...)` return types elaborate directly as compile-time module/monomorphization abstractions over concrete singleton/algebra types (RPIT style, requiring no runtime existential `pack`/`unpack` terms).

Both protocol sides share one bipartite continuation family: `"cont"_r^m(G, q_P)` is Primal's prompt-entry continuation into the enclosing algebra (independent of $B_"ret"$), while `"cont"_r^m(G, q_D, B_"ret")` is Dual's resumption continuation carrying answer type $B_"ret"$ (`"cont"_r^m(A, B)` abbreviates the 2-state $G_2$ projection).

== Intrinsic Type Modalities

$
"tyMod"(a) &= "boundMod"(Delta, a) quad "(defaults to Lin when unconstrained)" \
"tyMod"(1) &= "tyMod"(bot) = "Any" \
"tyMod"(A times B) &= "tyMod"(A + B) = "tyMod"(A) inter.sq "tyMod"(B) \
"tyMod"(forall a. thin A) &= "tyMod"(forall (m_1 sqsubseteq m_2). thin A) = "tyMod"(forall (alpha <= Sigma). thin A) = "tyMod"(mu a. thin A) = "tyMod"(A) \
"tyMod"(A ->_r^m B) &= "tyMod"(forall_r^m (rho <=_F "bound"). thin A) = m \
"tyMod"("algPass"_r^m (Sigma, "id")) &= "tyMod"("algAct"_r^m (G, B_"ret", "id")) = m \
"tyMod"("dyn"(Sigma, B_"ret")) &= "Lin" \
"tyMod"("ref"_r^m thin A) &= "tyMod"("cont"_r^m (G, q_P)) = "tyMod"("cont"_r^m (G, q_D, B_"ret")) = m
$
(where `mu` and `forall` extend $Delta$ with default intrinsic bound $"Lin"$ when unconstrained.)
Surface function pointers `(fn ...)` ($r = "topReg"$, $m = "Any"$, empty captures) and elaborated closures/built-in `Fn` signatures lower uniformly into Core arrows $A ->_r^m B$ and passive nominal algebras `"algPass"_r^m` (keeping Core calculus free of `Fn`-specific primitives). Nominal `define-type #:mod m` declarations may restrict `tyMod` ($m sqsubseteq "tyMod"_"struct"$ on transparent ADTs, or override `tyMod` directly on `#:opaque` ADTs inside `manual-proof` boundaries such as `Vec` or `Uninit`).

== Inductive Type Strengthening ($"StrengthenTy"$)

Exiting a `let` or local `borrow_0` frame strengthens its result type from region `0`, rejecting `r = 0` pointers, closures, capturing algebra values, and downward protocol continuations while shifting outer indices $r + 1 |-> r$:

$
"StrengthenTy"(a, a) quad "StrengthenTy"(1, 1) quad "StrengthenTy"(bot, bot) \
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"(A times B, A' times B')) quad
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"(A + B, A' + B')) \
frac("StrengthenTy"(A, A'), "StrengthenTy"(mu a. thin A, mu a. thin A')) quad
frac("StrengthenTy"(A, A'), "StrengthenTy"(forall a. thin A, forall a. thin A')) \
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"(A ->_(r+1)^m B, A' ->_r^m B')) quad
frac("StrengthenTy"(A, A') quad "StrengthenReg"("b", "b'"), "StrengthenTy"(forall_(r+1)^m (rho <=_F "b"). thin A, forall_r^m (rho <=_F "b'"). thin A')) \
"StrengthenTy"("algPass"_(r+1)^m (Sigma, "id"), "algPass"_r^m (Sigma, "id")) quad
frac("StrengthenTy"(B, B'), "StrengthenTy"("algAct"_(r+1)^m (G, B, "id"), "algAct"_r^m (G, B', "id"))) \
frac("StrengthenTy"(A, A'), "StrengthenTy"("ref"_(r+1)^m thin A, "ref"_r^m thin A')) quad
"StrengthenTy"("cont"_(r+1)^m (G, q_P), "cont"_r^m (G, q_P)) \
frac("StrengthenTy"(B, B'), "StrengthenTy"("cont"_(r+1)^m (G, q_D, B), "cont"_r^m (G, q_D, B')))
$

We write $"WfAt"(r, A)$ when every region $r'$ occurring in $A$ satisfies $r <=_F r'$ (for $r in NN$, equivalently $A$ passes $r$ consecutive applications of $"StrengthenTy"$; for $r = "topReg"$, every region in $A$ is $"topReg"$), and $"shift"_R(-)$ for the $+1$ region-index lifting.

== ANF Terms (`Val` and `Expr`)

$
v ::= & x mid () mid ell_r^(i, pi) \
      & | thick lambda_r^m x. thin e mid Lambda (a :: kappa). thin e mid Lambda_r^m (rho <=_F "bound"). thin e \
      & | thick Lambda (m_1 sqsubseteq m_2). thin e mid Lambda (alpha <= Sigma). thin e \
      & | thick "algPass"_r^m \{ f_i = v_i \} mid "algAct"_r^m (G, B_"ret") \{ "on" q_D (k, y) => h_(q_D) \} \
      & | thick (v_1, v_2) mid "inl"(v) mid "inr"(v) mid "roll"(v) \
e ::= & v mid v_1 thin v_2 mid v thin [A] mid v thin ["reg"] mid v thin [m] mid v thin [A_"alg"] \
      & | thick "let" thin x = e_1 "in" e_2 \
      & | thick "borrow"_r^m (x) "as" p "in" e \
      & | thick "ref"_r thin v mid !v mid "replace"(v_1, v_2) mid "reborrow"_r^m thin v mid "to-dyn"_Sigma(v) \
      & | thick "proj-ref"_i(v) mid "split-ref"(v, r_1, r_2 => e) mid "case-ref"(v, r_1 => e_1, r_2 => e_2) \
      & | thick "split"(v, x_1, x_2 => e) mid "case"(v, x_1 => e_1, x_2 => e_2) mid "unroll"(v, x => e) \
      & | thick "guard"(v_c, e) mid "with-alg"_r(v_"alg") "in" e mid "with-alg"_r(e_"alg") "in" e \
      & | thick "call/sig"(v_k, alpha, v) \{ beta(y, k') => e_beta mid q_(P,"fin")(y) => e_"fin" \} \
      & | thick "resume"(v_k, beta, v) mid "fix" thin f. thin v mid "absurd" thin v
$

Inline prompt-sharing handlers $e_"alg"$ retain the existing `algAct` syntax with direct prompt binder `k_0`:
$ e_"alg" ::= "algAct"^(m_0, "Lin") (k_0 : G "at" q_0) \{ "on" q_D (k, y) => h_(q_D) \} $
where any droppable cleanup state $q_(D,"drop") in Q_D^"res"$ is simply an ordinary Dual node binding `k` and returning `()` along `"drop-ret"`, while first-class algebra values `v` (`"algPass"`, `"algAct"_r^m`, or `Lambda`-abstracted functors) close over their captures via `"ClosureCtx"` before being installed by `"with-alg"_r(v_"alg")` or coerced via `"to-dyn"_Sigma(v)`.

= Stratified Constraint Environment

Constraints live in $Delta = (Delta_F, Delta_r, Delta_m, Delta_Sigma)$:

#table(
  columns: (1.5fr, 2fr, 1.5fr, 2fr),
  align: (left, left, left, left),
  stroke: 0.5pt + luma(180),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Category*], [*Judgement Form*], [*Complexity*], [*Decision Procedure*],
  [Representation Kind], [$Delta tack.rr A :: kappa$], [$O(|A|)$], [Structural kinding with $"Type" <=_K "Unsized"$],
  [Modality Lattice], [$Delta tack.rr m_1 sqsubseteq m_2$], [$O(1)$], [Product comparison ($l_2 <=_L l_1 and u_1 <=_U u_2$)],
  [Region Inclusion], [$Delta tack.rr r_"in" <=_F r_"out"$], [$O(1)$], [Lexical `let`-nesting depth comparison ($r_"in" <= r_"out"$ in $NN$)],
  [Row Unification], [$Delta tack.rr rho_1 equiv rho_2$], [$O(|rho|)$], [Sorted first-order Rémy-flag term unification],
  [Signature Sharing], [$Delta tack.rr X <= Sigma "with type" alpha = tau$], [$O(n alpha(n))$], [Disjoint-set Union-Find equivalence normalization]
)

Inner `with-alg` bindings for an already active monomorphic key $ell = (Sigma, tau_1, dots, tau_n)$ suspend the outer entry to `"Dep"` inside the inner scope:
$ rho_"inner" = chevron.l ell |-> (A_"new", "active") mid rho_"outer"[ell |-> "Dep"] chevron.r $

= Static Semantics

== Contexts, Borrow Tags (`Loan`), and Leftover Relations

$
"bk" in "BorrowKind" &::= "shared" mid "excl" \
l in "Loan"_d        &::= (r, "bk") quad (r in "Reg"_d) \
Gamma                &::= dot mid Gamma, x : (A, m, L) quad (L : "List"("Loan"_d))
$

A length-indexed value context $Gamma$ maps each variable $x$ to a `CtxEntry` $(A, m, L)$ recording its type $A$, remaining modality $m$, and orthogonal list of active borrow provenance tags $L$. Borrowing maps a kind to a droppable reference modality via $"toRefMod"("shared") = "Any" = (l_0, u_omega)$ and $"toRefMod"("excl") = "Aff" = (l_0, u_1)$.

=== Context Operations and Predicates

1. *Modality Update & Loan Recording*:
   $Gamma[x |->_m m']$ (`Ctx.setMod`) replaces $x$'s remaining modality with $m'$, preserving its type and active loans; $"addLoan"(Gamma, x, l)$ (`Ctx.addLoan`) prepends $l$ to $x$'s loan list.
2. *Borrow Eligibility (`canBorrow`)*:
   $
   "canBorrow"("bk", m, L) <==> (m."upper" != u_0) and cases(
     L = emptyset & "if" "bk" = "excl",
     forall (r, "bk'") in L. thin "bk'" != "excl" & "if" "bk" = "shared"
   )
   $
3. *Lexical Lifting (`shift_R`) and Pure Innermost Region-0 Exit (`popLocal`)*:
   `"shift"_R(Gamma)` lifts every binding's type and every loan region $(r, "bk") |-> (r + 1, "bk")$ across $d |-> d + 1$. On pure lexical innermost exit from region `0` ($d + 1 |-> d$, triggered by `"t-let"`, `"t-borrow-local"`, and `"t-with-alg-act"`), `"popLocal"(Gamma)` strengthens each binding type, preserves its remaining modality $m$, and pops depth-0 loans while shifting outer loans $r + 1 |-> r$ via `"filterMap" "Loan.strengthen"`. Values that outlive an inner scope lower via outer-slot hoisting (`MaybeUninit` + `set!`) rather than arbitrary-depth region cuts.
4. *Context Shape Agreement (`CtxSameShape`) and Leftover Subsumption (`CtxLe`, $<=_"ctx"$)*:
   - $"CtxSameShape"(Gamma_1, Gamma_2)$ holds iff $Gamma_1$ and $Gamma_2$ have identical types and active loan lists at every index $x$.
   - $Gamma_1 <=_"ctx" Gamma_2$ (`CtxLe`) holds iff $"CtxSameShape"(Gamma_1, Gamma_2)$ and $forall x. thin Gamma_1(x)."mod" <=_"ctx" Gamma_2(x)."mod"$.
   - Non-`bot` branches (`"t-case"`, `"t-case-ref"`) converge via `"t-sub"` ($<=_"ctx"$), enforcing full `"CtxSameShape"` (including identical active `loans`) and $l_1$ discharge; only `bot`-returning `"t-absurd"` branches exempt `loans` and $l_1$ obligations.
5. *Closure Capture Accounting (`ClosureCtx`)*:
   For a closure of region $r$ and modality $m$, $"ClosureCtx"(r, m, Gamma_"in", Gamma_"bodyIn", Gamma_"bodyOut", Gamma_"out")$ holds pointwise on every index $x$ with entries $(b_"in", b_"bodyIn", b_"bodyOut", b_"out")$ iff:
   - All four entries agree on type and active loans ($b_"bodyIn"."ty" = b_"bodyOut"."ty" = b_"out"."ty" = b_"in"."ty"$ and $b_"bodyIn"."loans" = b_"bodyOut"."loans" = b_"out"."loans" = b_"in"."loans"$), and $"discharged"(b_"bodyOut"."mod")$ holds; and
   - Either *uncaptured*: $b_"bodyIn"."mod" = "Zero"$ and $b_"out"."mod" = b_"in"."mod"$;
   - Or *captured*: $"WfAt"(r, b_"in"."ty")$ and $m."upper" != u_0$, with $(b_"bodyIn"."mod", b_"out"."mod")$ determined from $(m."upper", m."lower", b_"in"."mod")$ by:
     #table(
       columns: (1.6fr, 1.4fr, 1.4fr, 1.4fr),
       align: (left, left, left, left),
       stroke: 0.5pt + luma(180),
       fill: (x, y) => if y == 0 { luma(240) } else { none },
       [*Closure $(m."upper", m."lower")$*], [*Input $b_"in"."mod"$*], [*Body $b_"bodyIn"."mod"$*], [*Leftover $b_"out"."mod"$*],
       [$(u_omega, l_0)$ (`Any`)], [$(l, u_omega)$], [$(l_0, u_omega)$], [$(l, u_omega)$],
       [$(u_omega, l_1)$ (`Rel`)], [$(l, u_omega)$], [$(l, u_omega)$], [$(l_0, u_omega)$],
       [$(u_1, l_0)$ (`Aff`)], [$(l_0, u_1)$], [$(l_0, u_1)$], [$(l_0, u_0)$],
       [$(u_1, l_0)$ (`Aff`)], [$(l, u_omega)$], [$(l_0, u_omega)$], [$(l, u_omega)$],
       [$(u_1, l_1)$ (`Lin`)], [$(l, u_1)$], [$(l, u_1)$], [$(l_0, u_0)$],
       [$(u_1, l_1)$ (`Lin`)], [$(l, u_omega)$], [$(l, u_omega)$], [$(l_0, u_omega)$],
     )

== Unified Input-Output Typing ($Delta; Gamma_"in" tack.r_s t : A tack.l Gamma_"out"$)

Typing is a unified input-output judgment indexed by term sort $s in \{v, e\}$ (writing $tack.r_v$ for values and $tack.r$ for expressions), together with value inclusion (`t-val`) and explicit leftover subsumption (`t-sub`):

#rule($Delta; Gamma_"in" tack.r_v v : A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r v : A tack.l Gamma_"out"$,
      label: "t-val")

#rule($Delta; Gamma_"in" tack.r_s t : A tack.l Gamma_"mid" quad Gamma_"mid" <=_"ctx" Gamma_"out"$,
      $Delta; Gamma_"in" tack.r_s t : A tack.l Gamma_"out"$,
      label: "t-sub")

== Value Typing ($Delta; Gamma_"in" tack.r_v v : A tack.l Gamma_"out"$)

#rule($Gamma(x) = (A, m, emptyset) quad "use"(m) = "some"(m')$,
      $Delta; Gamma tack.r_v x : A tack.l Gamma[x |->_m m']$,
      label: "v-var")

#rule($ $,
      $Delta; Gamma tack.r_v () : 1 tack.l Gamma$,
      label: "v-unit")

#rule($Delta; Gamma_0 tack.r_v v_1 : A tack.l Gamma_1 quad Delta; Gamma_1 tack.r_v v_2 : B tack.l Gamma_2$,
      $Delta; Gamma_0 tack.r_v (v_1, v_2) : A times B tack.l Gamma_2$,
      label: "v-pair")

#rule($Delta; Gamma_"in" tack.r_v v : A_i tack.l Gamma_"out" quad Delta tack.rr A_(3 - i) :: "Type" quad i in \{1, 2\}$,
      $Delta; Gamma_"in" tack.r_v "in"_i(v) : A_1 + A_2 tack.l Gamma_"out"$,
      label: "v-inj")

#rule($Delta; Gamma_"in" tack.r_v v : A[a := mu a. thin A] tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r_v "roll"(v) : mu a. thin A tack.l Gamma_"out"$,
      label: "v-roll")

#rule($Delta tack.rr A :: "Type" quad "ClosureCtx"(r, m, Gamma_"in", Gamma_"bodyIn", Gamma_"bodyOut", Gamma_"out") \ Delta; Gamma_"bodyIn", x : (A, "tyMod"(A) inter.sq m, emptyset) tack.r e : B tack.l Gamma_"bodyOut", x : (A, m_"arg,out", emptyset) \ "discharged"(m_"arg,out") quad "WfAt"(r, A) quad "WfAt"(r, B)$,
      $Delta; Gamma_"in" tack.r_v lambda_r^m x. thin e : A ->_r^m B tack.l Gamma_"out"$,
      label: "v-lam")

#rule($"ClosureCtx"(r, m, Gamma_"in", Gamma_"bodyIn", Gamma_"bodyOut", Gamma_"out") \ Delta, rho <=_F "bound"; Gamma_"bodyIn" tack.r e : A tack.l Gamma_"bodyOut" quad "WfAt"(r, forall_r^m (rho <=_F "bound"). thin A)$,
      $Delta; Gamma_"in" tack.r_v Lambda_r^m (rho <=_F "bound"). thin e : forall_r^m (rho <=_F "bound"). thin A tack.l Gamma_"out"$,
      label: "v-rlam")

#rule($Delta, a :: kappa; Gamma_"in" tack.r e : A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r_v Lambda (a :: kappa). thin e : forall (a :: kappa). thin A tack.l Gamma_"out"$,
      label: "v-tlam")

#rule($Delta, m_1 sqsubseteq m_2; Gamma_"in" tack.r e : A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r_v Lambda (m_1 sqsubseteq m_2). thin e : forall (m_1 sqsubseteq m_2). thin A tack.l Gamma_"out"$,
      label: "v-mlam")

#rule($Delta, alpha <= Sigma; Gamma_"in" tack.r e : A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r_v Lambda (alpha <= Sigma). thin e : forall (alpha <= Sigma). thin A tack.l Gamma_"out"$,
      label: "v-siglam")

#rule($ $,
      $Delta; Gamma tack.r_v "algPass"_r^m (Sigma, "id") : "algPass"_r^m (Sigma, "id") tack.l Gamma$,
      label: "v-alg-pass")

#rule($Delta tack.rr B_"ret" :: "Type"$,
      $Delta; Gamma tack.r_v "algAct"_r^(m_0) (G, B_"ret", "id") : "algAct"_r^(m_0) (G, B_"ret", "id") tack.l Gamma$,
      label: "v-alg-act")

== Expression Typing ($Delta; Gamma_"in" tack.r e : A tack.l Gamma_"out"$)

=== Applications, `let`-Regions, Pattern Elims, `fix`, and `absurd`

#rule($Delta; Gamma_0 tack.r_v v_1 : A ->_r^m B tack.l Gamma_1 quad Delta; Gamma_1 tack.r_v v_2 : A tack.l Gamma_2 quad u_1 <=_U "upper"(m)$,
      $Delta; Gamma_0 tack.r v_1 thin v_2 : B tack.l Gamma_2$,
      label: "t-app")

#rule($Delta; Gamma_"in" tack.r_v v : forall_r^m (rho <=_F "bound"). thin A tack.l Gamma_"out" quad Delta tack.rr r_"arg" <=_F "bound" quad u_1 <=_U "upper"(m)$,
      $Delta; Gamma_"in" tack.r v thin [r_"arg"] : A[rho := r_"arg"] tack.l Gamma_"out"$,
      label: "t-rapp")

#rule($Delta; Gamma_"in" tack.r_v v : forall (a :: kappa). thin A tack.l Gamma_"out" quad Delta tack.rr B :: kappa$,
      $Delta; Gamma_"in" tack.r v thin [B] : A[a := B] tack.l Gamma_"out"$,
      label: "t-tapp")

#rule($Delta; Gamma_"in" tack.r_v v : forall (m_1 sqsubseteq m_2). thin A tack.l Gamma_"out" quad Delta tack.rr m sqsubseteq m_2$,
      $Delta; Gamma_"in" tack.r v thin [m] : A[m_1 := m] tack.l Gamma_"out"$,
      label: "t-mapp")

#rule($Delta; Gamma_"in" tack.r_v v : forall (alpha <= Sigma). thin A tack.l Gamma_"out" quad Delta tack.rr A_"alg" <= Sigma$,
      $Delta; Gamma_"in" tack.r v thin [A_"alg"] : A[alpha := A_"alg"] tack.l Gamma_"out"$,
      label: "t-sigapp")

#rule($Delta; Gamma_0 tack.r e_1 : A tack.l Gamma_1 quad Delta tack.rr A :: "Type" \ Delta; "shift"_R(Gamma_1), x : ("shift"_R(A), "tyMod"(A), emptyset) tack.r e_2 : B_"body" tack.l Gamma_2, x : ("shift"_R(A), m_(x,"out"), L_(x,"out")) \ "discharged"(m_(x,"out")) quad "filterMap"("Loan.strengthen", L_(x,"out")) = emptyset quad "StrengthenTy"(B_"body", B)$,
      $Delta; Gamma_0 tack.r "let" thin x = e_1 "in" e_2 : B tack.l "popLocal"(Gamma_2)$,
      label: "t-let")

Notice how `"t-let"` unifies sequential binding and region allocation in a single rule: evaluating $e_1$ threads $Gamma_0 |-> Gamma_1$ in the outer frame, while $e_2$ enters region `0` (`shift_R`), checks that $x$'s obligation is discharged and no outer loans remain on $x$, strengthens $B_"body"$ to $B$, and pops region `0` via `"popLocal"(Gamma_2)`.

#rule($Delta; Gamma_0 tack.r_v v : A_1 times A_2 tack.l Gamma_1 \ Delta; Gamma_1, x_1 : (A_1, "tyMod"(A_1), emptyset), x_2 : (A_2, "tyMod"(A_2), emptyset) tack.r e : B tack.l Gamma_2, x_1 : (A_1, m_(1,"out"), emptyset), x_2 : (A_2, m_(2,"out"), emptyset) \ "discharged"(m_(1,"out")) quad "discharged"(m_(2,"out"))$,
      $Delta; Gamma_0 tack.r "split"(v, x_1, x_2 => e) : B tack.l Gamma_2$,
      label: "t-split")

#rule($Delta; Gamma_0 tack.r_v v : A_1 + A_2 tack.l Gamma_1 \ Delta; Gamma_1, x_1 : (A_1, "tyMod"(A_1), emptyset) tack.r e_1 : B tack.l Gamma_"out", x_1 : (A_1, m_(1,"out"), emptyset) quad "discharged"(m_(1,"out")) \ Delta; Gamma_1, x_2 : (A_2, "tyMod"(A_2), emptyset) tack.r e_2 : B tack.l Gamma_"out", x_2 : (A_2, m_(2,"out"), emptyset) quad "discharged"(m_(2,"out"))$,
      $Delta; Gamma_0 tack.r "case"(v, x_1 => e_1, x_2 => e_2) : B tack.l Gamma_"out"$,
      label: "t-case")

In `"t-case"`, both branches unify at a common leftover context $Gamma_"out"$ (using `"t-sub"` to weaken any branch that retains strictly more permissions, preserving exact `loans` equality and $l_1$ obligations on all non-`bot` paths).

#rule($Delta; Gamma_0 tack.r_v v : mu a. thin A tack.l Gamma_1 quad A' = A[a := mu a. thin A] \ Delta; Gamma_1, x : (A', "tyMod"(A'), emptyset) tack.r e : B tack.l Gamma_2, x : (A', m_"out", emptyset) quad "discharged"(m_"out")$,
      $Delta; Gamma_0 tack.r "unroll"(v, x => e) : B tack.l Gamma_2$,
      label: "t-unroll")

#rule($Delta; Gamma_"in" tack.r_v v : A ->_r^"Any" A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r "fix" thin f. thin v : A tack.l Gamma_"out"$,
      label: "t-fix")

In `"t-fix"`, requiring $v : A ->_r^"Any" A$ automatically subjects the recursive body to `"Any"` capture checking in `"v-lam"` (`ClosureCtx`), keeping capture checking uniform when `fix` encodes `named let` / `letrec` join blocks (enforced non-first-class and tail-call only at elaboration time), while any iteration-local `borrow_0` is popped via `"popLocal"` inside the body.

#rule($Delta; Gamma_"in" tack.r_v v : bot tack.l Gamma_"mid" quad forall z. thin Gamma_"out"(z)."ty" = Gamma_"mid"(z)."ty" quad forall z. thin "upper"(Gamma_"out"(z)."mod") <=_U "upper"(Gamma_"mid"(z)."mod")$,
      $Delta; Gamma_"in" tack.r "absurd" thin v : A tack.l Gamma_"out"$,
      label: "t-absurd")

`"t-absurd"` allows any output context $Gamma_"out"$ matching $Gamma_"mid"$'s binding types without raising any variable's upper permission bound ($"upper"(Gamma_"out"(z)."mod") <=_U "upper"(Gamma_"mid"(z)."mod")$). Returning `bot` exempts both pending $l_1$ obligations and active `loans` along unreachable paths while never resurrecting erased $u_0$ bindings; conversely, non-`bot` branches (`"t-case"`, `"t-case-ref"`) still require full `CtxLe` convergence (identical active `loans` and $<=_"ctx"$), so `loans` and $l_1$ obligations are exempted *if and only if* returning `bot`.

=== Borrowing and Store Operations

#rule($Gamma_"in"(x) = (A_x, m_x, L_x) quad "canBorrow"("bk", m_x, L_x) quad m_"ref" = "toRefMod"("bk") \ Gamma_"bodyIn" = "addLoan"("shift"_R(Gamma_"in"), x, (0, "bk")), p : ("ref"_0^(m_"ref") ("shift"_R A_x), m_"ref", emptyset) \ Delta; Gamma_"bodyIn" tack.r e : B_"body" tack.l Gamma_"mid", p : ("ref"_0^(m_"ref") ("shift"_R A_x), m_("ref","out"), L_("ref","out")) \ "discharged"(m_("ref","out")) quad "filterMap"("Loan.strengthen", L_("ref","out")) = emptyset quad "StrengthenTy"(B_"body", B)$,
      $Delta; Gamma_"in" tack.r "borrow"_0^("bk")(x) "as" p "in" e : B tack.l "popLocal"(Gamma_"mid")$,
      label: "t-borrow-local")

#rule($Gamma_"in"(x) = (A_x, m_x, L_x) quad "WfAt"(r, A_x) quad "canBorrow"("bk", m_x, L_x) quad m_"ref" = "toRefMod"("bk") \ Gamma_"bodyIn" = "addLoan"(Gamma_"in", x, (r, "bk")), p : ("ref"_r^(m_"ref") A_x, m_"ref", emptyset) \ Delta; Gamma_"bodyIn" tack.r e : B tack.l Gamma_"out", p : ("ref"_r^(m_"ref") A_x, m_("ref","out"), emptyset) quad "discharged"(m_("ref","out"))$,
      $Delta; Gamma_"in" tack.r "borrow"_r^("bk")(x) "as" p "in" e : B tack.l Gamma_"out"$,
      label: "t-borrow-outer")

Region lifetime exit uses pure lexical innermost popping (`"popLocal"` on `"t-let"`, `"t-borrow-local"`, and `"t-with-alg-act"`), treating shared (`Any`) and exclusive (`Aff`) borrows uniformly without per-variable `Lock` tracking: `"t-borrow-local"` pushes region `0` and releases its `(0, bk)` loan upon returning from `e`, while `"t-borrow-outer"` records a loan `(r, bk)` at an enclosing region `r` that is released when the enclosing `"popLocal"` for `r` exits. Values computed inside an inner region that must survive an enclosing scope lower via outer-slot hoisting (`MaybeUninit` + `set!`) rather than arbitrary-depth region cuts.

#rule($"lower"("tyMod"(A)) = l_0 quad Delta tack.rr A :: "Type" quad "WfAt"(r, A) quad Delta; Gamma_"in" tack.r_v v : A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r "ref"_r thin v : "ref"_r^"Aff" A tack.l Gamma_"out"$,
      label: "t-new")

#rule($u_1 <=_U "upper"(m_"ref") quad u_omega <=_U "upper"("tyMod"(A)) quad Delta tack.rr A :: "Type" quad Delta; Gamma_"in" tack.r_v v : "ref"_r^(m_"ref") A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r !v : A tack.l Gamma_"out"$,
      label: "t-get")

#rule($Delta tack.rr A :: "Type" quad Delta; Gamma_0 tack.r_v v_1 : "ref"_r^"Aff" A tack.l Gamma_1 quad Delta; Gamma_1 tack.r_v v_2 : A tack.l Gamma_2$,
      $Delta; Gamma_0 tack.r "replace"(v_1, v_2) : A tack.l Gamma_2$,
      label: "t-replace")

#rule($Delta tack.rr r' <=_F r quad m sqsubseteq m' quad u_1 <=_U "upper"(m) quad Delta tack.rr A :: "Unsized" \ Delta; Gamma_"in" tack.r_v v : "ref"_r^m A tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r "reborrow"_(r')^(m') thin v : "ref"_(r')^(m') A tack.l Gamma_"out"$,
      label: "t-reborrow")

#rule($Delta tack.rr r' <=_F r_1 quad Delta tack.rr r' <=_F r_2 quad u_1 <=_U "upper"(m_1) quad u_1 <=_U "upper"(m_2) \ (l_0, "upper"(m_1) union.sq_U "upper"(m_2)) sqsubseteq m' quad Delta tack.rr A :: "Unsized" \ Delta; Gamma_"in" tack.r_v v : "ref"_(r_1)^(m_1) ("ref"_(r_2)^(m_2) A) tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r "reborrow-nested"_(r')^(m') thin v : "ref"_(r')^(m') A tack.l Gamma_"out"$,
      label: "t-reborrow-nested")

#rule($Delta; Gamma_"in" tack.r_v v : "ref"_r^m ("algPass"_r^m(Sigma, "id")) tack.l Gamma_"out"$,
      $Delta; Gamma_"in" tack.r "to-dyn"_Sigma(v) : "ref"_r^m thin "dyn"(Sigma, B_"ret") tack.l Gamma_"out"$,
      label: "t-to-dyn")

#rule($Delta; Gamma_"in" tack.r_v v : "ref"_r^m (A_1 times A_2) tack.l Gamma_"out" quad i in \{1, 2\}$,
      $Delta; Gamma_"in" tack.r "proj-ref"_i(v) : "ref"_r^m A_i tack.l Gamma_"out"$,
      label: "t-proj-ref")

#rule($Delta; Gamma_0 tack.r_v v : "ref"_r^m (A_1 times A_2) tack.l Gamma_1 \ Delta; Gamma_1, r_1 : ("ref"_r^m A_1, m, emptyset), r_2 : ("ref"_r^m A_2, m, emptyset) tack.r e : B tack.l Gamma_2, r_1 : ("ref"_r^m A_1, m_(1,"out"), emptyset), r_2 : ("ref"_r^m A_2, m_(2,"out"), emptyset) \ "discharged"(m_(1,"out")) quad "discharged"(m_(2,"out"))$,
      $Delta; Gamma_0 tack.r "split-ref"(v, r_1, r_2 => e) : B tack.l Gamma_2$,
      label: "t-split-ref")

#rule($Delta; Gamma_0 tack.r_v v : "ref"_r^m (A_1 + A_2) tack.l Gamma_1 \ Delta; Gamma_1, r_1 : ("ref"_r^m A_1, m, emptyset) tack.r e_1 : B tack.l Gamma_"out", r_1 : ("ref"_r^m A_1, m_(1,"out"), emptyset) quad "discharged"(m_(1,"out")) \ Delta; Gamma_1, r_2 : ("ref"_r^m A_2, m, emptyset) tack.r e_2 : B tack.l Gamma_"out", r_2 : ("ref"_r^m A_2, m_(2,"out"), emptyset) quad "discharged"(m_(2,"out"))$,
      $Delta; Gamma_0 tack.r "case-ref"(v, r_1 => e_1, r_2 => e_2) : B tack.l Gamma_"out"$,
      label: "t-case-ref")

=== Unified Algebra Scoping (`with-alg`), Guard, and Bipartite Control

#rule($Delta; Gamma_0 tack.r_v v_c : "Guard" thin C tack.l Gamma_1 quad Delta; Gamma_1 tack.r e : B tack.l Gamma_2$,
      $Delta; Gamma_0 tack.r "guard"(v_c, e) : B tack.l Gamma_2$,
      label: "t-guard")

#rule($Delta; Gamma_0 tack.r_v v_"alg" : "algPass"_(r_"alg")^(m_0)(Sigma, "id") tack.l Gamma_1 quad Delta tack.rr r <=_F r_"alg" \ Delta; Gamma_1, d_ell : ("algPass"_(r_"alg")^(m_0)(Sigma, "id"), m_0, emptyset) tack.r e : B_"ret" tack.l Gamma_2, d_ell : ("algPass"_(r_"alg")^(m_0)(Sigma, "id"), m_(0,"out"), emptyset) \ "discharged"(m_(0,"out"))$,
      $Delta; Gamma_0 tack.r "with-alg-pass"_r(v_"alg") "in" e : B_"ret" tack.l Gamma_2$,
      label: "t-with-alg-pass")

#rule($Delta."protos"(G) = "some"("proto") quad Delta; Gamma_0 tack.r_v v_"alg" : "algAct"_(r_"alg")^(m_0)(G, B_"ret", "id") tack.l Gamma_1 \ Delta tack.rr r <=_F r_"alg" quad u_1 <=_U "upper"(m_0) \ Delta; "shift"_R(Gamma_1), k_0 : ("cont"_0^(m_0)(G, q_0), m_0, emptyset) tack.r e : B_"body" tack.l Gamma_2, k_0 : ("cont"_0^(m_0)(G, q_0), m_(0,"out"), L_(0,"out")) \ "discharged"(m_(0,"out")) quad "filterMap"("Loan.strengthen", L_(0,"out")) = emptyset quad "StrengthenTy"(B_"body", B_"ret")$,
      $Delta; Gamma_0 tack.r "with-alg-act"_r(v_"alg") "in" e : B_"ret" tack.l "popLocal"(Gamma_2)$,
      label: "t-with-alg-act")

For passive `with-alg`, binding the dictionary variable $d_ell : ("algPass"_(r_"alg")^(m_0)(Sigma, "id"), m_0, emptyset)$ directly in $Gamma_1$ ensures that closures $lambda_r^m$ created inside $e$ cannot escape past $r_"alg"$ or multiply-invoke `Aff` passive algebras past `"ClosureCtx"`. For active `with-alg`, `e` enters lexical region `0` (`shift_R`) with prompt continuation $k_0 : "cont"_0^(m_0)(G, q_0)$ and pops region `0` via `"popLocal"(Gamma_2)` after strengthening $B_"body"$ to $B_"ret"$.

#rule($alpha in Sigma_"act"(q_P) quad q_D = delta(q_P, alpha) quad B_"call" = "ExitTy"(q_P, alpha) \ Delta; Gamma_0 tack.r_v v_k : "cont"_r^(m_P)(G, q_P) tack.l Gamma_1 quad u_1 <=_U "upper"(m_P) \ Delta; Gamma_1 tack.r_v v : "Payload"(q_P, alpha) tack.l Gamma_2 \ forall beta in Sigma_"act"(q_D): \ quad "if" delta(q_D, beta) = q_P' in Q_P "then" Delta; Gamma_2, y : ("Payload"(q_D, beta), m_y, emptyset), k' : ("cont"_r^(m_P')(G, q_P'), m_P', emptyset) tack.r e_beta : B_"call" tack.l Gamma_"out", y : (\_, m_(y,"out"), emptyset), k' : (\_, m_(k',"out"), emptyset) \ quad "if" delta(q_D, beta) = q_"fin" in Q_(P,"fin") "then" Delta; Gamma_2, y : ("Payload"(q_D, beta), m_y, emptyset) tack.r e_"fin" : B_"call" tack.l Gamma_"out", y : (\_, m_(y,"out"), emptyset) \ "discharged"(m_(y,"out")) quad "discharged"(m_(k',"out"))$,
      $Delta; Gamma_0 tack.r "call/sig"(v_k, alpha, v) \{ beta(y, k') => e_beta mid q_(P,"fin")(y) => e_"fin" \} : B_"call" tack.l Gamma_"out"$,
      label: "t-call-sig")

#rule($Delta."protos"(G) = "some"("proto") quad "isResuming"(q_D) quad delta_D(q_D, beta) = "inl"(q_P) \ (Omega(q_D) = "MustCleanup" ==> m_K."lower" = l_1) quad u_1 <=_U "upper"(m_K) \ Delta; Gamma_0 tack.r_v v_k : "cont"_r^(m_K)(G, q_D, B_"ret") tack.l Gamma_1 \ Delta; Gamma_1 tack.r_v v : "Payload"(q_D, beta) tack.l Gamma_2$,
      $Delta; Gamma_0 tack.r "resume"(v_k, beta, v) : B_"ret" tack.l Gamma_2$,
      label: "t-resume")

Notice `"t-resume"` returns $B_"ret"$ on forward resumptions (preventing escaping `"cont"_r` handles from bypassing $B_"ret"$ via `bot`/`absurd`), requiring $m_K."lower" = l_1$ whenever $Omega(q_D) = "MustCleanup"$. Meanwhile `"t-call-sig"` checks branches against $B_"call" = "ExitTy"(q_P, alpha)$ with a shared leftover context $Gamma_"out"$ (reconciled via `"t-sub"`), partitioning Primal terminal return types cleanly per starting call edge (including `"drop"` bridges when $alpha = "drop"$).

= Type Erasure and CEK Abstract Machine

Type erasure $| - |$ strips modalities, regions, bounded quantifiers, `"reborrow"`, and `"to-dyn"`, preserving dynamic region markers `let_reg x = e_1 in e_2` / `bor x in e`, delimiter prompts, and fat pointers `(ell, "vtable")` for `"dyn"`.

== Machine State & Key Transitions

Configurations are tuples $chevron.l e, F, S_"store", D chevron.r$:
- Frame stack $F$: `LetF(x, e_2) :: F`, `LetMark(i) :: F`, `BorF(i, p, e) :: F`, `Prompt(p, G, q_P, H) :: F`, plus evaluation frames `AppF(v_2)` / `CaseF(...)` if sub-expressions evaluate to values.
- Region store $S_"store"$ maps region IDs $i in NN$ to `Active(cells)` / `Freed` and continuation cells `cLin(used?, slice, dropCln)`.

$
chevron.l "let" thin x = e_1 "in" e_2, F, S, D chevron.r &arrow.r chevron.l e_1, "LetF"(x, e_2) :: F, S, D chevron.r \
chevron.l v, "LetF"(x, e_2) :: F, S, D chevron.r &arrow.r chevron.l e_2[x := v], "LetMark"(i_"fresh") :: F, S[i_"fresh" |-> "Active"(emptyset)], D chevron.r \
chevron.l v, "LetMark"(i) :: F, S, D chevron.r &arrow.r cases(
  "trap"("leaked") & "if live linear cell remains in" i,
  chevron.l v, F, S[i |-> "Freed"], D chevron.r & "otherwise"
) \
chevron.l "ref" thin v, F, S, D chevron.r &arrow.r chevron.l ell^(i,"id"), F, S[ell^(i,"id") |-> v], D chevron.r \
chevron.l !ell, F, S, D chevron.r &arrow.r cases("trap"("dangled") & "if freed", chevron.l S(ell), F, S, D chevron.r) \
chevron.l "replace"(ell, v), F, S, D chevron.r &arrow.r cases("trap"("dangled") & "if freed", chevron.l v_"old", F, S[ell |-> v], D chevron.r) \
chevron.l "with-alg"(v_"alg") "in" e, F, S, D chevron.r &arrow.r chevron.l e[k_0 := "cont"_P(p)], "Prompt"(p, G, q_0, "handlers"(v_"alg")) :: F, S, D[p |-> q_0] chevron.r \
chevron.l "to-dyn"_Sigma(ell), F, S, D chevron.r &arrow.r chevron.l (ell, "vtable"_Sigma(S(ell))), F, S, D chevron.r
$

On `"call/sig"("cont"_P(p), alpha, v) { br }`:
- Unwinds $F_"slice"$ up to `"Prompt"(p, G, q_P, H)` (trapping `"dangled"` if absent), allocates linear cell $k_"id"$ containing `(false, F_"slice" + br, buildDrop(F_"slice"))`, transitions $D[p |-> delta(q_P, alpha)]$, and enters Dual clause $h_(q_D)[k := "cont"_D(k_"id"), y := v]$. (When $alpha = "drop"$, Primal enters Dual's unprivileged `"on" q_(D,"drop")(k, y)` cleanup handler, which resumes `()` along `"drop-ret"`.)

On `"resume"("cont"_D(k_"id"), beta, v)`:
- Checks `k_id`; traps `"reentered"` if `used? = true`, otherwise marks `used? = true`:
  - If $beta = "drop"$, invokes `buildDrop(F_"slice")` on caller stack $F$ over ordinary frames and returns `()` along `"drop-ret"` to Dual $delta(q_(P,"drop"), "drop-ret")$.
  - If $delta(q_D, beta) = q_P' in Q_P$, splices $"Prompt"(p, G, q_P', H) :: F_"slice"$ onto $F$ and enters $e_beta[y := v, k' := "cont"_P(p)]$.
  - If $delta(q_D, beta) = q_"fin" in Q_(P,"fin")$, splices $F_"slice"$ onto $F$ without reinstating the prompt and enters $e_"fin"[y := v]$.

= Metatheoretical Guarantees

1. *Preservation & Progress*: Closed well-typed ANF expressions preserve well-typedness under CEK steps and either evaluate to a value or step without entering `"dangled"`, `"leaked"`, or `"reentered"` traps.
2. *`let`-Region & Closure Borrow Soundness*: `"StrengthenTy"` and `"popLocal"` prevent references, prompt entries, downward continuations, and $r = 0$ closures from outliving any `let`, `borrow_0`, or `with-alg-act` frame while popping depth-0 loans uniformly on innermost lexical exit (with outer-surviving values lowered via slot hoisting / `MaybeUninit` + `set!`, and `bot`-returning `"t-absurd"` branches exempting `loans` and `l_1` obligations while preserving types and `upper` bounds); `"ClosureCtx"` seals captured bindings by region and modality so delayed `lambda`/`fix` bodies cannot smuggle linear or exclusive handles; and `"v-var"` requires empty active loans (`loans = []`) while `"canBorrow"` enforces shared/exclusive compatibility without `Lock` heuristics.
3. *Join-Point Basic Blocks & `named let` / `letrec` Expressiveness*: `"fix"` shares `"Any"` capture checking cleanly without second-class loop privileges in Core, while `with-alg_0` + `bot`-returning `fix` witnesses full multi-exit `named let` and tail-only `letrec` expressiveness (pure CFG basic blocks with `let`-generalization and non-unified exit types).
4. *Symmetric Unprivileged `#:drop` & Partitioned Protocol Termination*: Both Primal `cont_P` teardown and Dual `cont_D` teardown lower to ordinary `eff` bridges over standard stack frames (`"reentered"`-free and `"leaked"`-free), with Dual exits unified at $B_"ret"$ and Primal exits partitioned per call edge $(q_P, alpha)$.
5. *Decidable Constraint Checking*: All generic constraints resolve deterministically without backtracking ($O(1)$ modalities and region depth bounds, $O(|rho|)$ sorted row matching, $O(n alpha(n))$ signature sharing).
