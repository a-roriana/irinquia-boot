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

1. *Substructural Modality Contract Lattice*: Variable obligations, permissions, and reference aliasing/mutability are governed by a $2 times 4 = 8$-element product lattice $m = (l, u) in "Lower" times "Upper"$ over lower obligation $\{l_0 < l_1\}$ and upper permission semiring $\{u_0 < u_epsilon < u_1 < u_omega\}$.
2. *ANF Core & `let`-Bound Lexical Regions*: Every sequential binding `let x = e_1 in e_2` pushes lexical region `0` for `e_2` (`shift_R`) and pops it on exit via inductive type strengthening (`StrengthenTy`), preventing local references, downward/upward protocol continuations, and $r = 0$ closures from escaping without needing a separate `region` primitive.
3. *Stratified Usage & Cut Tuple $(U, K, B, C)$*: Judgments track persistent consumptions and escaping captures ($U$), region-indexed active borrows and confined closures ($K : NN -> "Upper"$), completed synchronous borrows ($B$), and cut-region sets $C = (C_"may", C_"must")$. Folding synchronous borrows $B$ back into closure captures $K'$ via `"closeUsage"` prevents delayed closures (`lambda` / `fix`) from hiding outer borrows; ordered sequential checking blocks `move ; borrow` races and rejects post-merge accesses to manually terminated regions (`end-reg`), treating shared (`Any`) and exclusive (`Aff`) borrows uniformly without per-variable `Lock` heuristics.
4. *Join-Point Recursion (`named let` & `letrec` Encoding)*: Surface `named let` and `letrec` bindings are non-first-class and tail-call only: they lower cleanly without privileged Core loop constructs via an enclosing downward `with-alg_0` (`exit_k` handlers to $Q_(D,"fin")$) around a `bot`-returning `fix` (whose shared `"Any"` capture scaling blocks escaping linear/exclusive borrows while permitting shared borrows), compiling directly to pure CFG basic-block jumps with Rank-1 `let`-generalization into the body.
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
             &| thick u_epsilon quad "(shared borrow / fractional read share, permission" thin in (0, 1)")" \
             &| thick u_1 quad "(exclusive / single use, permission 1)" \
             &| thick u_omega quad "(unrestricted / aliased use, permission" thin omega")"
$

The contract space forms a complete $2 times 4 = 8$ product lattice over $"Lower" times "Upper"$:

$
"Zero" &:= (l_0, u_0)        quad "(erased / moved / deprived-affine: no obligation, no permission)" \
"Bor"  &:= (l_0, u_epsilon) quad "(shared borrow handle / degraded-affine: fractional read share)" \
"Aff"  &:= (l_0, u_1)        quad "(affine / exclusive: at most once, can be dropped)" \
"Any"  &:= (l_0, u_omega)    quad "(unrestricted / shared: copyable, arbitrary use)" \
"Dep"  &:= (l_1, u_0)        quad "(deprived-linear: suspended linear obligation during exclusive borrow)" \
"Deg"  &:= (l_1, u_epsilon) quad "(degraded-linear: suspended linear obligation during shared borrow)" \
"Lin"  &:= (l_1, u_1)        quad "(linear: must be consumed exactly once)" \
"Rel"  &:= (l_1, u_omega)    quad "(relevant: at least once, can be duplicated)"
$

== Complete Semiring and Lattice Operations

1. *Sequential Accumulation* ($m_1 + m_2$):
   $ (l_1, u_1) + (l_2, u_2) := (l_1 +_L l_2, u_1 +_U u_2) $
   where $l_0 +_L l_0 = l_0$, otherwise $l_1$; and for all $u, u' in "Upper"$:
   $ u_0 +_U u = u +_U u_0 = u, quad u_epsilon +_U u_epsilon = u_epsilon, quad u_1 +_U u_2 = u_omega "otherwise" $
   In particular, $u_epsilon +_U u_1 = u_omega$, blocking concurrent shared reading and exclusive mutation/moves.

2. *Multiplicative Action / Scaling* ($m_1 dot m_2$ and $u dot_U u'$):
   Scaling inner resource usages by outer closure or borrow modality $m = (l, u)$:
   $ (l_1, u_1) dot (l_2, u_2) := (l_1 dot_L l_2, u_1 dot_U u_2) $
   where $l_1 dot_L l_2 = l_1$ iff $l_1 = l_1$ and $l_2 = l_1$, otherwise $l_0$; and $dot_U$ forms an associative, $+_U$-distributive semiring multiplication with identity $u_1$ and annihilator $u_0$:
   $
   u_0 dot_U u' &= u_0 &
   u_1 dot_U u' &= u' \
   u_epsilon dot_U u' &= cases(u_0 & "if" u' = u_0, u_epsilon & "otherwise") &
   u_omega dot_U u' &= cases(u_0 & "if" u' = u_0, u_epsilon & "if" u' = u_epsilon, u_omega & "if" u' in \{u_1, u_omega\})
   $
   Because $u_omega dot_U u_epsilon = u_epsilon$, unrestricted (`Any`) closures and `fix` bodies may safely hold shared borrows, whereas moves or mutable borrows scale to $u_omega dot_U u_1 = u_omega$ and are rejected.

3. *Branching Join* ($m_1 union.sq m_2$):
   $ (l_1, u_1) union.sq (l_2, u_2) := (l_1 inter.sq_L l_2, u_1 union.sq_U u_2) $
   where $l_1 inter.sq_L l_1 = l_1$, otherwise $l_0$, and $u_1 union.sq_U u_2$ takes the least upper bound in $u_0 < u_epsilon < u_1 < u_omega$.

4. *Contract Meet* ($m_1 inter.sq m_2$):
   $ (l_1, u_1) inter.sq (l_2, u_2) := (l_1 +_L l_2, u_1 inter.sq_U u_2) $
   where $u_1 inter.sq_U u_2$ takes the greatest lower bound in $u_0 < u_epsilon < u_1 < u_omega$.

5. *Satisfaction Preorder* ($m_1 sqsubseteq m_2$):
   $ (l_1, u_1) sqsubseteq (l_2, u_2) <==> (l_2 <=_L l_1) times (u_1 <=_U u_2) $

== References: Deref vs. Replace, Alloc vs. Borrow

- On values/closures ($A ->_r^m B$, $forall_r^m$), $m = (l, u)$ specifies a consumption contract. On references ($"ref"_r^m thin A$), the handle is droppable ($l_0$) and $m$ governs aliasing ($"Aff"$ = exclusive mutable $u_1$, $"Any"$ = shared read-only $u_omega$).
- *Privileged Dereference* (`!v`): Duplicates referent values ($S -> S times A$), requiring $u_epsilon <=_U "upper"(m_"ref")$ and $u_omega <=_U "upper"("tyMod"(A))$.
- *Universal Exchange* (`replace(v_1, v_2)`): Unitary tensor exchange ($S times A -> S times A$) requiring *no* droppability or copyability constraints on $A$. Destructive assignment $v_1 := v_2$ derives via discarding the old value (`"lower"("tyMod"(A)) <=_L l_0`).
- *Standalone Allocation (`ref_r v`) vs. Borrowing (`borrow`)*: `ref_r v` returns a droppable handle (`"lower"("tyMod"(A)) <=_L l_0` required), whereas `borrow` forms a lens to a stack binding whose linear cleanup remains hosted in the binding (`no` droppability restriction on $A$).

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
   - Back-edges / tail jumps invoke `loop (st, next_x) : bot` strictly in tail position without first-class escaping (any iteration-local `borrow_0` has already expired into `B(st)` inside `lambda (st, x)`, never leaking into `fix`'s $u_omega$ scaling), lowering directly to pure basic blocks and enabling standard Rank-1 `let`-generalization across `letrec` call sites.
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
"tyMod"("ref"_r^m thin A) &= "tyMod"("cont"_r^m (G, q_P)) = "tyMod"("cont"_r^m (G, q_D, B_"ret")) = m
$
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
frac("StrengthenTy"(A, A') quad "shift"_F("b", "b'"), "StrengthenTy"(forall_(r+1)^m (rho <=_F "b"). thin A, forall_r^m (rho <=_F "b'"). thin A')) \
"StrengthenTy"("algPass"_(r+1)^m (Sigma, "id"), "algPass"_r^m (Sigma, "id")) quad
frac("StrengthenTy"(B, B'), "StrengthenTy"("algAct"_(r+1)^m (G, B, "id"), "algAct"_r^m (G, B', "id"))) \
frac("StrengthenTy"(A, A'), "StrengthenTy"("ref"_(r+1)^m thin A, "ref"_r^m thin A')) quad
"StrengthenTy"("cont"_(r+1)^m (G, q_P), "cont"_r^m (G, q_P)) \
frac("StrengthenTy"(B, B'), "StrengthenTy"("cont"_(r+1)^m (G, q_D, B), "cont"_r^m (G, q_D, B')))
$

We write $"WfAt"(r, A)$ when $A$ passes $r$ consecutive applications of $"StrengthenTy"$, and $"shift"_R(-)$ for the $+1$ region-index lifting.

== ANF Terms (`Val` and `Expr`)

$
v ::= & x mid () mid ell_r^(i, pi) \
      & | thick lambda_r^m x. thin e mid Lambda (a :: kappa). thin e mid Lambda_r^m (rho <=_F "bound"). thin e \
      & | thick Lambda (m_1 sqsubseteq m_2). thin e mid Lambda (alpha <= Sigma). thin e \
      & | thick "algPass"_r^m \{ f_i = v_i \} mid "algAct"_r^m (G, B_"ret") \{ "on" q_D (k, y) => h_(q_D) \} \
      & | thick (v_1, v_2) mid "inl"(v) mid "inr"(v) mid "roll"(v) \
e ::= & v mid v_1 thin v_2 mid v thin [A] mid v thin ["reg"] mid v thin [m] mid v thin [A_"alg"] \
      & | thick "let" thin x = e_1 "in" e_2 \
      & | thick "borrow"_r^m (x) "as" p "in" e mid "end-reg"_k(e) \
      & | thick "ref"_r thin v mid !v mid "replace"(v_1, v_2) mid "reborrow"_r^m thin v mid "to-dyn"_Sigma(v) \
      & | thick "proj-ref"_i(v) mid "split-ref"(v, r_1, r_2 => e) mid "case-ref"(v, r_1 => e_1, r_2 => e_2) \
      & | thick "split"(v, x_1, x_2 => e) mid "case"(v, x_1 => e_1, x_2 => e_2) mid "unroll"(v, x => e) \
      & | thick "guard"(v_c, e) mid "with-alg"_r(v_"alg") "in" e mid "with-alg"_r(e_"alg") "in" e \
      & | thick "call/sig"(v_k, alpha, v) \{ beta(y, k') => e_beta mid q_(P,"fin")(y) => e_"fin" \} \
      & | thick "resume"(v_k, beta, v) mid "fix" thin f. thin v mid "absurd" thin v
$

Inline prompt-sharing handlers $e_"alg"$ retain the existing `algAct` syntax with direct prompt binder `k_0`:
$ e_"alg" ::= "algAct"^(m_0, "Lin") (k_0 : G "at" q_0) \{ "on" q_D (k, y) => h_(q_D) \} $
where any droppable cleanup state $q_(D,"drop") in Q_D^"res"$ is simply an ordinary Dual node binding `k` and returning `()` along `"drop-ret"`, while first-class algebra values `v` (`"algPass"`, `"algAct"_r^m`, or `Lambda`-abstracted functors) close over their captures via `"closeUsage"` before being installed by `"with-alg"_r(v_"alg")` or coerced via `"to-dyn"_Sigma(v)`.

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

== Contexts, Borrow Provenance, and Usage Tuples $(U, K, B, C)$

$
Gamma &::= dot mid Gamma, x : (A, m, L) \
L     &::= emptyset mid L union \{(r, u_"ref")\} quad (r in NN, thin u_"ref" in \{u_epsilon, u_1\})
$

Here $m$ is $x$'s host modality contract and $L$ records the active borrow provenance pairs $(r, u_"ref")$ suspending $x$ (shared vs. exclusive, tagged by the target region depth $r$ holding each loan). Define $x$'s effective accessible modality in $Gamma$ as:
$
"effMod"(m, emptyset) = m, quad
"effMod"(m, L) = cases(
  ("lower"(m), u_0) & "if" exists (r, u_1) in L,
  ("lower"(m), "upper"(m) inter.sq_U u_epsilon) & "otherwise"
)
$
Lexical lifting `"shift"_R(-)` increments every region depth in types $A$ as well as every borrow depth $(r, u_"ref") |-> (r + 1, u_"ref")$ in $L$.

Every value or expression judgment produces a tuple $Omega_u = (U, K, B, C)$:
- *$U : "dom"(Gamma) -> "Mod"$*: Net consumption (moves, linear calls, escaping closures).
- *$K : "dom"(Gamma) -> NN -> "Upper"$*: Active borrow pressure and confined closures indexed by lexical `let`-region depth $r in NN$. Write $"Kflat"(K)(z) := sum_(r >= 0) K(z, r)$ using $+_U$.
- *$B : "dom"(Gamma) -> "Upper"$*: Completed synchronous borrows.
- *$C = (C_"may", C_"must") in cal(P)(NN) times cal(P)(NN)$*: Outer region depths severed along normal-returning execution paths via `"end-reg"_k` (`C_may` tracks *may*-cut regions for merge safety; `C_must` tracks *must*-cut regions for releasing outer borrow demands). For pure values, $C = (emptyset, emptyset)$; for divergent `bot` expressions (`absurd`, `resume`), $C = (emptyset, NN)$.

=== Usage Operations

1. *Binder Check*: $"Check"(x, m, U, K) := (U(x) + (l_0, "Kflat"(K)(x))) sqsubseteq m$.
2. *Ordered Sequential Composition* ($Omega_1 ;_Gamma Omega_2$):
   When $e_1$ runs before $e_2$, completed borrows $B_1$ expire before $e_2$, whereas any prior move/capture conflicts with a subsequent synchronous borrow ($B_2(z) != u_0$), and any region depth $k in C_("may", 1)$ forbids $e_2$ from touching any binding whose type mentions region depth $<= k$:
   $
   (U_1, K_1, B_1, C_1) ;_Gamma (U_2, K_2, B_2, C_2) &:= (U_1 + U_2, K_1 + K_2, B_1 union.sq_U B_2, (C_("may",1) union C_("may",2), C_("must",1) union C_("must",2))) \
   "guarded by" quad & forall z in "dom"(Gamma). thin B_2(z) != u_0 ==> ("upper"(U_1(z)) +_U "Kflat"(K_1)(z) +_U B_2(z)) <=_U "upper"(m_z) \
   & forall k in C_("may",1), thin z in "dom"(Gamma). thin not "WfAt"(k + 1, A_z) ==> U_2(z) = "Zero" and "Kflat"(K_2)(z) = u_0 and B_2(z) = u_0
   $
   *(We write $Omega_1 ; Omega_2$ when $Gamma$ is clear.)*
3. *Branching Join* ($(U_1, K_1, B_1, C_1) union.sq (U_2, K_2, B_2, C_2)$):
   $ (U_1 union.sq U_2, K_1 +_"max" K_2, B_1 union.sq_U B_2, (C_("may",1) union C_("may",2), C_("must",1) inter C_("must",2))) $
4. *Closure Sealing* ($"closeUsage"(r, m, U, K, B)$):
   Folds all delayed body borrows $B$ and inner region captures $k <= r$ into live demands at region $r$:
   $
   U' &= m dot U, quad B' = 0 \
   K'(z, k) &= cases("upper"(m) dot_U (B(z) +_U sum_(i <= r) K(z, i)) & "if" k = r, 0 & "if" k < r, "upper"(m) dot_U K(z, k) & "if" k > r)
   $
   requiring $"CapturesWf"(r, Gamma, U', K')$, i.e., $"WfAt"(r, A_z)$ whenever $U'(z) != "Zero"$ or $"Kflat"(K')(z) != u_0$.
5. *Region Exit Shift* ($"shiftUsage"(U, K, B, C)$):
   $ U' = U, quad K'(z, k) = K(z, k + 1), quad B'(z) = B(z) union.sq_U K(z, 0), quad "shiftCut"(C_"may", C_"must") = (\{k - 1 mid k in C_"may", thin k > 0\}, \{k - 1 mid k in C_"must", thin k > 0\}) $
6. *Vacuous Divergence* ($"vac"(U)(z) := (l_1, "upper"(U(z)))$).

== Value Typing ($Delta; Gamma tack.r_v v : A tack.l (U, K, B)$)

*(Values embed into expressions with $C = (emptyset, emptyset)$ via a silent `Val`-to-`Expr` inclusion.)*

#rule($x : (A, m, L) in Gamma quad u_1 <=_U "upper"("effMod"(m, L))$,
      $Delta; Gamma tack.r_v x : A tack.l ({x |-> "Lin"}, 0, 0)$,
      label: "v-var")

#rule($ $,
      $Delta; Gamma tack.r_v () : 1 tack.l (0, 0, 0)$,
      label: "v-unit")

#rule($Delta; Gamma tack.r v_1 : A tack.l (U_1, K_1, B_1, (emptyset, \_)) quad Delta; Gamma tack.r v_2 : B tack.l (U_2, K_2, B_2, (emptyset, \_)) quad "compat"$,
      $Delta; Gamma tack.r_v (v_1, v_2) : A times B tack.l ((U_1, K_1, B_1) ; (U_2, K_2, B_2))$,
      label: "v-pair")

#rule($Delta; Gamma tack.r v : A_i tack.l (U, K, B, C) quad i in \{1, 2\}$,
      $Delta; Gamma tack.r_v "in"_i(v) : A_1 + A_2 tack.l (U, K, B)$,
      label: "v-inj")

#rule($Delta; Gamma tack.r v : A[a := mu a. thin A] tack.l (U, K, B, C)$,
      $Delta; Gamma tack.r_v "roll"(v) : mu a. thin A tack.l (U, K, B)$,
      label: "v-roll")

#rule($m_"arg" = "tyMod"(A) inter.sq m quad Delta tack.rr A :: "Type" quad Delta; Gamma, x : (A, m_"arg", emptyset) tack.r e : B tack.l (U, K, B_"b", (emptyset, \_)) \ "Check"(x, m_"arg", U, K) \ (U', K', 0) = "closeUsage"(r, m, U without x, K without x, B_"b" without x) \ "WfAt"(r, A) quad "WfAt"(r, B) quad "CapturesWf"(r, Gamma, U', K')$,
      $Delta; Gamma tack.r_v lambda_r^m x. thin e : A ->_r^m B tack.l (U', K', 0)$,
      label: "v-lam")

#rule($Delta, rho <=_F "bound"; Gamma tack.r e : A tack.l (U, K, B, (emptyset, \_)) \ (U', K', 0) = "closeUsage"(r, m, U, K, B) quad "WfAt"(r, forall_r^m (rho <=_F "bound"). thin A) quad "CapturesWf"(r, Gamma, U', K')$,
      $Delta; Gamma tack.r_v Lambda_r^m (rho <=_F "bound"). thin e : forall_r^m (rho <=_F "bound"). thin A tack.l (U', K', 0)$,
      label: "v-rlam")

#rule($Delta, a :: kappa; Gamma tack.r e : A tack.l (U, K, B, C) quad C_"may" = emptyset$,
      $Delta; Gamma tack.r_v Lambda (a :: kappa). thin e : forall (a :: kappa). thin A tack.l (U, K, B)$,
      label: "v-tlam")

#rule($Delta, m_1 sqsubseteq m_2; Gamma tack.r e : A tack.l (U, K, B, C) quad C_"may" = emptyset$,
      $Delta; Gamma tack.r_v Lambda (m_1 sqsubseteq m_2). thin e : forall (m_1 sqsubseteq m_2). thin A tack.l (U, K, B)$,
      label: "v-mlam")

#rule($Delta, alpha <= Sigma; Gamma tack.r e : A tack.l (U, K, B, C) quad C_"may" = emptyset$,
      $Delta; Gamma tack.r_v Lambda (alpha <= Sigma). thin e : forall (alpha <= Sigma). thin A tack.l (U, K, B)$,
      label: "v-siglam")

#rule($forall f_i in Sigma_"pass". thin Delta; Gamma tack.r_v v_i : "SigField"(Sigma, f_i) tack.l (U_i, K_i, 0) \ (U', K', 0) = "closeUsage"(r, m, sum_i U_i, sum_i K_i, 0) quad "CapturesWf"(r, Gamma, U', K')$,
      $Delta; Gamma tack.r_v "algPass"_r^m \{ f_i = v_i \} : "algPass"_r^m (Sigma, "id") tack.l (U', K', 0)$,
      label: "v-alg-pass")

#rule($forall q_D in Q_D. thin Delta; "shift"_R(Gamma), k : ("cont"_0^"Lin"(G, q_D, "shift"_R B_"ret"), "Lin", emptyset), y : ("Payload"_"in"(q_D), m_y, emptyset) tack.r h_(q_D) : "shift"_R B_"ret" tack.l (U_(q_D), K_(q_D), B_(q_D), C_(q_D)) \ (q_D in Q_D^"res" ==> C_(q_D,"may") = emptyset) quad "Check"(k, "Lin", U_(q_D), K_(q_D)) \ (U_"Dual", K_"Dual", B_"Dual") = "combineDual"(G, m_0, \{(U_(q_D), K_(q_D), B_(q_D)) without \{k, y\}\}) \ (U', K', 0) = "closeUsage"(r, m_0, U_"Dual", K_"Dual", B_"Dual") quad "WfAt"(r, B_"ret") quad "CapturesWf"(r, Gamma, U', K')$,
      $Delta; Gamma tack.r_v "algAct"_r^(m_0) (G, B_"ret") \{ "on" q_D (k, y) => h_(q_D) \} : "algAct"_r^(m_0) (G, B_"ret", "id") tack.l (U', K', 0)$,
      label: "v-alg-act")

== Expression Typing ($Delta; Gamma tack.r e : A tack.l (U, K, B, C)$)

=== Applications, `let`-Regions, Pattern Elims, and `fix`

#rule($Delta; Gamma tack.r_v v_1 : A ->_r^m B tack.l Omega_1 quad Delta; Gamma tack.r_v v_2 : A tack.l Omega_2 quad u_1 <=_U "upper"(m)$,
      $Delta; Gamma tack.r v_1 thin v_2 : B tack.l (Omega_1 ; Omega_2)$,
      label: "t-app")

#rule($Delta; Gamma tack.r_v v : forall_r^m (rho <=_F "bound"). thin A tack.l Omega_u quad Delta tack.rr r_"arg" <=_F "bound" quad u_1 <=_U "upper"(m)$,
      $Delta; Gamma tack.r v thin [r_"arg"] : A[rho := r_"arg"] tack.l Omega_u$,
      label: "t-rapp")

#rule($Delta; Gamma tack.r_v v : forall (a :: kappa). thin A tack.l Omega_u quad Delta tack.rr B :: kappa$,
      $Delta; Gamma tack.r v thin [B] : A[a := B] tack.l Omega_u$,
      label: "t-tapp")

#rule($Delta; Gamma tack.r_v v : forall (m_1 sqsubseteq m_2). thin A tack.l Omega_u quad Delta tack.rr m_1 sqsubseteq m_2$,
      $Delta; Gamma tack.r v thin [m] : A[m_1 := m] tack.l Omega_u$,
      label: "t-mapp")

#rule($Delta; Gamma tack.r_v v : forall (alpha <= Sigma). thin A tack.l Omega_u quad Delta tack.rr A_"alg" <= Sigma$,
      $Delta; Gamma tack.r v thin [A_"alg"] : A[alpha := A_"alg"] tack.l Omega_u$,
      label: "t-sigapp")

#rule($Delta; Gamma tack.r e_1 : A tack.l Omega_1 quad Delta tack.rr A :: "Type" quad m_x = "tyMod"(A) \ Delta; "shift"_R(Gamma), x : ("shift"_R(A), m_x, emptyset) tack.r e_2 : B_"body" tack.l (U_2, K_2, B_2, C_2) \ "Check"(x, m_x, U_2, K_2) quad "StrengthenTy"(B_"body", B) \ Omega_2' = "shiftUsage"(U_2 without x, K_2 without x, B_2 without x, C_2)$,
      $Delta; Gamma tack.r "let" thin x = e_1 "in" e_2 : B tack.l (Omega_1 ; Omega_2')$,
      label: "t-let")

Notice how `"t-let"` unifies sequential binding and region allocation in a single rule: evaluating $e_1$ first runs in the outer frame, while $e_2$ enters region `0` (`shift_R`) and verifies `"StrengthenTy"` and `"shiftUsage"` on exit (popping cut index `0` cleanly via `shiftCut`).

#rule($Delta; Gamma tack.r_v v : A_1 times A_2 tack.l Omega_1 quad m_i = "tyMod"(A_i) \ Delta; Gamma, x_1 : (A_1, m_1, emptyset), x_2 : (A_2, m_2, emptyset) tack.r e : B tack.l (U_2, K_2, B_2, C_2) \ "Check"(x_1, m_1, U_2, K_2) quad "Check"(x_2, m_2, U_2, K_2)$,
      $Delta; Gamma tack.r "split"(v, x_1, x_2 => e) : B tack.l (Omega_1 ; (U_2 without \{x_1, x_2\}, K_2 without \{x_1, x_2\}, B_2 without \{x_1, x_2\}, C_2))$,
      label: "t-split")

#rule($Delta; Gamma tack.r_v v : A_1 + A_2 tack.l Omega_v quad m_i = "tyMod"(A_i) \ Delta; Gamma, x_i : (A_i, m_i, emptyset) tack.r e_i : B tack.l (U_i, K_i, B_i, C_i) quad "Check"(x_i, m_i, U_i, K_i) quad (i in \{1, 2\})$,
      $Delta; Gamma tack.r "case"(v, x_1 => e_1, x_2 => e_2) : B tack.l (Omega_v ; ((Omega_1 without x_1) union.sq (Omega_2 without x_2)))$,
      label: "t-case")

#rule($Delta; Gamma tack.r_v v : mu a. thin A tack.l Omega_1 quad A' = A[a := mu a. thin A] quad m_x = "tyMod"(A') \ Delta; Gamma, x : (A', m_x, emptyset) tack.r e : B tack.l Omega_2 quad "Check"(x, m_x, U_2, K_2)$,
      $Delta; Gamma tack.r "unroll"(v, x => e) : B tack.l (Omega_1 ; (Omega_2 without x))$,
      label: "t-unroll")

#rule($Delta; Gamma tack.r_v v : A ->_r^"Any" A tack.l Omega_u quad "CapturesWf"(r, Gamma, U, K)$,
      $Delta; Gamma tack.r "fix" thin f. thin v : A tack.l ("Any" dot U, u_omega dot K, 0, (emptyset, emptyset))$,
      label: "t-fix")

In `"t-fix"`, scaling the captured context of $v = lambda_r^"Any" f. thin e$ by `"Any"` ($l_0, u_omega$) keeps capture checking uniform with unrestricted closures when `fix` encodes `named let` / `letrec` join blocks (enforced non-first-class and tail-call only at elaboration time), while any local `borrow_0` resolved inside $e$ has already moved out of `B` into `f` or expired inside inner `let`s (and `"v-lam"` enforces $C_"may" = emptyset$, so no body can cut an enclosing caller region).

#rule($Delta; Gamma tack.r_v v : bot tack.l (U, K, B)$,
      $Delta; Gamma tack.r "absurd" thin v : A tack.l ("vac"(U), K, B, (emptyset, NN))$,
      label: "t-absurd")

=== Borrowing, Explicit Region Cutting (`end-reg`), and Store Operations

#rule($x_i : (A_i, m_i, L_i) in Gamma quad u_"ref" = "upper"(m_"ref") quad u_"ref" <=_U "upper"("effMod"(m_i, L_i)) \ Gamma' = "shift"_R(Gamma[x_i |-> (A_i, m_i, L_i)]), p : ("ref"_0^(m_"ref") ("shift"_R A_i), m_"ref", emptyset) \ "in" Gamma' "with" x_i "extending" L_i "to" ("shift"_R(L_i) union \{(0, u_"ref")\}) \ Delta; Gamma' tack.r e : B_"body" tack.l (U, K, B_"b", C) \ "Check"(p, m_"ref", U, K) quad "StrengthenTy"(B_"body", B) \ (U', K', B', C') = "shiftUsage"(U without p, K without p, B_"b" without p, C) \ B'' = B'[x_i |-> B'(x_i) union.sq_U u_"ref"]$,
      $Delta; Gamma tack.r "borrow"_0^(m_"ref")(x_i) "as" p "in" e : B tack.l (U', K', B'', C')$,
      label: "t-borrow-local")

#rule($r > 0 quad x_i : (A_i, m_i, L_i) in Gamma quad Delta tack.rr r <=_F "regDepth"(x_i) \ u_"ref" = "upper"(m_"ref") quad u_"ref" <=_U "upper"("effMod"(m_i, L_i)) \ Delta; Gamma[x_i |-> (A_i, m_i, L_i union \{(r, u_"ref")\})], p : ("ref"_r^(m_"ref") A_i, m_"ref", emptyset) tack.r e : B tack.l (U, K, B_"b", C) \ "Check"(p, m_"ref", U, K) \ K' = cases(K without p & "if" r in C_"must", (K without p)[(x_i, r) |-> K(x_i, r) +_U u_"ref"] & "otherwise")$,
      $Delta; Gamma tack.r "borrow"_r^(m_"ref")(x_i) "as" p "in" e : B tack.l (U without p, K', B_"b" without p, C)$,
      label: "t-borrow-outer")

Define `"CutEnv"(k, Gamma)` pointwise on each binding $z : (A_z, m_z, L_z) in Gamma$ by:
- If $not "WfAt"(k + 1, A_z)$ (i.e., $A_z$ mentions any reference, continuation, or closure of depth $<= k$): set $z : (A_z, ("lower"(m_z), u_0), emptyset)$, disabling all aliases, sub-borrows, and closures tied to region $<= k$ while preserving prior obligation checks (`lower(m_z)`).
- Otherwise ($"WfAt"(k + 1, A_z)$ holds): strip released loans $L_z' := \{(r', u) in L_z mid r' > k\}$, restoring host permission unless an outer loan $> k$ remains active, and accumulate released pressure $u_"rel"(z) := sum_{(r', u) in L_z, thin r' <= k} u$.

#rule($k in NN quad "WfAt"(k + 1, B) \ Delta; "CutEnv"(k, Gamma) tack.r e : B tack.l (U, K, B_"b", C) \ B' = (z |-> B_"b"(z) union.sq_U u_"rel"(z)) \ C' = cases((emptyset, NN) & "if" B = bot, (C_"may" union \{0, dots, k\}, C_"must" union \{0, dots, k\}) & "otherwise")$,
      $Delta; Gamma tack.r "end-reg"_k(e) : B tack.l (U, K, B', C')$,
      label: "t-end-reg")

Notice `"t-end-reg"` treats shared (`Any`) and exclusive (`Aff`) borrows uniformly without per-variable `Lock` tracking: aliases `r2`, packed ADTs, and local closures referencing $<= k$ are all disabled together inside $e$, nested shared loans $> k$ remain protected via $L_z$, divergent exits ($B = bot$) escape merge restrictions ($C_"may" = emptyset$), and normal fall-throughs set $\{0, dots, k\} subset.eq C_"may"$ so sequential `;` blocks any later merge-point use of severed regions.

#rule($"lower"("tyMod"(A)) <=_L l_0 quad Delta tack.rr A :: "Type" quad Delta; Gamma tack.r_v v : A tack.l Omega_u$,
      $Delta; Gamma tack.r "ref"_r thin v : "ref"_r^"Aff" A tack.l Omega_u$,
      label: "t-new")

#rule($u_epsilon <=_U "upper"(m_"ref") quad u_omega <=_U "upper"("tyMod"(A)) quad Delta tack.rr A :: "Type" quad Delta; Gamma tack.r_v v : "ref"_r^(m_"ref") A tack.l (U, K, B)$,
      $Delta; Gamma tack.r !v : A tack.l ((l_0, u_epsilon) dot U, K, B)$,
      label: "t-get")

#rule($Delta tack.rr A :: "Type" quad Delta; Gamma tack.r_v v_1 : "ref"_r^"Aff" A tack.l Omega_1 quad Delta; Gamma tack.r_v v_2 : A tack.l Omega_2$,
      $Delta; Gamma tack.r "replace"(v_1, v_2) : A tack.l (Omega_1 ; Omega_2)$,
      label: "t-replace")

#rule($Delta tack.rr r' <=_F r quad m sqsubseteq m' quad u_1 <=_U "upper"(m) quad Delta tack.rr A :: "Unsized" \ u_"scale" = (u_epsilon "if" m' = "Any" "and" m = "Aff" "else" u_1) \ Delta; Gamma tack.r_v v : "ref"_r^m A tack.l (U, K, B)$,
      $Delta; Gamma tack.r "reborrow"_(r')^(m') thin v : "ref"_(r')^(m') A tack.l ((l_0, u_"scale") dot U, (r' |-> K(r)), B)$,
      label: "t-reborrow")

#rule($Delta tack.rr r' <=_F r_1 quad Delta tack.rr r' <=_F r_2 quad u_1 <=_U "upper"(m_1) quad u_1 <=_U "upper"(m_2) \ m_"eff" = (l_0, "upper"(m_1) union.sq_U "upper"(m_2)) quad m_"eff" sqsubseteq m' quad Delta tack.rr A :: "Unsized" \ u_"scale" = (u_epsilon "if" m' = "Any" "and" m_1 = "Aff" "else" u_1) \ Delta; Gamma tack.r_v v : "ref"_(r_1)^(m_1) ("ref"_(r_2)^(m_2) A) tack.l (U, K, B)$,
      $Delta; Gamma tack.r "reborrow-nested"_(r')^(m') thin v : "ref"_(r')^(m') A tack.l ((l_0, u_"scale") dot U, (r' |-> K(r_1) +_U K(r_2)), B)$,
      label: "t-reborrow-nested")

#rule($Delta; Gamma tack.r_v v : "ref"_r^m thin A_"alg" tack.l Omega_u quad Delta tack.rr A_"alg" <= (Sigma, B_"ret") quad Delta tack.rr A_"alg" :: "Type"$,
      $Delta; Gamma tack.r "to-dyn"_Sigma(v) : "ref"_r^m thin "dyn"(Sigma, B_"ret") tack.l Omega_u$,
      label: "t-to-dyn")

#rule($Delta; Gamma tack.r_v v : "ref"_r^m (A_1 times A_2) tack.l Omega_u$,
      $Delta; Gamma tack.r "proj-ref"_i(v) : "ref"_r^m A_i tack.l Omega_u$,
      label: "t-proj-ref")

#rule($Delta; Gamma tack.r_v v : "ref"_r^m (A_1 times A_2) tack.l Omega_1 \ Delta; Gamma, r_1 : ("ref"_r^m A_1, m, emptyset), r_2 : ("ref"_r^m A_2, m, emptyset) tack.r e : B tack.l Omega_2 quad "Check"(r_i, m, U_2, K_2)$,
      $Delta; Gamma tack.r "split-ref"(v, r_1, r_2 => e) : B tack.l (Omega_1 ; (Omega_2 without \{r_1, r_2\}))$,
      label: "t-split-ref")

#rule($Delta; Gamma tack.r_v v : "ref"_r^m (A_1 + A_2) tack.l Omega_v \ Delta; Gamma, r_i : ("ref"_r^m A_i, m, emptyset) tack.r e_i : B tack.l Omega_i quad "Check"(r_i, m, U_i, K_i) quad (i in \{1, 2\})$,
      $Delta; Gamma tack.r "case-ref"(v, r_1 => e_1, r_2 => e_2) : B tack.l (Omega_v ; ((Omega_1 without r_1) union.sq (Omega_2 without r_2)))$,
      label: "t-case-ref")

=== Unified Algebra Scoping (`with-alg`), Guard, and Bipartite Control

#rule($Delta; Gamma tack.r_v v_c : "Guard" thin C tack.l Omega_1 quad Delta; Gamma tack.r e : B tack.l Omega_2$,
      $Delta; Gamma tack.r "guard"(v_c, e) : B tack.l (Omega_1 ; Omega_2)$,
      label: "t-guard")

#rule($Delta; Gamma tack.r_v v_"alg" : A_"alg" tack.l Omega_f quad "RowEntry"(A_"alg", B_"ret") = (Sigma, G, m_0, r_"alg") \ Delta tack.rr r <=_F r_"alg" quad (G = "passive" ==> Delta, rho_"inner"; Gamma, d_ell : (A_"alg", m_0, emptyset) tack.r e : B_"ret" tack.l (U_e, K_e, B_e, C_e) \ quad and "Check"(d_ell, m_0, U_e, K_e) and Omega_"ret" = (U_e, K_e, B_e, C_e) without d_ell) \ (G != "passive" ==> u_1 <=_U "upper"(m_0) and Delta, rho_"inner"; "shift"_R(Gamma), k_0 : ("cont"_0^(m_0)(G, q_0), m_0, emptyset) tack.r e : B_"body" tack.l Omega_b \ quad and "Check"(k_0, m_0, U_b, K_b) and "StrengthenTy"(B_"body", B_"ret") and Omega_"ret" = "shiftUsage"(Omega_b without k_0)) \ rho_"inner" = chevron.l ell |-> (A_"alg", "active") mid rho[ell |-> "Dep"] chevron.r$,
      $Delta; Gamma tack.r "with-alg"_r(v_"alg") "in" e : B_"ret" tack.l (Omega_f ; Omega_"ret")$,
      label: "t-with-alg-val")

Here `"RowEntry"(A_"alg", B_"ret")` extracts `(Sigma, G, m_0, r_alg)` uniformly across concrete singleton algebra types (`"algPass"`, `"algAct"_r^m`), answer-polymorphic `forall a` instances, and dynamic fat pointers `"ref"_r^m thin "dyn"(Sigma, B_"ret")` (where `m_0 = m`). For passive `with-alg` (`G = "passive"`), binding the dictionary variable $d_ell : (A_"alg", m_0, emptyset)$ directly in $Gamma$ (so each passive operation lookup on $ell$ incurs `v-var(d_ℓ)`) ensures that closures $lambda_r^m$ created inside $e$ cannot escape past $r_"alg"$ or multiply-invoke `Aff` passive algebras past `"closeUsage"` / `"CapturesWf"`, while inline prompt-sharing handlers (`e_alg`, including `named let`) use `"t-with-alg-pass"` and `"t-with-alg-act"` below.

#rule($"passive": e_"alg" = "algPass" \{ f_i = v_i \} quad (U_f, K_f, B_f) = sum_i Omega_(v_i) \ A_"alg" = "algPass"_r^(m_0)(Sigma, "id") quad (U_c, K_c, 0) = "closeUsage"(r, m_0, U_f, K_f, B_f) quad "CapturesWf"(r, Gamma, U_c, K_c) \ Delta, rho_"inner" = chevron.l ell |-> (A_"alg", "active") mid rho[ell |-> "Dep"] chevron.r; Gamma, d_ell : (A_"alg", m_0, emptyset) tack.r e : B tack.l (U_e, K_e, B_e, C_e) \ "Check"(d_ell, m_0, U_e, K_e)$,
      $Delta; Gamma tack.r "with-alg"_r(e_"alg") "in" e : B tack.l ((U_c, K_c, 0, (emptyset, emptyset)) ; ((U_e, K_e, B_e, C_e) without d_ell))$,
      label: "t-with-alg-pass")

#rule($"active": e_"alg" = "algAct"^(m_0, "Lin") (k_0 : G "at" q_0) \{ "on" q_D (k, y) => h_(q_D) \} \ "shift"_R(Gamma), k_0 : ("cont"_0^(m_0)(G, q_0), m_0, emptyset) tack.r e : B_"body" tack.l Omega_b quad Omega_b = (U_b, K_b, B_b, C_b) \ forall q_D in Q_D. thin "shift"_R(Gamma), k : ("cont"_r^"Lin"(G, q_D, "shift"_R B_"ret"), "Lin", emptyset), y : ("Payload"_"in"(q_D), m_y, emptyset) tack.r h_(q_D) : "shift"_R B_"ret" tack.l Omega_(q_D) \ Omega_(q_D) = (U_(q_D), K_(q_D), B_(q_D), C_(q_D)) quad (q_D in Q_D^"res" ==> C_(q_D,"may") = emptyset) \ "Check"(k_0, m_0, U_b, K_b) quad "Check"(k, "Lin", U_(q_D), K_(q_D)) quad "StrengthenTy"(B_"body", B_"ret") \ (U_"Dual", K_"Dual", B_"Dual") = "combineDual"(G, m_0, \{(U_(q_D), K_(q_D), B_(q_D)) without \{k, y\}\}) \ "if" r > 0 "then" "CapturesWf"(r, Gamma, (U_b without k_0) + U_"Dual", (K_b without k_0) + K_"Dual") \ forall q_D in Q_D^"res", thin z in "dom"(Gamma). thin B_b(z) != u_0 ==> ("upper"(U_(q_D)(z)) +_U "Kflat"(K_(q_D))(z) +_U B_(q_D)(z) +_U B_b(z)) <=_U "upper"(m_z) \ (U', K', B', C') = "shiftUsage"("combineSession"(G, m_0, B_"body", Omega_b without k_0, \{Omega_(q_D) without \{k, y\}\}))$,
      $Delta; Gamma tack.r "with-alg"_r(e_"alg") "in" e : B_"ret" tack.l (U', K', B', C')$,
      label: "t-with-alg-act")

In `"t-with-alg-act"`, `"combineDual"` and `"combineSession"` unify Primal and Dual usages symmetrically at the `with-alg` exit confluence ($B_"ret"$). Partition $Q_D$ into forward-resuming clauses $Q_D^"res"$ and aborting clauses $Q_D^"fin"$ that exit directly to $Q_(D,"fin")$ ($B_"ret"$) without resuming Primal:
- *Upper bounds & captures*: Dual nodes $q_D$ on any cycle reachable from $q_0$ or under $m_0 = "Any"$ scale $(U_(q_D), K_(q_D))$ by `"Any"` ($l_0, u_omega$); acyclic nodes combine with $+_U$ along reachable sequences and $union.sq_U$ across mutually unreachable branches, yielding $(U_"Dual", K_"Dual", B_"Dual")$ (checked together with $(U_b, K_b)$ by `"CapturesWf"` whenever $r > 0$). Across `with-alg`, upper permissions compose as $u_"b" +_U u_"Dual"$ (or $union.sq_U$ across mutually exclusive inline `call/sig` vs $Q_D^"fin"$ branches when no opaque intermediate call separates them).
- *Symmetric exit confluence for lower bounds & cuts*: Let the exiting outcomes of `with-alg` be Primal's normal exit (whenever $B_"body" != bot$, contributing lower bound $"lower"(U_b)$ and cut $C_b$, plus $l_1$ from any $Q_D^"res"$ node post-dominating all non-trivial paths when $m_0 = "Lin"$) together with every aborting Dual clause $q_D in Q_D^"fin"$ (which unwinds an arbitrary prefix of $e$ and therefore contributes lower bound $"lower"(U_(q_D))$ alone and cut $(C_(b,"may") union C_(q_D,"may"), C_(q_D,"must"))$). Joining all exiting outcomes via $union.sq$ ensures $l_1$ holds iff *every* reaching exit consumes $z$, while letting $Q_D^"fin"$ handlers use `end-reg` symmetrically with $e$ (keeping $C_"may" = emptyset$ only on $Q_D^"res"$).
- Furthermore, for every forward-resuming Dual state $q_D in Q_D^"res"$ (excluding aborting $Q_D^"fin"$ handlers), the $B_b(z) != u_0$ guard blocks handlers from moving or mutating a binding actively borrowed via `borrow_0` in the suspended Primal slice.

#rule($alpha in Sigma_"act"(q_P) quad q_D = delta(q_P, alpha) quad B_"call" = "ExitTy"(q_P, alpha) \ Delta; Gamma tack.r_v v_k : "cont"_r^(m_P)(G, q_P) tack.l Omega_1 quad u_1 <=_U "upper"(m_P) \ Delta; Gamma tack.r_v v : "Payload"(q_P, alpha) tack.l Omega_2 \ forall beta in Sigma_"act"(q_D): \ quad "if" delta(q_D, beta) = q_P' in Q_P "then" Delta; Gamma, y : ("Payload"(q_D, beta), m_y, emptyset), k' : ("cont"_r^(m_P')(G, q_P'), m_P', emptyset) tack.r e_beta : B_"call" tack.l Omega_beta \ quad "if" delta(q_D, beta) = q_"fin" in Q_(P,"fin") "then" Delta; Gamma, y : ("Payload"(q_D, beta), m_y, emptyset) tack.r e_"fin" : B_"call" tack.l Omega_beta \ Omega_"br" = scripts(union.sq)_(beta in Sigma_"act"(q_D)) (Omega_beta without \{y, k'\})$,
      $Delta; Gamma tack.r "call/sig"(v_k, alpha, v) \{ beta(y, k') => e_beta mid q_(P,"fin")(y) => e_"fin" \} : B_"call" tack.l (Omega_1 ; Omega_2 ; Omega_"br")$,
      label: "t-call-sig")

#rule($beta in Sigma_"act"(q_D) quad Delta; Gamma tack.r_v v_k : "cont"_r^"Lin"(G, q_D, B_"ret") tack.l (U_1, K_1, B_1) \ Delta; Gamma tack.r_v v : "Payload"(q_D, beta) tack.l (U_2, K_2, B_2) \ R = cases(1 & "if" beta = "drop", B_"ret" & "otherwise")$,
      $Delta; Gamma tack.r "resume"(v_k, beta, v) : R tack.l (U_1 + U_2, K_1 + K_2, B_1 union.sq_U B_2, (emptyset, emptyset))$,
      label: "t-resume")

Notice `"t-resume"` returns $B_"ret"$ on forward resumptions (preventing escaping `"cont"_r` handles from bypassing `B_"ret"` via `bot`/`absurd`) and `1` on `"drop"` cleanup bridges (returning control cleanly to Dual's $q_(D,"drop-ret")$ cleanup state). Meanwhile `"t-call-sig"` checks branches against `B_"call" = ExitTy(q_P, alpha)`, partitioning Primal terminal return types cleanly per starting call edge (including `"drop"` bridges when $alpha = "drop"$).

= Type Erasure and CEK Abstract Machine

Type erasure $| - |$ strips modalities, regions, bounded quantifiers, `"reborrow"`, `"to-dyn"`, and `"end-reg"_k` (`|"end-reg"_k(e)| = |e|`), preserving dynamic region markers `let_reg x = e_1 in e_2` / `bor x in e`, delimiter prompts, and fat pointers `(ell, "vtable")` for `"dyn"`.

== Machine State & Key Transitions

Configurations are tuples $chevron.l e, F, S_"store", D chevron.r$:
- Frame stack $F$: `LetF(i, x, e_2) :: F`, `BorF(i, p, e) :: F`, `Prompt(p, G, q_P, H) :: F`, plus evaluation frames `AppF(v_2)` / `CaseF(...)` if sub-expressions evaluate to values.
- Region store $S_"store"$ maps region IDs $i in NN$ to `Active(cells)` / `Freed` and continuation cells `cLin(used?, slice, dropCln)`.

$
chevron.l "let" thin x = v "in" e_2, F, S, D chevron.r &arrow.r chevron.l e_2[x := v], "LetMark"(i_"fresh") :: F, S[i_"fresh" |-> "Active"(emptyset)], D chevron.r \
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
2. *`let`-Region, Closure Borrow & Early Cut Soundness*: `"StrengthenTy"` prevents references, prompt entries, downward continuations, and $r = 0$ closures from outliving any `let` or `borrow_0` frame; `"closeUsage"` folds synchronous borrows $B$ into closure captures $K'$ so delayed `lambda`/`fix` bodies cannot smuggle borrows past moves or concurrent mutations; ordered `;` rejects `move ; borrow` and post-merge access to cut regions $C_"may"$; `"t-end-reg"` releases shared and exclusive loans uniformally by lexical depth ($L_z$) across aliases and closures without `Lock` heuristics, while $C_"may"(e) = emptyset$ prevents closures or resuming handlers from secretly cutting outer caller scopes.
3. *Join-Point Basic Blocks & `named let` / `letrec` Expressiveness*: `"fix"` shares `"Any"` capture checking cleanly without second-class loop privileges in Core, while `with-alg_0` + `bot`-returning `fix` witnesses full multi-exit `named let` and tail-only `letrec` expressiveness (pure CFG basic blocks with `let`-generalization and non-unified exit types).
4. *Symmetric Unprivileged `#:drop` & Partitioned Protocol Termination*: Both Primal `cont_P` teardown and Dual `cont_D` teardown lower to ordinary `eff` bridges over standard stack frames (`"reentered"`-free and `"leaked"`-free), with Dual exits unified at $B_"ret"$ and Primal exits partitioned per call edge $(q_P, alpha)$.
5. *Decidable Constraint Checking*: All generic constraints resolve deterministically without backtracking ($O(1)$ modalities and region depth bounds, $O(|rho|)$ sorted row matching, $O(n alpha(n))$ signature sharing).
