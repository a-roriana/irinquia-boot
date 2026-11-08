// irinquia, formal language.
//
// Build: typst compile --font-path <fonts> docs/formal.typ formal.pdf

#set document(title: "irinquia, formal language")

#let sqsubseteq = math.subset.eq.sq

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

`irinquia` is a core typed calculus combining:
1. *Substructural Modality Contract Lattice*: Variable usage, concrete type obligations, and reference aliasing/mutability are governed by two-dimensional modalities $m = (l, u) in "Lower" times "Upper"$ over the extended upper-bound semiring $\{u_0 < u_epsilon < u_1 < u_omega\}$, enforcing linear, affine, relevant, shared-borrow, and unrestricted contracts.
2. *Lexical Region Isolation & Bounded Region Quantification*: References $"ref"_r^m thin A$ and function closures $A ->_r^m B$ are scoped to lexical regions $r in NN$. Inductive type strengthening ($"StrengthenTy"$) statically prevents local resources from escaping on region deallocation. Explicit bounded region quantification $forall (rho <=_F "bound"). A$ enables generic lifetime parameterization bounded by outer lifetimes or top static region $"topReg"$.
3. *Delimited Effect Handlers & Bipartite Session Protocols*: Handlers install prompt delimiters governing alternating turn-based dialogue games between Body states $Q_B$ and Handler states $Q_H$ on a bipartite DFA $G = (Q_B, Q_H, q_0, Sigma_"act", delta, Omega)$. Captured stack slices form single-shot non-reentrant continuations $"cont"_r^m (G, q, B)$ equipped with dual eliminators: resumption (`resume`) and in-band slice cleanup (`cleanup`), statically eliminating deadlocks and race conditions.
4. *Stratified Constraint Environment & Elimination of Ad-hoc Polymorphism*: Generic type constraints are stratified into order-theoretic bounds over posets and lattices (modality bounds $m_1 sqsubseteq m_2$, region outliving $r_1 <=_F r_2$), syntactic Rémy-flag row unification ($rho_1 equiv rho_2$), and ML-style module signatures with definitional type sharing ($Sigma "with type" alpha = tau$). Constraints are solved via $O(1)$ bitwise comparisons, scalar depth comparisons, and Union-Find equivalence classes, completely eliminating Rust/Haskell-style global Horn-clause proof search engines (Chalk/Prolog).
5. *Operational Machine Semantics*: An executable CEK-style abstract machine evaluates type-erased terms over frame stacks and a multi-region store, with explicit runtime traps for use-after-free (`dangled`) and resource leaks (`leaked`).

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
"Dep"  &:= (l_1, u_0)        quad "(deprived-linear: suspended linear obligation during active exclusive borrow)" \
"Deg"  &:= (l_1, u_epsilon) quad "(degraded-linear: suspended linear obligation during active shared borrow)" \
"Lin"  &:= (l_1, u_1)        quad "(linear: must be consumed exactly once)" \
"Rel"  &:= (l_1, u_omega)    quad "(relevant: at least once, can be duplicated)"
$

The modalities $"Dep" = (l_1, u_0)$ and $"Deg" = (l_1, u_epsilon)$ represent ephemeral effective capability contracts assigned to linear variables in context $Gamma$ during active borrow scopes: while the variable's permission is suspended by an active reference lens (`lease` or `view`), its linear consumption obligation ($l_1$) remains pending and strictly enforced.

== Algebraic Operations

1. *Sequential Accumulation* ($m_1 + m_2$):
   $ (l_1, u_1) + (l_2, u_2) := (l_1 +_L l_2, u_1 +_U u_2) $
   where $l_0 +_L l_0 = l_0$, otherwise $l_1$; and $u_0 +_U u = u$, $u +_U u_0 = u$, $u_epsilon +_U u_epsilon = u_epsilon$ (idempotent shared read), and $u_1 +_U u_2 = u_omega$ for all other non-zero pairs (in particular, $u_epsilon +_U u_1 = u_omega$, so concurrent shared borrow and mutation conflict).

2. *Closure & Borrow Scaling* ($u dot m$):
   Scaling captured or borrowed variables by an upper permission $u in "Upper"$:
   $ u dot (l, u') := (u dot_L l, u dot_U u') $
   where $u_0 dot_L l = l_0$, $u_epsilon dot_L l = l_0$ (a shared borrow inspects without consuming linear obligation), $u dot_L l_0 = l_0$, and $u dot_L l_1 = l_1$ for $u in \{u_1, u_omega\}$; for upper bounds, $u_0 dot_U u' = u_0$, $u_1 dot_U u' = u'$, $u_epsilon dot_U u' = u_epsilon$ (for $u' != u_0$), and $u_omega dot_U u_omega = u_omega$.

3. *Branching Join* ($m_1 union.sq m_2$):
   Tracking resource consumption across alternative branches (e.g. resumption vs cleanup):
   $ (l_1, u_1) union.sq (l_2, u_2) := (l_1 union.sq_L l_2, u_1 union.sq_U u_2) $
   where $l_1 union.sq_L l_1 = l_1$, otherwise $l_0$ (obligations must be satisfied on *every* branch); and $u$ takes the least upper bound in the total order $u_0 < u_epsilon < u_1 < u_omega$.

4. *Contract Meet* ($m_1 inter.sq m_2$):
   The strictest contract (greatest obligation, least permission):
   $ (l_1, u_1) inter.sq (l_2, u_2) := (l_1 inter.sq_L l_2, u_1 inter.sq_U u_2) $
   where $l_1 inter.sq_L l = l_1$, $l_0 inter.sq_L l_0 = l_0$; and $u_1 inter.sq_U u_2$ takes the greatest lower bound in $u_0 < u_epsilon < u_1 < u_omega$.

5. *Inductive Contract Satisfaction Preorder* ($m_1 sqsubseteq m_2$):
   Actual usage $m_1 = (l_1, u_1)$ satisfies declared contract $m_2 = (l_2, u_2)$ if and only if there is inductive evidence that it fulfills at least the declared obligation and does not exceed declared permissions:
   $ (l_1, u_1) sqsubseteq (l_2, u_2) <==> (l_2 <=_L l_1) times (u_1 <=_U u_2) $
   In particular, $"Bor" sqsubseteq "Aff"$ ($u_epsilon <=_U u_1$) and $"Aff" sqsubseteq "Any"$ ($u_1 <=_U u_omega$), whereas $"Any" sqsubseteq "Aff"$ is uninhabited ($u_omega <=.not_U u_1$).

== Duality of Modalities on Values vs. References

The modality lattice serves dual roles on values/closures versus references:
- On *values and closures* ($v : A$, $A ->_r^m B$), $m = (l, u)$ represents an algebraic *consumption demand*:
  - Lower bound $l in {l_0, l_1}$ is an *obligation* (the environment must consume the resource at least $l$ times).
  - Upper bound $u in {u_0, u_epsilon, u_1, u_omega}$ is a *permission* (the environment may access the resource at most $u$ times).
- On *references* ($"ref"_r^m thin A$), a reference is a coalgebraic *temporal access lens / observer*:
  - The reference *handle* itself has intrinsic lower obligation $l_0$ (it is droppable at will without cleanup, because the referent remains housed in the host cell).
  - Upper bound $m$ specifies the aliasing and state-transition protocol:
    - $"ref"_r^"Aff" thin A$: Exclusive mutable lens ($u_1$). Allows both privileged reading (`!e`) and unitary state replacement (`replace(p, v)`). Cannot be duplicated ($"Lin" + "Lin" = (l_1, u_omega) sqsubseteq.not "Aff"$).
    - $"ref"_r^"Any" thin A$: Shared read-only lens ($u_omega$). Can be freely aliased and duplicated; allows privileged reading (`!e`) but forbids mutation/replacement.
    - Freezing an exclusive reference $"ref"_(r_"src")^"Aff" thin A$ into a shared reference $"ref"_(r_"dst")^"Any" thin A$ via `"reborrow"` checks $"Aff" sqsubseteq "Any"$ and scales the source variable's usage by $u_epsilon$ ($u_epsilon dot "Lin" = "Bor"$). By idempotence ($"Bor" + "Bor" = "Bor" sqsubseteq "Aff"$), an exclusive reference may be frozen into multiple concurrent shared references while remaining protected against concurrent mutation ($"Bor" + "Lin" = (l_1, u_omega) sqsubseteq.not "Aff"$).

=== The Privileged Dereference (`!e`) vs. Universal Replacement (`replace`)

A fundamental asymmetry governs the access operations on references:
1. *Privileged Dereference* (`!e`):
   Reading the value through a reference without consuming the reference cell is a *privileged comonoid projection* ($S -> S times A$). It duplicates the underlying value $A$ while leaving the cell intact. Therefore, dereferencing strictly requires the referent type $A$ to be copyable / duplicable:
   $ u_omega <=_U "upper"("tyMod"(A)) $
   Types carrying linear ($l_1$) or exclusive affine ($u_1$) modalities (such as unmanaged resources, linear `Box`, or active closures) *cannot* be dereferenced with `!e`.
2. *Universal State Replacement* (`replace(e_1, e_2)`):
   Mutating an exclusive reference cell is fundamentally a *unitary tensor exchange* ($S times A -> S times A$):
   $ "replace" : "ref"_r^"Aff" thin A -> A -> A $
   It transfers a new value into the cell and extracts the previous value out, maintaining exact 1-in-1-out resource conservation. Because no resource is duplicated or destroyed, `replace` requires *no droppability or copyability constraints on $A$* and works uniformly for arbitrary modalities (including strict linear resources).
3. *Derived Destructive Assignment* (`e_1 := e_2`):
   Conventional mutation (`put`) is not a primitive; it is derived as discarding the old value extracted by replacement:
   $ e_1 := e_2 quad eq.def quad (lambda \_. thin ()) thin ("replace"(e_1, e_2)) $
   Because the discarded old value is dropped, `e_1 := e_2` is well-typed if and only if the referent is droppable: $"lower"("tyMod"(A)) <=_L l_0$.

=== Variable Borrowing vs. Standalone Cell Allocation

A fundamental distinction separates variable borrowing from standalone reference allocation:
1. *Standalone Cell Allocation* (`ref_r e`):
   Evaluates an expression $e$ and allocates an owned storage cell in region $r$. Because the reference handle carries intrinsic lower obligation $l_0$ and can be dropped without warning, the referent must be droppable ($"lower"("tyMod"(A)) <=_L l_0$) to prevent memory or capability leaks upon handle deallocation.
2. *Variable Borrowing* (`view` / `lease`):
   Forms a coalgebraic lens pointing to an existing binding $x : (A, m_x)$ resident in the typing environment $Gamma$. The linear cleanup obligation ($l_1$) remains housed in the host binding on the stack and is *never* transferred to the reference. Consequently, variable borrowing imposes *no droppability restriction on $A$*:
   - *Exclusive Borrow* (`lease`): Attenuates $x$'s available permission to $u_0$. If $x$ is linear, its effective contract is suspended to $"Dep" = (l_1, u_0)$, preventing any concurrent access while the lens is active.
   - *Shared Borrow* (`view`): Attenuates $x$'s available permission to $u_epsilon$. If $x$ is linear, its effective contract is suspended to $"Deg" = (l_1, u_epsilon)$, allowing concurrent shared observations while forbidding mutation and moves.
   - *Deterministic Restoration*: The reference's lifetime is confined to the immediately enclosing application form (region $r$). By inductive type strengthening ($"StrengthenTy"$), no reference tied to region $r$ can outlive the region boundary. When region $r$ exits, the loan expires and $x$ unconditionally recovers its intrinsic contract $"tyMod"(A)$ in the outer continuation.

= Syntax

Types $A, B$ are indexed by region nesting level $r in NN$ and type variable level $n in NN$. The innermost lexical region is $0$; outer enclosing regions have indices $1, 2, dots$.

$
A, B ::= & a \
         & | thick 1 \
         & | thick bot \
         & | thick A ->_r^m B \
         & | thick forall a. thin A \
         & | thick forall (rho <=_F "bound"). thin A \
         & | thick forall (m_1 sqsubseteq m_2). thin A \
         & | thick forall (alpha <= Sigma). thin A \
         & | thick "ref"_r^m thin A \
         & | thick mu a. thin A \
         & | thick "tag"_r^m (G, q) \
         & | thick "cont"_r^m (G, q, B) \
         & | thick "tag"_r^m (A, B) \
         & | thick "cont"_r^m (A, B) \
         & | thick chevron.l ell : A mid rho chevron.r
$

The region index $r$ distinguishes *downward* (local) entities from *escaping* entities:
- $A ->_r^m B$: Function closure tied to region $r$ with usage contract $m$. When $r = 0$, the closure is downward and strictly confined to the local activation; when $r > 0$, it can escape to outer region $r - 1$.
- $forall (rho <=_F "bound"). thin A$: Bounded region quantification, parameterizing over an inner region $rho$ constrained to outlive at most $"bound"$.
- $forall (m_1 sqsubseteq m_2). thin A$: Bounded modality quantification, parameterizing over usage/obligation contracts.
- $forall (alpha <= Sigma). thin A$: Bounded signature quantification, parameterizing over structural signatures with sharing constraints.
- $"ref"_r^m thin A$: Reference cell allocated in region $r$ with aliasing/mutability modality $m$ ($"Aff"$ for mutable, $"Any"$ for shared).
- $"tag"_r^m (G, q)$: Delimited handler prompt capability in region $r$, bound to bipartite protocol $G$ at Body state $q in Q_B$.
- $"cont"_r^m (G, q, B)$: Single-shot delimited continuation tied to region $r$, suspended in Handler state $q in Q_H$ and yielding final answer $B$.
- $"tag"_r^m (A, B)$ and $"cont"_r^m (A, B)$: Canonical 2-state single-method projections of protocol tags and continuations.
- $chevron.l ell : A mid rho chevron.r$: Row-polymorphic record or variant field.

== Bipartite Protocol Graphs ($G$)

A bipartite session protocol is defined by a 6-tuple $G = (Q_B, Q_H, q_0, Sigma_"act", delta, Omega)$:
1. *Bipartite Disjoint States*: $Q_B$ is a finite set of Body states and $Q_H$ is a finite set of Handler states, with $Q_B inter Q_H = emptyset$.
2. *Initial State*: $q_0 in Q_B$ is the designated entry state for the body.
3. *State-Scoped Action Alphabets*: For each state $q in Q_B union Q_H$, $Sigma_"act"(q)$ denotes the finite set of valid outgoing action labels available in state $q$. Each action $alpha in Sigma_"act"(q)$ carries a payload type $"Payload"(q, alpha)$.
4. *Alternating Transition Function*:
   $ delta : (forall q in Q_B, alpha in Sigma_"act"(q). thin Q_H) union (forall q in Q_H, beta in Sigma_"act"(q). thin Q_B) $
   Every action performed by the Body ($alpha in Sigma_"act"(q_B)$) transitions deterministically to a Handler state $delta(q_B, alpha) in Q_H$. Conversely, every resumption performed by the Handler ($beta in Sigma_"act"(q_H)$) transitions deterministically back to a Body state $delta(q_H, beta) in Q_B$.
5. *Terminal Droppability & Cleanup Predicate*:
   $ Omega : (Q_B union Q_H) -> {"Droppable", "MustCleanup"} $
   When $Omega(q) = "MustCleanup"$, a continuation suspended at state $q$ has an intrinsic lower obligation $l_1$, requiring execution of an explicit cleanup path before deallocation. When $Omega(q) = "Droppable"$, the slice carries lower obligation $l_0$ and can be safely dropped without leak.
6. *Canonical 2-State Projection*:
   The conventional scalar delimited effect tag $"tag"_r^m (A, B)$ corresponds to the minimal bipartite graph $G_2$ with $Q_B = {q_0}$, $Q_H = {q_1}$, $Sigma_"act"(q_0) = {"op"}$, $Sigma_"act"(q_1) = {"resume"}$, $"Payload"(q_0, "op") = A$, and $"Payload"(q_1, "resume") = B$.

== Region Ordering, Top Region, and Type Well-Formedness

Regions form an inductive lifetime preorder $i <=_F j$, witnessing that region $j$ outlives (has lifetime $>=_F$) region $i$.
- *Top Region* ($"topReg"$): The outermost region $"topReg" in "Fin"(r + 1)$ represents the non-exiting static lifetime. By theorem $"topRegion-outlives"$, every region $i$ satisfies $i <=_F "topReg"$.
- *Unconstrained Quantification*: Plain region abstraction is the special case bounded by top: $forall rho. thin A quad eq.def quad forall (rho <=_F "topReg"). thin A$.
- *Type Well-Formedness*: The inductive predicate $"WfAt"(r, A)$ witnesses that every region index $r'$ occurring anywhere in $A$ satisfies $r <=_F r'$. In particular, $"WfAt"(0, A)$ holds unconditionally for all types (`wfAt-fzero`), and $"WfAt"(r, forall (rho <=_F "bound"). thin A)$ requires $r <=_F "bound"$.

== Intrinsic Modalities

Concrete types carry intrinsic modalities $"tyMod"(A)$ indicating their substructural constraints:
$
"tyMod"(A ->_r^m B) &= m \
"tyMod"("ref"_r^m thin A) &= m \
"tyMod"("tag"_r^m (G, q)) &= m \
"tyMod"("cont"_r^m (G, q, B)) &= m \
"tyMod"("tag"_r^m (A, B)) &= m \
"tyMod"("cont"_r^m (A, B)) &= m \
"tyMod"(A) &= "Any" quad "(for all other types)"
$

== Inductive Type Strengthening

When leaving lexical region $0$, the inductive relation $"StrengthenTy"(B_"body", B)$ witnesses that $B_"body"$ contains no references to the deallocated region $0$, lowering all outer region indices by $1$ ($r + 1 |-> r$):
$
"StrengthenTy"(a, a) quad "StrengthenTy"(1, 1) quad "StrengthenTy"(bot, bot) \
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"(A ->_(r+1)^m B, A' ->_r^m B')) quad
frac("StrengthenTy"(A, A'), "StrengthenTy"("ref"_(r+1)^m thin A, "ref"_r^m thin A')) \
frac("StrengthenTy"(B, B'), "StrengthenTy"("cont"_(r+1)^m (G, q, B), "cont"_r^m (G, q, B'))) quad
"StrengthenTy"("tag"_(r+1)^m (G, q), "tag"_r^m (G, q)) \
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"("cont"_(r+1)^m (A, B), "cont"_r^m (A', B'))) quad
frac("StrengthenTy"(A, A') quad "StrengthenTy"(B, B'), "StrengthenTy"("tag"_(r+1)^m (A, B), "tag"_r^m (A', B')))
$
No constructor exists for region index $0$ ($A ->_0^m B$, $"ref"_0^m thin A$, $"cont"_0^m (G, q, B)$, $"tag"_0^m (G, q)$), so local resources are statically impossible to strengthen into an outer scope.

== Terms

$
e ::= & x \
      & | thick () \
      & | thick lambda x. thin e \
      & | thick e thin e' \
      & | thick Lambda a. thin e \
      & | thick e thin A \
      & | thick Lambda (rho <=_F "bound"). thin e \
      & | thick e thin ["reg"] \
      & | thick Lambda (m_1 sqsubseteq m_2). thin e \
      & | thick e thin [m] \
      & | thick Lambda (alpha <= Sigma). thin e \
      & | thick e thin [A] \
      & | thick "ref"_r thin e \
      & | thick "borrow"_r^m thin x \
      & | thick !e \
      & | thick "replace"(e_1, e_2) \
      & | thick "reborrow"_r^m thin e \
      & | thick "region" thin e \
      & | thick "handle"_r^(m_"tg", m_k) (tg : G "at" q_0 "in" b) { "on" q_H (k, y) => h_(q_H) } \
      & | thick "handle"_r^m (tg "in" b) { (k, y) => h } \
      & | thick "perform"(tg, alpha, a) { y => e_"res" } | e_"cln" \
      & | thick "perform"(tg, a) { y => e_"res" } | e_"cln" \
      & | thick "resume"(k, beta, v) \
      & | thick "resume"(k, v) \
      & | thick "cleanup"(k) \
      & | thick "fix" thin e \
      & | thick "absurd" thin e \
      & | thick (e : A) \
      & | thick "roll" thin e \
      & | thick "unroll" thin e
$

In the bipartite handler construct $"handle"_r^(m_"tg", m_k) (tg : G "at" q_0 "in" b) { "on" q_H (k, y) => h_(q_H) }$, the modalities and region annotations are explicitly decoupled:
- $m_"tg"$: Capability modality of the prompt tag $tg$, which may be unrestricted ($u_omega$) to permit multiple effect invocations across the lifetime of the body.
- $m_k$: Modality of the captured continuation $k$, strictly bounded by $"upper"(m_k) <=_U u_1$ ($"Lin"$ or $"Aff"$) to enforce single-shot anti-reentrancy.
- $r in NN$: Scoping level of the captured continuation. When $r = 0$, $k$ is downward and confined to the current frame; when $r > 0$, $k$ is an escaping continuation targeting outer region $r - 1$.
- For each handler state $q_H in Q_H$, the handler defines a clause $(k, y) => h_(q_H)$ processing the action payload $y$ and continuation $k$.

The reborrow construct $"reborrow"_r^m thin e$ narrows the region scope of a reference or continuation to an inner/shorter target region $r <=_F r_"src"$ and degrades its modality ($m_"src" sqsubseteq m$). By representing lifetime narrowing and reference freezing explicitly as a syntactic coercion with identity erasure ($|"reborrow"_r^m thin e| = |e|$), `irinquia` avoids global structural subtyping ($A <= B$), eliminating the undecidability and unsoundness pitfalls of higher-ranked quantification combined with subtyping.

= Downward vs. Escaping Continuations and Closures

The calculus enforces a strict mathematical duality between downward and escaping control entities:

#table(
  columns: (1.5fr, 2fr, 2fr),
  align: (left, left, left),
  stroke: 0.5pt + luma(180),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Property*], [*Downward Entity ($r = 0$)*], [*Escaping Entity ($r > 0$)*],
  [Types], [$A ->_0^m B$, thin $"cont"_0^m (A, B)$], [$A ->_r^m B$, thin $"cont"_r^m (A, B)$],
  [Region Boundary], [Strictly confined ($"StrengthenTy"$ uninhabited)], [Can cross ($"StrengthenTy" : r |-> r - 1$)],
  [Local Borrows], [Allowed to borrow local $"ref"_0^m$], [Forbidden from capturing $"ref"_(< r)^m$],
  [Capture Check], [Vacuously satisfied (`cwf-fzero`)], [$"CapturesWf"(r, Gamma, U)$],
  [Execution Model], [In-place on current activation frame], [Reified first-class stack slice],
  [Use Cases], [Local control, scoped effects, RAII], [Coroutines, async/await, schedulers]
)

== Memory Safety of Escaping Continuations

In standard region calculi, reified continuations pose a notorious memory-safety risk: if a continuation outlives its creating stack frame, pointers to local variables within the captured stack slice may dangle. `irinquia` avoids this without runtime memory relocation via three structural invariants:
1. *Self-Contained Stack Slices*: The delimited stack slice $E_"slice"$ captured between `perform` and its prompt is a closed activation fragment. All intra-slice references point to frames contained entirely within $E_"slice"$ and remain valid throughout the continuation's existence.
2. *Lexical Well-Formedness (Outside-in)*: Outer frames cannot hold references pointing into inner frames, preventing the rest of the stack from dangling when an effect is performed.
3. *Capture Outlives Invariant (Inside-out)*: For an escaping continuation declared at region $r$, rule `t-handle` requires $"CapturesWf"(r, "shift"_R (Gamma), U_h)$. Any variable captured from outside the slice must outlive target region $r$, statically preventing the continuation from retaining pointers to intermediate deallocated frames.

== Symmetric Cleanup and Anti-Reentrancy

Every continuation carries a substructural contract bound by $"upper"(m) <=_U u_1$ ($"Lin"$ or $"Aff"$).
- Multi-shot reentrancy is statically prohibited, preventing mutable state race conditions and store corruption.
- If an escaping or downward continuation is discarded along an affine path, `"cleanup"(k)` evaluates the registered cleanup branch $e_"cln"$, reclaiming resources without memory or linear capability leaks.

= Stratified Constraint System & Deterministic Entailment

To guarantee predictable, ultra-fast compilation ($O(1)$ and linear-time checks) without runtime overhead, `irinquia` completely eliminates open global trait-solving, Prolog-style backtracking, and Horn-clause engines. Instead, generic type constraints are stratified into four orthogonal, syntax-directed algebraic structures:

$ Delta ::= (Delta_alpha, Delta_r, Delta_m, Delta_Sigma) $

1. *Type Variable Context ($Delta_alpha$)*: Unconstrained universal type parameters.
2. *Region Bound Context ($Delta_r$)*: Outliving relations $rho <=_F "bound"$ among lexical regions.
3. *Modality Bound Context ($Delta_m$)*: Order-theoretic inequalities $m_1 sqsubseteq m_2$ over the product lattice $"Lower" times "Upper"$.
4. *Signature Context ($Delta_Sigma$)*: Bounded signature assertions $alpha <= Sigma$ equipped with explicit type-sharing constraints ($Sigma "with type" beta = tau$).

== Entailment Relations

#table(
  columns: (1.5fr, 2fr, 1.5fr, 2fr),
  align: (left, left, left, left),
  stroke: 0.5pt + luma(180),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Category*], [*Judgement Form*], [*Complexity*], [*Decision Procedure*],
  [Modality Lattice], [$Delta tack.rr m_1 sqsubseteq m_2$], [$O(1)$], [Bitwise product-lattice comparison ($l_2 <=_L l_1 and u_1 <=_U u_2$)],
  [Region Outliving], [$Delta tack.rr r_"src" <=_F r_"dst"$], [$O(1)$], [Scalar lexical nesting depth comparison ($r_"src" >= r_"dst"$ in $NN$)],
  [Row Unification], [$Delta tack.rr rho_1 equiv rho_2$], [$O(|rho|)$], [First-order Rémy-flag term unification with absence flags],
  [Signature Sharing], [$Delta tack.rr X <= Sigma "with type" alpha = tau$], [$O(n alpha(n))$], [Disjoint-set Union-Find equivalence class normalization]
)

=== 1. Modality Lattice Entailment ($Delta tack.rr m_1 sqsubseteq m_2$)
Modality constraints verify that actual resource obligations and permissions satisfy declared contracts. Because the lattice $"Lower" times "Upper"$ forms a complete 8-element product lattice ($2 times 4 = 8$), entailment is verified in a single CPU cycle via bitwise masking:
$
(l_1, u_1) sqsubseteq (l_2, u_2) quad <==> quad (l_2 <=_L l_1) times (u_1 <=_U u_2)
$
There is no variable unification or recursive search across modality variables.

=== 2. Region Outliving Entailment ($Delta tack.rr r_"src" <=_F r_"dst"$)
Regions represent lexical stack frames. A source region $r_"src"$ outlives target region $r_"dst"$ ($r_"dst" <=_F r_"src"$) if $r_"src"$ is at an equal or shallower lexical depth than $r_"dst"$. In the formal calculus, lexical nesting levels are represented by natural numbers $r in NN$, turning outliving checks into trivial scalar integer comparisons.

=== 3. Row Equivalence and Disjointness ($Delta tack.rr rho_1 equiv rho_2$)
Record, variant, and effect rows are modeled via Rémy flag types:
$
rho ::= emptyset | chevron.l ell : Phi mid rho' chevron.r quad "where" quad Phi ::= "Present"(A) | "Absent" | phi
$
Row disjointness ($rho_1 tilde rho_2$) requires that every label $ell$ present in $rho_1$ is marked $"Absent"$ in $rho_2$. Unification between two rows $rho_1$ and $rho_2$ proceeds by deterministic first-order syntactic term matching on label names. Commutativity of labels is handled via canonical sorted order, avoiding combinatorial search or backtracking.

=== 4. Signatures, Algebras, and Type Sharing Constraints
Instead of Rust-style ad-hoc traits with open-world instance resolution, `irinquia` adopts Universal Algebra and ML-style modules:
- *Signatures ($Sigma$)*: Specifications declaring abstract sort members and typed operations:
  $ Sigma = { "type" alpha, "val" f : alpha ->_r^m alpha } $
- *Algebras ($A$)*: Concrete implementations providing models for a signature.
- *Associated Type Equations (Sharing Constraints)*:
  In signatures with associated types, constraints of the form `where Item = T` are formalized as definitional type-sharing equations ($Sigma "with type" "Item" = T$). Type checking normalizes these equations into congruence classes using a standard disjoint-set (Union-Find) algorithm:
  $ "Find"(X."Item") equiv "Find"(T) $
Because sharing equations are definitional identities rather than relational predicates, type inference never backtracks and cannot diverge.

= Inductive Typing Relation

Typing contexts assign each variable a type and a declared modality contract:
$ Gamma ::= emptyset | Gamma, x : (A, m) $

The inductive typing judgment $Gamma tack.r e : A tack.l U$ relates a context $Gamma$, term $e$, type $A$, and usage vector $U in "Mod"^k$ via explicit evidence:

#rule($x_i : (A_i, m_i) in Gamma$,
      $Gamma tack.r x_i : A_i tack.l "oneHot"(i, "Lin")$,
      label: "t-var")

#rule($$,
      $Gamma tack.r () : 1 tack.l vec(0)$,
      label: "t-unit")

#rule($m_"arg" = "tyMod"(A) inter.sq m quad Gamma, x : (A, m_"arg") tack.r e : B tack.l (u, U_"body") quad u sqsubseteq m_"arg" \ "WfAt"(r, A) quad "WfAt"(r, B) quad "CapturesWf"(r, Gamma, U_"body")$,
      $Gamma tack.r lambda x. thin e : A ->_r^m B tack.l "upper"(m) dot U_"body"$,
      label: "t-lam")

#rule($Gamma tack.r e_1 : A ->_r^m B tack.l U_1 quad Gamma tack.r e_2 : A tack.l U_2$,
      $Gamma tack.r e_1 thin e_2 : B tack.l U_1 + U_2$,
      label: "t-app")

#rule($"shift"_T (Gamma) tack.r e : B tack.l U$,
      $Gamma tack.r Lambda a. thin e : forall a. thin B tack.l U$,
      label: "t-tlam")

#rule($Gamma tack.r e : forall a. thin B tack.l U$,
      $Gamma tack.r e thin A : B[A/a] tack.l U$,
      label: "t-tapp")

#rule($"shift"_R (Gamma) tack.r e : A tack.l U$,
      $Gamma tack.r Lambda (rho <=_F "bound"). thin e : forall (rho <=_F "bound"). thin A tack.l U$,
      label: "t-rlam")

#rule($Gamma tack.r e : forall (rho <=_F "bound"). thin B tack.l U quad "reg" <=_F "bound"$,
      $Gamma tack.r e thin ["reg"] : B["reg" / rho] tack.l U$,
      label: "t-rapp")

#rule($Delta, (m_1 sqsubseteq m_2); Gamma tack.r e : A tack.l U$,
      $Delta; Gamma tack.r Lambda (m_1 sqsubseteq m_2). thin e : forall (m_1 sqsubseteq m_2). thin A tack.l U$,
      label: "t-mlam")

#rule($Delta; Gamma tack.r e : forall (m_1 sqsubseteq m_2). thin A tack.l U quad Delta tack.rr m sqsubseteq m_2$,
      $Delta; Gamma tack.r e thin [m] : A[m / m_1] tack.l U$,
      label: "t-mapp")

#rule($Delta, (alpha <= Sigma); Gamma tack.r e : A tack.l U$,
      $Delta; Gamma tack.r Lambda (alpha <= Sigma). thin e : forall (alpha <= Sigma). thin A tack.l U$,
      label: "t-siglam")

#rule($Delta; Gamma tack.r e : forall (alpha <= Sigma). thin B tack.l U quad Delta tack.rr A <= Sigma$,
      $Delta; Gamma tack.r e thin [A] : B[A / alpha] tack.l U$,
      label: "t-sigapp")

#rule($Gamma tack.r e : A tack.l U quad "WfAt"(r, A) quad "lower"("tyMod"(A)) <=_L l_0$,
      $Gamma tack.r "ref"_r thin e : "ref"_r^m thin A tack.l U$,
      label: "t-new")

#rule($x_i : (A_i, m_i) in Gamma quad u_"borrow" <=_U "upper"(m_i) quad m_"ref" = (l_0, u_"borrow") quad "WfAt"(r, A_i)$,
      $Gamma tack.r "borrow"_r^(m_"ref") thin x_i : "ref"_r^(m_"ref") thin A_i tack.l "oneHot"(i, (l_0, u_"borrow"))$,
      label: "t-borrow-var")

#v(2pt)
#text(size: 0.85em)[
  *Variable Borrowing (`view` / `lease`)*: Rule `t-borrow-var` leases an optic lens of modality $m_"ref" = (l_0, u_"borrow")$ from an existing variable $x_i in Gamma$. Unlike `t-new`, borrowing does *not* require droppability ($l_0$) of $A_i$ because the linear cleanup obligation ($l_1$) remains with the variable binding $x_i$, which is suspended to $"Dep"$ (exclusive lease) or $"Deg"$ (shared view) and restored upon exiting the enclosing application region $r$.
]

#rule($Gamma tack.r e : "ref"_r^m thin A tack.l U quad u_omega <=_U "upper"("tyMod"(A))$,
      $Gamma tack.r !e : A tack.l U$,
      label: "t-get")

#rule($Gamma tack.r e_1 : "ref"_r^m thin A tack.l U_1 quad Gamma tack.r e_2 : A tack.l U_2 \ "WfAt"(r, A) quad "upper"(m) <=_U u_1$,
      $Gamma tack.r "replace"(e_1, e_2) : A tack.l U_1 + U_2$,
      label: "t-replace")

#v(2pt)
#text(size: 0.85em)[
  *Derived Destructive Assignment*: $e_1 := e_2 quad eq.def quad (lambda \_. thin ()) thin ("replace"(e_1, e_2))$ is well-typed of type $1$ with usage $U_1 + U_2$ provided the referent is droppable ($"lower"("tyMod"(A)) <=_L l_0$).
]

#rule($Gamma tack.r e : "ref"_(r_"src")^(m_"src") thin A tack.l U quad r_"dst" <=_F r_"src" quad m_"src" sqsubseteq m_"dst"$,
      $Gamma tack.r "reborrow"_(r_"dst")^(m_"dst") thin e : "ref"_(r_"dst")^(m_"dst") thin A tack.l "scaleBorrow"(m_"dst", U)$,
      label: "t-reborrow-ref")

#rule($Gamma tack.r e : "cont"_(r_"src")^(m_"src") (A, B) tack.l U quad r_"dst" <=_F r_"src" quad m_"src" sqsubseteq m_"dst"$,
      $Gamma tack.r "reborrow"_(r_"dst")^(m_"dst") thin e : "cont"_(r_"dst")^(m_"dst") (A, B) tack.l U$,
      label: "t-reborrow-cont")

#rule($Gamma tack.r e : "cont"_(r_"src")^(m_"src") (G, q, B) tack.l U quad r_"dst" <=_F r_"src" quad m_"src" sqsubseteq m_"dst"$,
      $Gamma tack.r "reborrow"_(r_"dst")^(m_"dst") thin e : "cont"_(r_"dst")^(m_"dst") (G, q, B) tack.l U$,
      label: "t-reborrow-proto")

#rule($"shift"_R (Gamma) tack.r e : B_"body" tack.l U quad "StrengthenTy"(B_"body", B)$,
      $Gamma tack.r "region" thin e : B tack.l U$,
      label: "t-region")

#rule($"upper"(m_k) <=_U u_1 quad "WfAt"(r, A) quad "WfAt"(r, B) quad "WfAt"(r, B_"body") \ "shift"_R (Gamma), tg : ("tag"_0^(m_"tg") (A, B), m_"tg") tack.r b : B_"body" tack.l (u_"tg", U_b) quad u_"tg" sqsubseteq m_"tg" \ "shift"_R (Gamma), k : ("cont"_r^(m_k) (B, B_"body"), m_k), y : (A, "tyMod"(A)) tack.r h : B_"body" tack.l (u_k, u_y, U_h) \ u_k sqsubseteq m_k quad u_y sqsubseteq "tyMod"(A) quad "CapturesWf"(r, "shift"_R (Gamma), U_h) quad "StrengthenTy"(B_"body", B_"ret")$,
      $Gamma tack.r "handle"_r^(m_"tg", m_k) (tg "in" b) { (k, y) => h } : B_"ret" tack.l "combineH"(U_b, U_h)$,
      label: "t-handle")

#rule($"upper"(m_k) <=_U u_1 quad "WfAt"(r, B_"body") quad "StrengthenTy"(B_"body", B_"ret") \ "shift"_R (Gamma), tg : ("tag"_0^(m_"tg") (G, q_0), m_"tg") tack.r b : B_"body" tack.l (u_"tg", U_b) quad u_"tg" sqsubseteq m_"tg" \ (forall q_H in Q_H : "shift"_R (Gamma), k : ("cont"_r^(m_k) (G, q_H, B_"body"), m_k), y : (T_(q_H), "tyMod"(T_(q_H))) tack.r h_(q_H) : B_"body" tack.l (u_(k, q_H), u_(y, q_H), U_(h, q_H)) \ quad u_(k, q_H) sqsubseteq m_k quad u_(y, q_H) sqsubseteq "tyMod"(T_(q_H)) quad "CapturesWf"(r, "shift"_R (Gamma), U_(h, q_H)))$,
      $Gamma tack.r "handle"_r^(m_"tg", m_k) (tg : G "at" q_0 "in" b) { "on" q_H (k, y) => h_(q_H) } : B_"ret" tack.l "combineH"(U_b, union.sq_(q_H) U_(h, q_H))$,
      label: "t-handle-proto")

#rule($Gamma tack.r tg : "tag"_0^m (A, B) tack.l U_"tg" quad Gamma tack.r a : A tack.l U_a \ Gamma, y : (B, "tyMod"(B)) tack.r e_"res" : T_"res" tack.l (u_y, U_"res") quad u_y sqsubseteq "tyMod"(B) \ Gamma tack.r e_"cln" : 1 tack.l U_"cln"$,
      $Gamma tack.r "perform"(tg, a) { y => e_"res" } | e_"cln" : T_"res" tack.l U_"tg" + U_a + (U_"res" union.sq U_"cln")$,
      label: "t-perform")

#rule($Gamma tack.r tg : "tag"_0^(m_"tg") (G, q_B) tack.l U_"tg" quad alpha in Sigma_"act"(q_B) quad delta(q_B, alpha) = q_H \ Gamma tack.r a : "Payload"(q_B, alpha) tack.l U_a \ (forall beta in Sigma_"act"(q_H) : Gamma, y : ("Payload"(q_H, beta), "tyMod"("Payload"(q_H, beta))) tack.r e_("res", beta) : T_"res" tack.l (u_(y, beta), U_("res", beta))) \ Gamma tack.r e_"cln" : 1 tack.l U_"cln"$,
      $Gamma tack.r "perform"(tg, alpha, a) { beta(y) => e_("res", beta) } | e_"cln" : T_"res" tack.l U_"tg" + U_a + ((union.sq_beta U_("res", beta)) union.sq U_"cln")$,
      label: "t-perform-proto")

#rule($Gamma tack.r k : "cont"_r^m (A, B) tack.l U_k quad Gamma tack.r v : A tack.l U_v$,
      $Gamma tack.r "resume"(k, v) : B tack.l U_k + U_v$,
      label: "t-resume")

#rule($Gamma tack.r k : "cont"_r^(m_k) (G, q_H, B) tack.l U_k quad beta in Sigma_"act"(q_H) quad delta(q_H, beta) = q_B' \ Gamma tack.r v : "Payload"(q_H, beta) tack.l U_v$,
      $Gamma tack.r "resume"(k, beta, v) : B tack.l U_k + U_v$,
      label: "t-resume-proto")

#rule($Gamma tack.r k : "cont"_r^m (A, B) tack.l U_k$,
      $Gamma tack.r "cleanup"(k) : 1 tack.l U_k$,
      label: "t-cleanup")

#rule($Gamma tack.r k : "cont"_r^(m_k) (G, q_H, B) tack.l U_k$,
      $Gamma tack.r "cleanup"(k) : 1 tack.l U_k$,
      label: "t-cleanup-proto")

#rule($Gamma tack.r e : A ->_0^"Any" A tack.l U$,
      $Gamma tack.r "fix" thin e : A tack.l U$,
      label: "t-fix")

#rule($Gamma tack.r e : bot tack.l U$,
      $Gamma tack.r "absurd" thin e : A tack.l U$,
      label: "t-abort")

#rule($Gamma tack.r e : A tack.l U$,
      $Gamma tack.r (e : A) : A tack.l U$,
      label: "t-ann")

#rule($Gamma tack.r e : A[mu a. thin A / a] tack.l U$,
      $Gamma tack.r "roll" thin e : mu a. thin A tack.l U$,
      label: "t-roll")

#rule($Gamma tack.r e : mu a. thin A tack.l U$,
      $Gamma tack.r "unroll" thin e : A[mu a. thin A / a] tack.l U$,
      label: "t-unroll")

where $"scaleBorrow"((l, u_omega), U) = u_epsilon dot U$ and $"scaleBorrow"(m, U) = U$ for $"upper"(m) != u_omega$.

= Runtime Abstract Machine

Execution proceeds on type-erased terms via a small-step CEK machine.

== Type Erasure

Erasure $|e|$ removes all static types, type abstractions/applications, and annotations:
$
|x| &= x quad & |()| &= () quad & |lambda x. thin e| &= lambda x. thin |e| \
|e thin e'| &= |e| thin |e'| quad & |Lambda a. thin e| &= |e| quad & |e thin A| &= |e| \
|Lambda (rho <=_F "bound"). thin e| &= |e| quad & |e thin ["reg"]| &= |e| quad & |"reborrow"_r^m thin e| &= |e| \
|Lambda (m_1 sqsubseteq m_2). thin e| &= |e| quad & |e thin [m]| &= |e| quad & |Lambda (alpha <= Sigma). thin e| &= |e| \
|e thin [A]| &= |e| quad & |"ref"_r thin e| &= "new"_("regId"(r)) thin |e| quad & |"borrow"_r^m thin x| &= "borrow"_("regId"(r)) thin x \
|!e| &= "get" thin |e| quad & |"replace"(e_1, e_2)| &= "replace" thin |e_1| thin |e_2| quad & |"region" thin e| &= "region"_r thin |e| \
|(e : A)| &= |e| quad & |"fix" thin e| &= "fix" thin |e| quad & |"absurd" thin e| &= "abort" thin |e| \
|"roll" thin e| &= |e| quad & |"unroll" thin e| &= |e|
$
Handlers erase prompt tags and simplify to core delimiters:
$
|"handle"_r^m (tg "in" b) { (k, y) => h }| &= "handle" thin |b| thin |h| \
|"handle"_r^(m_"tg", m_k) (tg : G "at" q_0 "in" b) { "on" q_H (k, y) => h_(q_H) }| &= "handle" thin |b| thin vec(|h_(q_H)|) \
|"perform"(tg, a) { y => e_"res" } | e_"cln"| &= "perform" thin |tg| thin |a| thin |e_"res"| thin |e_"cln"| \
|"perform"(tg, alpha, a) { beta(y) => e_("res", beta) } | e_"cln"| &= "perform" thin |tg| thin alpha thin |a| thin vec(|e_("res", beta)|) thin |e_"cln"| \
|"resume"(k, v)| &= "resume" thin |k| thin |v| quad & |"resume"(k, beta, v)| &= "resume" thin |k| thin beta thin |v| \
|"cleanup"(k)| &= "cleanup" thin |k|
$

== Machine Configurations

A state is a triple $chevron.l e, E, S chevron.r$:
- $e$: focused core expression
- $E$: frame stack (innermost frame on top)
- $S$: store mapping indices to storage cells $c$:
  $ c ::= "cRef"(r, v) | "cFreed"(r) | "cLin"(b) $

Values and evaluation frames:
$
v ::= & () | lambda x. thin e | ell_r^i | "vCont"(p i d, h, E_"slice", e_"res", e_"cln") \
F ::= & square thin e_2 | v thin square | "new"_r thin square | !square | "replace"_R (e_2) thin square | ell_r^i thin "replace"_L thin square \
      & | "region"_r thin square | "prompt"_(p i d)^h thin square | "performA"(e_"res", e_"cln") thin square \
      & | "resume"_R (v) thin square | "resume"_L (k) thin square | "cleanup" thin square | "abort" thin square
$

== Transition Rules: Decomposition (Push)

When the focused term is not a value, the machine pushes an evaluation frame:

#rule($$, $chevron.l e_1 thin e_2, E, S chevron.r arrow.r.long chevron.l e_1, square thin e_2 :: E, S chevron.r$, label: "step:push-app")

#rule($$, $chevron.l "new"_r thin e, E, S chevron.r arrow.r.long chevron.l e, "new"_r thin square :: E, S chevron.r$, label: "step:push-new")

#rule($$, $chevron.l !e, E, S chevron.r arrow.r.long chevron.l e, !square :: E, S chevron.r$, label: "step:push-deref")

#rule($$, $chevron.l "replace"(e_1, e_2), E, S chevron.r arrow.r.long chevron.l e_1, "replace"_R (e_2) thin square :: E, S chevron.r$, label: "step:push-replace")

#rule($$, $chevron.l "region"_r thin e, E, S chevron.r arrow.r.long chevron.l e, "region"_r thin square :: E, S chevron.r$, label: "step:push-region")

#rule($$, $chevron.l "handle" thin b thin h, E, S chevron.r arrow.r.long chevron.l b[() / tg], "prompt"_0^h thin square :: E, S chevron.r$, label: "step:push-handle")

#rule($$, $chevron.l "perform"(tg, a, e_"res", e_"cln"), E, S chevron.r arrow.r.long chevron.l a, "performA"(e_"res", e_"cln") thin square :: E, S chevron.r$, label: "step:push-perform")

#rule($$, $chevron.l "resume"(k, v), E, S chevron.r arrow.r.long chevron.l k, "resume"_R (v) thin square :: E, S chevron.r$, label: "step:push-resume")

#rule($$, $chevron.l "cleanup"(k), E, S chevron.r arrow.r.long chevron.l k, "cleanup" thin square :: E, S chevron.r$, label: "step:push-cleanup")

#rule($$, $chevron.l "fix" thin e, E, S chevron.r arrow.r.long chevron.l e thin ("fix" thin e), E, S chevron.r$, label: "step:push-fix")

#rule($$, $chevron.l "abort" thin e, E, S chevron.r arrow.r.long chevron.l e, "abort" thin square :: E, S chevron.r$, label: "step:push-abort")

== Transition Rules: Discharge (Pop)

When the focused term is a value $v$, the machine consumes the top frame:

#rule($$, $chevron.l v, square thin e_2 :: E, S chevron.r arrow.r.long chevron.l e_2, v thin square :: E, S chevron.r$, label: "step:pop-app-arg")

#rule($$, $chevron.l v, (lambda x. thin b) thin square :: E, S chevron.r arrow.r.long chevron.l b[v/x], E, S chevron.r$, label: "step:pop-app-fun")

#rule($$, $chevron.l v, "new"_r thin square :: E, S chevron.r arrow.r.long chevron.l ell_r^(|S|), E, S ++ ["cRef"(r, v)] chevron.r$, label: "step:pop-new")

#rule($x = ell_(r')^i$, $chevron.l "borrow"_r thin x, E, S chevron.r arrow.r.long chevron.l ell_r^i, E, S chevron.r$, label: "step:eval-borrow")

#rule($S(i) = "cRef"(r, v)$,
      $chevron.l ell_r^i, !square :: E, S chevron.r arrow.r.long chevron.l v, E, S chevron.r$,
      label: "step:pop-deref")

#rule($S(i) = "cFreed"(r)$,
      $chevron.l ell_r^i, !square :: E, S chevron.r arrow.r.long "dangled"$,
      label: "step:trap-deref-dangled")

#rule($$, $chevron.l ell_r^i, "replace"_R (e_2) thin square :: E, S chevron.r arrow.r.long chevron.l e_2, ell_r^i thin "replace"_L thin square :: E, S chevron.r$, label: "step:pop-replace-arg")

#rule($S(i) = "cRef"(r, v_"old")$,
      $chevron.l v_"new", ell_r^i thin "replace"_L thin square :: E, S chevron.r arrow.r.long chevron.l v_"old", E, S[i |-> "cRef"(r, v_"new")] chevron.r$,
      label: "step:pop-replace-val")

#rule($S(i) = "cFreed"(r)$,
      $chevron.l v_"new", ell_r^i thin "replace"_L thin square :: E, S chevron.r arrow.r.long "dangled"$,
      label: "step:trap-replace-dangled")

#rule($$, $chevron.l v, "region"_r thin square :: E, S chevron.r arrow.r.long chevron.l v, E, "freeRegion"(r, S) chevron.r$, label: "step:pop-region")

#rule($$, $chevron.l v, "prompt"_(p i d)^h thin square :: E, S chevron.r arrow.r.long chevron.l v, E, S chevron.r$, label: "step:pop-prompt")

#rule($"splitPrompt"(E) = (E_"slice", p i d, h, E_"rest") quad k = "vCont"(p i d, h, E_"slice", e_"res", e_"cln")$,
      $chevron.l v_a, "performA"(e_"res", e_"cln") thin square :: E, S chevron.r arrow.r.long chevron.l h[k / "var" 0][v_a / "var" 1], E_"rest", S chevron.r$,
      label: "step:pop-perform")

#rule($$, $chevron.l k, "resume"_R (v) thin square :: E, S chevron.r arrow.r.long chevron.l v, "resume"_L (k) thin square :: E, S chevron.r$, label: "step:pop-resume-arg")

#rule($k = "vCont"(p i d, h, E_"slice", e_"res", e_"cln")$,
      $chevron.l v, "resume"_L (k) thin square :: E, S chevron.r arrow.r.long chevron.l e_"res"[v/y], E_"slice" ++ ("prompt"_(p i d)^h thin square :: E), S chevron.r$,
      label: "step:pop-resume")

#rule($k = "vCont"(p i d, h, E_"slice", e_"res", e_"cln")$,
      $chevron.l k, "cleanup" thin square :: E, S chevron.r arrow.r.long chevron.l e_"cln", E, S chevron.r$,
      label: "step:pop-cleanup")

#rule($$, $chevron.l v, "abort" thin square :: E, S chevron.r "is stuck"$, label: "step:pop-abort-stuck")

== Terminal Outcomes

When $E = emptyset$ and $e$ is a value $v$:
1. If $"hasLeak"(S)$ holds (any linear cell $"cLin"("true")$ remains unconsumed), the outcome is $"leaked"(S)$.
2. Otherwise, execution terminates successfully with outcome $"done"(v, S)$.

= Soundness and Metatheoretical Properties

The calculus establishes the following core metatheoretical properties (mechanized in Agda via inductive evidence predicates):
1. *Memory Safety (Dangling-Pointer Freedom)*: The type system guarantees that well-typed programs never trap with `dangled` ($S(i) = "cFreed"(r)$). Escaping entities (closures and continuations) are prohibited from capturing transient local references via $"CapturesWf"$, and inductive type strengthening ($"StrengthenTy"$) statically prevents local references from outliving their deallocation (`strengthen-local-ref`).
2. *Leak Freedom*: All linearly declared variables and resources must be consumed along all reachable execution paths, ruling out `leaked` (`leak-freedom`).
3. *Lambda Substructural Safety*: Function parameters with linear obligations ($l_1 <=_L "lower"(m_"arg")$) are guaranteed to be consumed (`lambda-linear-safety`), and parameters with exclusive permissions ($"upper"(m_"arg") <=_U u_1$) can never be duplicated (`lambda-affine-safety`).
4. *Handler Anti-Reentrancy & Prompt Delimitation*: Handlers statically enforce usage upper bound $"upper"(m_k) <=_U u_1$ on continuations (`handler-anti-reentrancy`), preventing store corruption from re-entrant continuations, while permitting prompt tags to carry unrestricted modality $m_"tg"$ ($u_omega$) for recurring effect dispatches. Every well-typed `perform` is verified against the innermost enclosing handler tag (`perform-typing`, `perform-progress`).
5. *Downward Confinement & Escaping Continuation Soundness*: Continuations typed at region $0$ ($"cont"_0^m$) cannot cross region boundaries (`strengthen-local-cont`), while escaping continuations ($"cont"_(r+1)^m$) capture self-contained stack slices and verify $"CapturesWf"$ on outer environment variables.
6. *In-Band Cleanup Soundness*: Discarding a captured continuation via `cleanup` safely tears down the stack slice without resource leakage and transitions directly to the registered cleanup clause (`cleanup-soundness`).
7. *Reference Exclusivity, Shared Freezing & Value Boundary Safety*:
   - *Anti-Escalation* (`reborrow-no-escalate`): A shared reference ($"Any" = (l_0, u_omega)$) can never be reborrowed as an exclusive mutable reference ($"Aff" = (l_0, u_1)$), whereas freezing ($"Aff" sqsubseteq "Any"$) is valid (`reborrow-freeze-valid`).
   - *Read-Only Shared References* (`replace-shared-rejected`): Replacing through a shared reference ($"ref"_r^"Any" thin A$) is statically rejected.
   - *Exclusive Mutable References* (`mut-ref-non-duplicable`): Sequential duplication ($"Lin" + "Lin" = (l_1, u_omega)$) violates the contract of $"ref"_r^"Aff" thin A$.
   - *Idempotent Shared Borrowing vs. Mutation* (`shared-freeze-idempotent`, `shared-freeze-blocks-mutation`): Freezing via `"reborrow"_r^"Any"` scales usage to $"Bor" = (l_0, u_epsilon)$, permitting arbitrarily many concurrent shared reads ($"Bor" + "Bor" = "Bor" sqsubseteq "Aff"$) while rejecting any concurrent replacement ($"Bor" + "Lin" = (l_1, u_omega) sqsubseteq.not "Aff"$).
   - *Unitary Replacement Resource Conservation* (`replace-linear-safe`): `replace` exchanges a new value for the existing referent, strictly conserving linear obligations (1 in, 1 out). Unlike destructive overwrite, `replace` operates soundly on non-droppable linear resources ($l_1$).
   - *Privileged Dereference Guard* (`get-noncopyable-rejected`): Dereferencing (`!e`) requires copyability ($u_omega <=_U "upper"("tyMod"(A))$), preventing non-copyable values (such as `Box` or mutable `Ref`) from being duplicated out of a reference.
   - *Derived Put Overwrite Guard* (`put-linear-overwrite-rejected`): Destructive overwrite ($e_1 := e_2$) drops the extracted old value and therefore strictly requires droppability ($"lower"("tyMod"(A)) <=_L l_0$), statically preventing unmanaged linear resources from being silently overwritten.
   - *Bounded Region Quantification Soundness* (`bounded-region-poly-progress`, `lower-rlam`, `lower-rapp`): Bounded region abstraction and instantiation constructively lower to System F+Ref and satisfy progress with zero postulates.
8. *Type-Preserving Lowering to $"SysF" + "Ref"$ & Constructive Progress* (`Lower.agda`):
   - *Type & Context Lowering* (`lowerTy`, `lowerCtx`): Erases static region indices $r in "Fin" thin R$ and substructural modalities $m in "Mod"$, mapping $"tcont"_r^m (A, B)$ to the multi-method product $(⟦ A ⟧ -> ⟦ B ⟧) times (1 -> 1)$ (`resume` and `cleanup`) and $"ttag"_r^m (A, B)$ to $⟦ A ⟧ -> ((⟦ B ⟧ -> 1) times (1 -> 1)) -> bot$. Proven to commute with region renaming (`lowerTy-renR`), region strengthening (`lowerTy-strengthen`), type renaming (`lowerTy-ren`), type substitution (`lowerTy-sub`), and type instantiation (`lowerTy-inst`).
   - *Derivation-Directed Term Lowering* (`lowerDerivation`): Every well-typed `irinquia` derivation $Gamma tack.r e : A tack.l U$ constructively lowers to a well-typed $"SysF" + "Ref"$ derivation $Sigma mid ⟦ Gamma ⟧ tack.r_F e' : ⟦ A ⟧$.
   - *Postulate-Free Progress* (`f-progress`, `lowered-progress`): Via inductive value evidence (`IsVal`), store lookup evidence (`LookupStore`), and 1-line Canonical Forms lemmas (`canonical-arr`, `canonical-prod`, `canonical-all`, `canonical-ref`, `canonical-mu`, `canonical-never`), every closed well-typed $"SysF" + "Ref"$ term (and thus every lowered closed `irinquia` program) constructively either is a value or takes a small-step reduction $(e', S) arrow.r.long_F (e'', S')$.
9. *Bipartite Session Protocol Soundness & Inherent Deadlock Freedom*:
   For any well-formed bipartite protocol graph $G = (Q_B, Q_H, q_0, Sigma_"act", delta, Omega)$:
   - *Turn-Based Alternation*: Because $Q_B inter Q_H = emptyset$, at every execution step exactly one party (Body in $Q_B$ or Handler in $Q_H$) possesses the active activation frame. Deadlocks, message queue races, and protocol desynchronization are structurally impossible because control transfers via direct stacklet frame pointer exchange without asynchronous buffering.
   - *Linear Typestate Transitions*: Every `perform` transitions the session state from $q_B in Q_B$ to $q_H = delta(q_B, alpha) in Q_H$, and every `resume` transitions from $q_H in Q_H$ to $q_B' = delta(q_H, beta) in Q_B$. All operations are strictly verified against node-scoped action alphabets $Sigma_"act"(q)$.
   - *Cleanup Obligation Preservation*: For all states where $Omega(q) = "MustCleanup"$, the continuation carries lower obligation $l_1$, statically guaranteeing that the continuation slice cannot be dropped without executing the registered dual cleanup path.
10. *Deterministic Constraint Soundness & Fast Compilation*:
    All generic constraints in $Delta = (Delta_alpha, Delta_r, Delta_m, Delta_Sigma)$ are decidable in deterministic polynomial time:
    - Modality lattice bounds ($Delta tack.rr m_1 sqsubseteq m_2$) are decided in $O(1)$ bitwise operations;
    - Lexical region outliving bounds ($Delta tack.rr r_"src" <=_F r_"dst"$) are decided in $O(1)$ scalar integer comparisons;
    - Row equivalence and disjointness ($Delta tack.rr rho_1 equiv rho_2$) are decided in $O(|rho|)$ syntactic matching without backtracking;
    - Signature type-sharing equations ($Delta tack.rr X <= Sigma "with type" alpha = tau$) are normalized in $O(n alpha(n))$ via disjoint-set Union-Find.
    Consequently, generic type checking is fully syntax-directed and requires zero global proof search or Horn-clause backtracking engines.
