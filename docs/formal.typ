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
1. *Substructural Modality Contract Lattice*: Variable usage and concrete type obligations are governed by two-dimensional modalities $m = (l, u) in "Lower" times "Upper"$, enforcing linear, affine, relevant, and unrestricted contracts.
2. *Lexical Region Isolation*: Mutable references and function closures are scoped to lexical regions $r in NN$. Exiting a region deallocates all allocations belonging to that region, and type strengthening statically prevents local references from escaping.
3. *Delimited Effect Handlers & Symmetric Continuations*: Handlers install prompt delimiters catching effect invocations. Captured stack slices form single-shot non-reentrant continuations equipped with symmetric multi-methods: resumption (`resume`) and in-band slice cleanup (`cleanup`).
4. *Operational Machine Semantics*: An executable CEK-style abstract machine evaluates type-erased terms over frame stacks and a multi-region store, with explicit runtime traps for use-after-free (`dangled`) and resource leaks (`leaked`).

= Modality Contract Lattice

A modality $m = (l, u)$ pairs a lower consumption obligation $l$ with an upper permission bound $u$:

$
l in "Lower" &::= l_0 quad "(may be dropped, obligation 0)" \
             &| thick l_1 quad "(must be consumed, obligation 1)" \
u in "Upper" &::= u_0 quad "(erased / cannot be used, permission 0)" \
             &| thick u_1 quad "(single use, permission 1)" \
             &| thick u_omega quad "(unrestricted use, permission" thin omega")"
$

The contract space contains 5 canonical discrete modalities:

$
"Zero" &:= (l_0, u_0) quad "(erased)" \
"Lin"  &:= (l_1, u_1) quad "(linear: must be consumed exactly once)" \
"Aff"  &:= (l_0, u_1) quad "(affine: at most once, can be dropped)" \
"Rel"  &:= (l_1, u_omega) quad "(relevant: at least once, can be duplicated)" \
"Any"  &:= (l_0, u_omega) quad "(unrestricted: arbitrary use)"
$

== Algebraic Operations

1. *Sequential Accumulation* ($m_1 + m_2$):
   $ (l_1, u_1) + (l_2, u_2) := (l_1 +_L l_2, u_1 +_U u_2) $
   where $l_0 +_L l_0 = l_0$, otherwise $l_1$; and $u_0 +_U u = u$, $u +_U u_0 = u$, otherwise $u_omega$.

2. *Closure Scaling* ($u dot m$):
   Scaling captured variables by the caller's upper permission $u in "Upper"$:
   $ u dot (l, u') := (u dot_L l, u dot_U u') $
   where $u_0 dot_L l = l_0$, $u dot_L l_0 = l_0$, $u dot_L l_1 = l_1$; and $u_0 dot_U u' = u_0$, $u_1 dot_U u' = u'$, $u_omega dot_U u_omega = u_omega$.

3. *Branching Join* ($m_1 union.sq m_2$):
   Tracking resource consumption across alternative branches (e.g. resumption vs cleanup):
   $ (l_1, u_1) union.sq (l_2, u_2) := (l_1 union.sq_L l_2, u_1 union.sq_U u_2) $
   where $l_1 union.sq_L l_1 = l_1$, otherwise $l_0$ (obligations must be satisfied on *every* branch); and $u$ takes the least upper bound in $u_0 < u_1 < u_omega$.

4. *Contract Meet* ($m_1 inter.sq m_2$):
   The strictest contract (greatest obligation, least permission):
   $ (l_1, u_1) inter.sq (l_2, u_2) := (l_1 inter.sq_L l_2, u_1 inter.sq_U u_2) $
   where $l_1 inter.sq_L l = l_1$, $l_0 inter.sq_L l_0 = l_0$; and $u_0 inter.sq_U u = u_0$, $u_1 inter.sq_U u_omega = u_1$, $u_omega inter.sq_U u_omega = u_omega$.

5. *Contract Satisfaction Preorder* ($m_1 sqsubseteq m_2$):
   Actual usage $m_1 = (l_1, u_1)$ satisfies declared contract $m_2 = (l_2, u_2)$ if it fulfills at least the declared obligation and does not exceed declared permissions:
   $ (l_1, u_1) sqsubseteq (l_2, u_2) <==> (l_2 <=_L l_1) and (u_1 <=_U u_2) $

= Syntax

Types $A, B$ are indexed by region nesting level $r in NN$ and type variable level $n in NN$.  The innermost lexical region is $0$; outer enclosing regions have indices $1, 2, dots$.

$
A, B ::= & a \
         & | thick 1 \
         & | thick bot \
         & | thick A ->_r^m B \
         & | thick forall a. thin A \
         & | thick "ref"_r thin A \
         & | thick mu a. thin A \
         & | thick "tag"_r^m (A, B) \
         & | thick "cont"_r^m (A, B)
$

The region index $r$ distinguishes *downward* (local) entities from *escaping* entities:
- $A ->_r^m B$: Function closure tied to region $r$ with usage contract $m$. When $r = 0$, the closure is downward and strictly confined to the local activation; when $r > 0$, it can escape to outer region $r - 1$.
- $"ref"_r thin A$: Mutable reference cell allocated in region $r$.
- $"tag"_r^m (A, B)$: Delimited handler prompt capability in region $r$, expecting effect payload $A$ and returning $B$.
- $"cont"_r^m (A, B)$: Single-shot delimited continuation tied to region $r$, accepting resume argument $A$ and returning $B$. When $r = 0$, it is a downward continuation; when $r > 0$, it is an escaping continuation targeting outer region $r - 1$.

== Region Outlives and Type Well-Formedness

A type $A$ is well-formed at region level $r$, written $"wfAt"(r, A)$, if every region index $r'$ occurring anywhere in $A$ satisfies $r' >= r$.  In particular, $"wfAt"(0, A)$ holds unconditionally for all types.

== Intrinsic Modalities

Concrete types carry intrinsic modalities $"tyMod"(A)$ indicating their default substructural constraints:
$
"tyMod"(A ->_r^m B) &= m \
"tyMod"("tag"_r^m (A, B)) &= m \
"tyMod"("cont"_r^m (A, B)) &= m \
"tyMod"(A) &= "Any" quad "(for all other types)"
$

== Type Strengthening

When leaving lexical region $0$, $"strengthenTy"(A)$ verifies that $A$ contains no references to the deallocated region $0$, decrementing all outer region indices by $1$ ($r + 1 |-> r$):
$
"strengthenTy"(a) &= a \
"strengthenTy"(1) &= 1 \
"strengthenTy"(bot) &= bot \
"strengthenTy"(A ->_0^m B) &= "nothing" quad & "(downward closure cannot escape)" \
"strengthenTy"(A ->_(r+1)^m B) &= A' ->_r^m B' quad & "(escaping closure persists)" \
"strengthenTy"("cont"_0^m (A, B)) &= "nothing" quad & "(downward continuation cannot escape)" \
"strengthenTy"("cont"_(r+1)^m (A, B)) &= "cont"_r^m (A', B') quad & "(escaping continuation persists)" \
"strengthenTy"("ref"_0 thin A) &= "nothing" quad & "(local reference cannot escape)" \
"strengthenTy"("ref"_(r+1) thin A) &= "ref"_r thin A' quad & "(outer reference persists)" \
"strengthenTy"("tag"_0^m (A, B)) &= "nothing" \
"strengthenTy"("tag"_(r+1)^m (A, B)) &= "tag"_r^m (A', B')
$
where $A' = "strengthenTy"(A)$ and $B' = "strengthenTy"(B)$. If any subcomponent fails to strengthen, the entire operation yields $"nothing"$.

== Terms

$
e ::= & x \
      & | thick () \
      & | thick lambda x. thin e \
      & | thick e thin e' \
      & | thick Lambda a. thin e \
      & | thick e thin A \
      & | thick "ref"_r thin e \
      & | thick !e \
      & | thick e := e' \
      & | thick "reborrow"_r thin e \
      & | thick "region" thin e \
      & | thick "handle"_r^m (tg "in" b) { (k, y) => h } \
      & | thick "perform"(tg, a) { y => e_"res" } | e_"cln" \
      & | thick "resume"(k, v) \
      & | thick "cleanup"(k) \
      & | thick "fix" thin e \
      & | thick "absurd" thin e \
      & | thick (e : A) \
      & | thick "roll" thin e \
      & | thick "unroll" thin e
$

In the handler construct $"handle"_r^m (tg "in" b) { (k, y) => h }$, the annotation $r in NN$ governs the scope of the captured continuation $k$:
- $r = 0$: Downward handler; binds continuation $k : "cont"_0^m$.
- $r = r_"target" + 1$: Escaping handler; binds continuation $k : "cont"_(r_"target" + 1)^m$ outliving to outer region $r_"target"$.

The reborrow construct $"reborrow"_r thin e$ narrows the region scope of a reference or continuation to an inner/shorter target region $r <= r_"src"$. By representing lifetime narrowing explicitly as a syntactic coercion with identity erasure ($|"reborrow"_r thin e| = |e|$), `irinquia` avoids introducing global structural subtyping ($A <= B$), eliminating the undecidability and unsoundness pitfalls associated with higher-ranked quantification combined with subtyping.

= Downward vs. Escaping Continuations and Closures

The calculus enforces a strict mathematical duality between downward and escaping control entities:

#table(
  columns: (1.5fr, 2fr, 2fr),
  align: (left, left, left),
  stroke: 0.5pt + luma(180),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Property*], [*Downward Entity ($r = 0$)*], [*Escaping Entity ($r > 0$)*],
  [Types], [$A ->_0^m B$, thin $"cont"_0^m (A, B)$], [$A ->_r^m B$, thin $"cont"_r^m (A, B)$],
  [Region Boundary], [Strictly confined ($"strengthenTy" = bot$)], [Can cross ($"strengthenTy" |-> r - 1$)],
  [Local Borrows], [Allowed to borrow local $"ref"_0$], [Forbidden from capturing $"ref"_(< r)$],
  [Capture Check], [Vacuously satisfied ($"wfAt"(0, -)$)], [$"checkCapturesWf"(r, Gamma, U)$],
  [Execution Model], [In-place on current activation frame], [Reified first-class stack slice],
  [Use Cases], [Local control, scoped effects, RAII], [Coroutines, async/await, schedulers]
)

== Memory Safety of Escaping Continuations

In standard region calculi, reified continuations pose a notorious memory-safety risk: if a continuation outlives its creating stack frame, pointers to local variables within the captured stack slice may dangle. `irinquia` avoids this without runtime memory relocation via three structural invariants:
1. *Self-Contained Stack Slices*: The delimited stack slice $E_"slice"$ captured between `perform` and its prompt is a closed activation fragment. All intra-slice references point to frames contained entirely within $E_"slice"$ and remain valid throughout the continuation's existence.
2. *Lexical Well-Formedness (Outside-in)*: Outer frames cannot hold references pointing into inner frames, preventing the rest of the stack from dangling when an effect is performed.
3. *Capture Outlives Invariant (Inside-out)*: For an escaping continuation declared at region $r$, rule `rule:handle-esc` checks $"checkCapturesWf"(r, Gamma, U_h)$. Any variable captured from outside the slice must outlive target region $r$, statically preventing the continuation from retaining pointers to intermediate deallocated frames.

== Symmetric Cleanup and Anti-Reentrancy

Every continuation carries a substructural contract bound by $"upper"(m) <= u_1$ ($"Lin"$ or $"Aff"$).
- Multi-shot reentrancy is statically prohibited, preventing mutable state race conditions and store corruption.
- If an escaping or downward continuation is discarded along an affine path, `"cleanup"(k)` evaluates the registered cleanup branch $e_"cln"$, reclaiming resources without memory or linear capability leaks.

= Typing

Typing contexts assign each variable a type and a declared modality contract:
$ Gamma ::= emptyset | Gamma, x : (A, m) $

A judgment synthesizes ($=>$) or checks ($lt.eq$) a type while accumulating a usage vector $U in "Mod"^k$:
$
Gamma tack.r e => A tack.l U quad "(type synthesis / inference)" \
Gamma tack.r e lt.eq A tack.l U quad "(type checking against expectation)"
$

#rule($x_i : (A_i, m_i) in Gamma$,
      $Gamma tack.r x_i => A_i tack.l "oneHot"(i, "Lin")$,
      label: "rule:var")

#rule($$,
      $Gamma tack.r () lt.eq 1 tack.l vec(0)$,
      label: "rule:unit")

#rule($m_"arg" = "tyMod"(A) inter.sq m quad Gamma, x : (A, m_"arg") tack.r e lt.eq B tack.l (u, U_"body") quad u sqsubseteq m_"arg" \ "wfAt"(r, A) quad "wfAt"(r, B) quad "checkCapturesWf"(r, Gamma, U_"body")$,
      $Gamma tack.r lambda x. thin e lt.eq A ->_r^m B tack.l "upper"(m) dot U_"body"$,
      label: "rule:abs")

#rule($Gamma tack.r e_1 => A ->_r^m B tack.l U_1 quad Gamma tack.r e_2 lt.eq A tack.l U_2$,
      $Gamma tack.r e_1 thin e_2 => B tack.l U_1 + U_2$,
      label: "rule:app")

#rule($"shift"_T (Gamma) tack.r e lt.eq B tack.l U$,
      $Gamma tack.r Lambda a. thin e lt.eq forall a. thin B tack.l U$,
      label: "rule:tabs")

#rule($Gamma tack.r e => forall a. thin B tack.l U$,
      $Gamma tack.r e thin A => B[A/a] tack.l U$,
      label: "rule:tapp")

#rule($Gamma tack.r e => A tack.l U quad "wfAt"(r, A)$,
      $Gamma tack.r "ref"_r thin e => "ref"_r thin A tack.l U$,
      label: "rule:ref")

#rule($Gamma tack.r e => "ref"_r thin A tack.l U$,
      $Gamma tack.r !e => A tack.l U$,
      label: "rule:deref")

#rule($Gamma tack.r e_1 => "ref"_r thin A tack.l U_1 quad Gamma tack.r e_2 lt.eq A tack.l U_2 quad "wfAt"(r, A)$,
      $Gamma tack.r e_1 := e_2 => 1 tack.l U_1 + U_2$,
      label: "rule:store")

#rule($Gamma tack.r e => "ref"_(r_"src") thin A tack.l U quad r_"dst" <= r_"src"$,
      $Gamma tack.r "reborrow"_(r_"dst") thin e => "ref"_(r_"dst") thin A tack.l U$,
      label: "rule:reborrow-ref")

#rule($Gamma tack.r e => "cont"_(r_"src")^m (A, B) tack.l U quad r_"dst" <= r_"src"$,
      $Gamma tack.r "reborrow"_(r_"dst") thin e => "cont"_(r_"dst")^m (A, B) tack.l U$,
      label: "rule:reborrow-cont")

#rule($"shift"_R (Gamma) tack.r e => B tack.l U quad "strengthenTy"(B) = B'$,
      $Gamma tack.r "region" thin e => B' tack.l U$,
      label: "rule:region")

#rule($"upper"(m) <=_U u_1 \ "shift"_R (Gamma), tg : ("tag"_0^m (A, B), m) tack.r b => B_"body" tack.l (u_"tg", U_b) quad u_"tg" sqsubseteq m \ "shift"_R (Gamma), k : ("cont"_0^m (B, B_"body"), m), y : (A, "tyMod"(A)) tack.r h lt.eq B_"body" tack.l (u_k, u_y, U_h) \ u_k sqsubseteq m quad u_y sqsubseteq "tyMod"(A) quad "strengthenTy"(B_"body") = B_"ret"$,
      $Gamma tack.r "handle"_0^m (tg "in" b) { (k, y) => h } => B_"ret" tack.l "combineUsages"(U_b, U_h)$,
      label: "rule:handle-down")

#rule($"upper"(m) <=_U u_1 quad "wfAt"(r + 1, A) quad "wfAt"(r + 1, B) quad "wfAt"(r + 1, B_"body") \ "checkCapturesWf"(r + 1, Gamma, U_h) \ "shift"_R (Gamma), tg : ("tag"_0^m (A, B), m) tack.r b => B_"body" tack.l (u_"tg", U_b) quad u_"tg" sqsubseteq m \ "shift"_R (Gamma), k : ("cont"_(r + 1)^m (B, B_"body"), m), y : (A, "tyMod"(A)) tack.r h lt.eq B_"body" tack.l (u_k, u_y, U_h) \ u_k sqsubseteq m quad u_y sqsubseteq "tyMod"(A) quad "strengthenTy"(B_"body") = B_"ret"$,
      $Gamma tack.r "handle"_(r + 1)^m (tg "in" b) { (k, y) => h } => B_"ret" tack.l "combineUsages"(U_b, U_h)$,
      label: "rule:handle-esc")

#rule($Gamma tack.r tg => "tag"_0^m (A, B) tack.l U_"tg" quad Gamma tack.r a lt.eq A tack.l U_a \ Gamma, y : (B, "tyMod"(B)) tack.r e_"res" => T_"res" tack.l (u_y, U_"res") quad u_y sqsubseteq "tyMod"(B) \ Gamma tack.r e_"cln" lt.eq 1 tack.l U_"cln"$,
      $Gamma tack.r "perform"(tg, a) { y => e_"res" } | e_"cln" => T_"res" tack.l U_"tg" + U_a + (U_"res" union.sq U_"cln")$,
      label: "rule:perform")

#rule($Gamma tack.r k => "cont"_r^m (A, B) tack.l U_k quad Gamma tack.r v lt.eq A tack.l U_v$,
      $Gamma tack.r "resume"(k, v) => B tack.l U_k + U_v$,
      label: "rule:resume")

#rule($Gamma tack.r k => "cont"_r^m (A, B) tack.l U_k$,
      $Gamma tack.r "cleanup"(k) => 1 tack.l U_k$,
      label: "rule:cleanup")

#rule($Gamma tack.r e lt.eq A ->_0^"Any" A tack.l U$,
      $Gamma tack.r "fix" thin e lt.eq A tack.l U$,
      label: "rule:fix")

#rule($Gamma tack.r e lt.eq bot tack.l U$,
      $Gamma tack.r "absurd" thin e lt.eq A tack.l U$,
      label: "rule:absurd")

#rule($Gamma tack.r e lt.eq A tack.l U$,
      $Gamma tack.r (e : A) => A tack.l U$,
      label: "rule:ann")

#rule($Gamma tack.r e lt.eq A[mu a. thin A / a] tack.l U$,
      $Gamma tack.r "roll" thin e lt.eq mu a. thin A tack.l U$,
      label: "rule:roll")

#rule($Gamma tack.r e => mu a. thin A tack.l U$,
      $Gamma tack.r "unroll" thin e => A[mu a. thin A / a] tack.l U$,
      label: "rule:unroll")

= Runtime Abstract Machine

Execution proceeds on type-erased terms via a small-step CEK machine.

== Type Erasure

Erasure $|e|$ removes all static types, type abstractions/applications, and annotations:
$
|x| &= x quad & |()| &= () quad & |lambda x. thin e| &= lambda x. thin |e| \
|e thin e'| &= |e| thin |e'| quad & |Lambda a. thin e| &= |e| quad & |e thin A| &= |e| \
|"ref"_r thin e| &= "new"_("regId"(r)) thin |e| quad & |!e| &= "get" thin |e| quad & |e := e'| &= "put" thin |e| thin |e'| \
|"region" thin e| &= "region"_r thin |e| quad & |(e : A)| &= |e| quad & |"fix" thin e| &= "fix" thin |e| \
|"absurd" thin e| &= "abort" thin |e| quad & |"reborrow"_r thin e| &= |e| \
|"roll" thin e| &= |e| quad & |"unroll" thin e| &= |e|
$
Handlers erase prompt tags and simplify to core delimiters:
$
|"handle"_r^m (tg "in" b) { (k, y) => h }| &= "handle" thin |b| thin |h| \
|"perform"(tg, a) { y => e_"res" } | e_"cln"| &= "perform" thin |tg| thin |a| thin |e_"res"| thin |e_"cln"| \
|"resume"(k, v)| &= "resume" thin |k| thin |v| quad & |"cleanup"(k)| &= "cleanup" thin |k|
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
F ::= & square thin e_2 | v thin square | "new"_r thin square | !square | square := e_2 | ell_r^i := square \
      & | "region"_r thin square | "prompt"_(p i d)^h thin square | "performA"(e_"res", e_"cln") thin square \
      & | "resume"_R (v) thin square | "resume"_L (k) thin square | "cleanup" thin square | "abort" thin square
$

== Transition Rules: Decomposition (Push)

When the focused term is not a value, the machine pushes an evaluation frame:

#rule($$, $chevron.l e_1 thin e_2, E, S chevron.r arrow.r.long chevron.l e_1, square thin e_2 :: E, S chevron.r$, label: "step:push-app")

#rule($$, $chevron.l "new"_r thin e, E, S chevron.r arrow.r.long chevron.l e, "new"_r thin square :: E, S chevron.r$, label: "step:push-new")

#rule($$, $chevron.l !e, E, S chevron.r arrow.r.long chevron.l e, !square :: E, S chevron.r$, label: "step:push-deref")

#rule($$, $chevron.l e_1 := e_2, E, S chevron.r arrow.r.long chevron.l e_1, square := e_2 :: E, S chevron.r$, label: "step:push-store")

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

#rule($S(i) = "cRef"(r, v)$,
      $chevron.l ell_r^i, !square :: E, S chevron.r arrow.r.long chevron.l v, E, S chevron.r$,
      label: "step:pop-deref")

#rule($S(i) = "cFreed"(r)$,
      $chevron.l ell_r^i, !square :: E, S chevron.r arrow.r.long "dangled"$,
      label: "step:trap-deref-dangled")

#rule($$, $chevron.l ell_r^i, square := e_2 :: E, S chevron.r arrow.r.long chevron.l e_2, ell_r^i := square :: E, S chevron.r$, label: "step:pop-store-arg")

#rule($S(i) = "cRef"(r, _)$,
      $chevron.l v, ell_r^i := square :: E, S chevron.r arrow.r.long chevron.l (), E, S[i |-> "cRef"(r, v)] chevron.r$,
      label: "step:pop-store-val")

#rule($S(i) = "cFreed"(r)$,
      $chevron.l v, ell_r^i := square :: E, S chevron.r arrow.r.long "dangled"$,
      label: "step:trap-store-dangled")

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

The calculus establishes the following core metatheoretical properties:
1. *Memory Safety (Dangling-Pointer Freedom)*: The type system guarantees that well-typed programs never trap with `dangled` ($S(i) = "cFreed"(r)$). Escaping entities (closures and continuations) are prohibited from capturing transient local references via `checkCapturesWf`, and type strengthening (`strengthenTy`) statically prevents local references from outliving their deallocation.
2. *Leak Freedom*: All linearly declared variables and resources must be consumed along all reachable execution paths, ruling out `leaked`.
3. *Handler Anti-Reentrancy*: Handlers statically require usage upper bound $"upper"(m) <= u_1$. Mutable region memory cannot be corrupted by re-entrant invocations of captured continuations.
4. *Downward Confinement*: Continuations typed at region $0$ ($"cont"_0^m$) are statically confined to the activation frame of their defining handler, guaranteeing that they cannot be invoked after the handler returns.
5. *Escaping Continuation Soundness*: Escaping continuations ($"cont"_(r+1)^m$) capture self-contained stack slices. Intra-slice references remain valid throughout the continuation's lifetime, and outer references satisfy region well-formedness, ensuring safe outliving across region exits.
6. *Prompt Delimitation*: Every well-typed `perform` finds an enclosing prompt delimiter installed by its governing handler (`splitPrompt` never fails on well-typed states).
7. *In-Band Cleanup Soundness*: Discarding a captured continuation via `cleanup` safely tears down the stack slice without resource leakage and transitions directly to the registered cleanup clause.
