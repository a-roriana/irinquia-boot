import Runtime
import ProtocolSpec

/-!
# Layer 1 — the specification of the linear / covered configuration typing

Every *judgment* of Layer 1 that a theorem statement in `Theorems.lean` mentions lives here,
and nowhere else: this module is part of the trusted computing base and is audited together
with the rest of `prf/*.lean`.  It defines, in dependency order:

* the assignment-free branch covers `CoverAll` / `StackCoverAll` / `CoverCfgAll` /
  `StoreCoverAll` (store-uniform, so every store-changing transition transports them by the
  identity);
* the single-shot occurrence counts `finSum`, `contOcc`, `stackContOcc`, `cellsContOcc`,
  `contOccCfg`;
* the captured-slice and continuation-table invariants `ContSliceCtx`, `ContSliceOk`,
  `ContTableOk`, `contUsedFlag`, `ContAccounting`;
* the covered configuration typing `ConfigTypingLinCov` — `ConfigTypingLin` (`Runtime.lean`)
  plus the three cover facts and the single-shot table invariant.

`Proofs/ContLinear.lean`, `Proofs/MainSoundness.lean` and the modules they import prove the
theorems *about* these definitions; they add no spec-level judgment of their own.
-/

namespace Irinquia


/-! ## 0. The branch-cover predicates

Defined here because `ContSliceOk` / `ContTableOk` quantify over `StackCoverAll`; the theory
is in `Proofs.MainSoundness` §§11.5–11.16.
-/

/-- **Assignment- and store-free branch cover.**  Every `.case` in `t` may select a branch
    only if the discarded branch's obligations are owned by the scrutinee and by the kept
    branch, for *every* obligation assignment at the node's own level **and every store**.

    Quantifying the store inside the clause (rather than reading it off the ambient
    parameter `S`) makes the predicate *store-uniform*: `CoverAll S t` and `CoverAll S' t`
    are definitionally equal, so every store-changing transition — `storeFree`,
    `storeUpdate`, `storeAllocLinear`, `storeConsumeLinear` — transports it by the identity,
    while the `.case` step instantiates the universally quantified store at the current one
    when it hands the clause to `linAccounting_caseInl_of_cover`. -/
def CoverAll (S : Store) : {n : Nat} → {s : TermSort} → ETerm s n → Prop
  | _, _, .var _        => True
  | _, _, .unit         => True
  | _, _, .loc _        => True
  | _, _, .lam e        => CoverAll S e
  | _, _, .recLam e     => CoverAll S e
  | _, _, .pair v1 v2   => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .inl v        => CoverAll S v
  | _, _, .inr v        => CoverAll S v
  | _, _, .roll v       => CoverAll S v
  | _, _, .algPass      => True
  | _, _, .algAct       => True
  | _, _, .contP _      => True
  | _, _, .contD _      => True
  | _, _, .capture       => True
  | _, _, .val v        => CoverAll S v
  | _, _, .app v1 v2    => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .letReg e1 e2 => CoverAll S e1 ∧ CoverAll S e2
  | _, _, .split v e    => CoverAll S v ∧ CoverAll S e
  | n, _, .case v e1 e2 =>
      CoverAll S v ∧ CoverAll S e1 ∧ CoverAll S e2 ∧
      (∀ (S' : Store) (σ : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ) e1 →
          l ∈ termObligsσ S' σ v ++ termObligsσ S' (liftOblig σ) e2) ∧
      (∀ (S' : Store) (σ : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ) e2 →
          l ∈ termObligsσ S' σ v ++ termObligsσ S' (liftOblig σ) e1)
  | _, _, .unroll v e   => CoverAll S v ∧ CoverAll S e
  | _, _, .fix v        => CoverAll S v
  | _, _, .absurd v     => CoverAll S v
  | _, _, .borReg _ e   => CoverAll S e
  | _, _, .refNew _ v   => CoverAll S v
  | _, _, .get v        => CoverAll S v
  | _, _, .replace v1 v2 => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .projRef _ v  => CoverAll S v
  | _, _, .withAlgPass v e => CoverAll S v ∧ CoverAll S e
  | _, _, .withAlgAct v e  => CoverAll S v ∧ CoverAll S e
  | _, _, .resume vK _ v => CoverAll S vK ∧ CoverAll S v
  | _, _, .allocLin _   => True
  | _, _, .consumeLin v => CoverAll S v


/-- The stack-level form: every suspended `let` body is covered, in the full assignment-free
    sense, which is what `Step.letBind` needs when it substitutes an arbitrary value. -/
def StackCoverAll (S : Store) : List Frame → Prop
  | []                => True
  | .letCont e2 :: F  => CoverAll S e2 ∧ StackCoverAll S F
  | .letMark _ :: F   => StackCoverAll S F
  | .prompt _ :: F    => StackCoverAll S F


/-! ### 11.9b Single-shot continuation handles: occurrences and table invariants

The operational semantics of the continuation layer is unrestricted: `capture` splits the stack
at the innermost prompt into a fresh `ContCell`, `resumeContD` splices that cell's slice back in
front of the current stack and flips the cell's `used` flag, `resumeReentered` traps on a second
resumption and `resumeDangled` traps on a handle that names no cell.

The runtime typing `RTyping` is *table-free*: it cannot inspect the continuation table, so the
single-shot discipline lives in the configuration invariants, exactly like the linear-resource
accounting:

* `ContTableOk S K` — every cell's slice is a `unit`-context in *every* store and at *every*
  region bound, and is covered.  The store/bound polymorphism is what lets the invariant survive
  region entry, region exit and every store operation without re-typing the slices.
* `ContAccounting e F K` — while the cell `k` is unused the handle `.contD k` occurs exactly once
  in the running configuration (control expression, pending frames and the slices of the
  still-unused cells); once the cell is marked used it occurs nowhere.  A duplicated handle is
  therefore impossible, which is what rules out `.reentered`.
-/

/-- Sum of a `Fin n`-indexed family of naturals, by recursion on the index bound. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)


/-- Syntactic count of the `.contD k` handles occurring in a term.  The count ignores binders
    (it counts *constructors*, not variables) and counts nothing inside a recursive closure,
    whose body is typed at region bound `0` and therefore cannot mention a handle at all. -/
def contOcc (k : ContId) : {n : Nat} → {s : TermSort} → ETerm s n → Nat
  | _, _, .var _        => 0
  | _, _, .unit         => 0
  | _, _, .loc _        => 0
  | _, _, .lam e        => contOcc k e
  | _, _, .recLam _     => 0
  | _, _, .capture      => 0
  | _, _, .pair v1 v2   => contOcc k v1 + contOcc k v2
  | _, _, .inl v        => contOcc k v
  | _, _, .inr v        => contOcc k v
  | _, _, .roll v       => contOcc k v
  | _, _, .algPass      => 0
  | _, _, .algAct       => 0
  | _, _, .contP _      => 0
  | _, _, .contD j      => if j = k then 1 else 0
  | _, _, .val v        => contOcc k v
  | _, _, .app v1 v2    => contOcc k v1 + contOcc k v2
  | _, _, .letReg e1 e2 => contOcc k e1 + contOcc k e2
  | _, _, .split v e    => contOcc k v + contOcc k e
  | _, _, .case v e1 e2 => contOcc k v + contOcc k e1 + contOcc k e2
  | _, _, .unroll v e   => contOcc k v + contOcc k e
  | _, _, .fix v        => contOcc k v
  | _, _, .absurd v     => contOcc k v
  | _, _, .borReg _ e   => contOcc k e
  | _, _, .refNew _ v   => contOcc k v
  | _, _, .get v        => contOcc k v
  | _, _, .replace v1 v2 => contOcc k v1 + contOcc k v2
  | _, _, .projRef _ v  => contOcc k v
  | _, _, .withAlgPass v e => contOcc k v + contOcc k e
  | _, _, .withAlgAct v e  => contOcc k v + contOcc k e
  | _, _, .resume vK _ v => contOcc k vK + contOcc k v
  | _, _, .allocLin _   => 0
  | _, _, .consumeLin v => contOcc k v


/-- The handles pending in the evaluation stack (only `letCont` frames carry code). -/
def stackContOcc (k : ContId) : List Frame → Nat
  | []                => 0
  | .letCont e2 :: F  => contOcc k e2 + stackContOcc k F
  | .letMark _ :: F   => stackContOcc k F
  | .prompt _ :: F    => stackContOcc k F


/-- The handles parked inside the slices of the *not yet resumed* continuation cells. -/
def cellsContOcc (k : ContId) : List ContCell → Nat
  | []           => 0
  | cell :: rest =>
      (match cell.used with
       | true  => 0
       | false => stackContOcc k cell.slice) + cellsContOcc k rest


/-- Every handle occurrence of a running configuration. -/
def contOccCfg (k : ContId) (e : EExpr 0) (F : List Frame) (K : List ContCell) : Nat :=
  contOcc k e + stackContOcc k F + cellsContOcc k K


/-- A captured slice behaves as a `unit`-context in *every* store and at *every* region bound:
    splicing it in front of any stack that accepts a `unit` yields a stack that accepts a
    `unit` with the same result type.  The store/bound polymorphism is what makes the invariant
    survive region entry, region exit and every store operation without re-typing the slices. -/
def ContSliceCtx (slice : List Frame) : Prop :=
  ∀ (ST : StoreTy) (bound : Nat) (G : List Frame) (c : RTy),
    StackTyping ST bound G .unit c → StackTyping ST bound (slice ++ G) .unit c


/-- A location `l` is fresh (not an already-consumed linear cell). -/
def LocFresh (S : Store) (l : Loc) : Prop :=
  ∀ (cells : List RCell) (cell : RCell),
    S[l.regId]? = some (.active cells) → cells[l.cellId]? = some cell →
    cell.mod.lower = .l1 → cell.consumed = false

/-- Every location literal in `t` satisfies `LocFresh S` (ruling out double-consumption
    traps on `consumeLin`). -/
def NoConsumedLoc (S : Store) : {n : Nat} → {s : TermSort} → ETerm s n → Prop
  | _, _, .loc l            => LocFresh S l
  | _, _, .lam e            => NoConsumedLoc S e
  | _, _, .recLam e         => NoConsumedLoc S e
  | _, _, .pair v1 v2       => NoConsumedLoc S v1 ∧ NoConsumedLoc S v2
  | _, _, .inl v            => NoConsumedLoc S v
  | _, _, .inr v            => NoConsumedLoc S v
  | _, _, .roll v           => NoConsumedLoc S v
  | _, _, .val v            => NoConsumedLoc S v
  | _, _, .app v1 v2        => NoConsumedLoc S v1 ∧ NoConsumedLoc S v2
  | _, _, .letReg e1 e2     => NoConsumedLoc S e1 ∧ NoConsumedLoc S e2
  | _, _, .split v e        => NoConsumedLoc S v ∧ NoConsumedLoc S e
  | _, _, .case v e1 e2     => NoConsumedLoc S v ∧ NoConsumedLoc S e1 ∧ NoConsumedLoc S e2
  | _, _, .unroll v e       => NoConsumedLoc S v ∧ NoConsumedLoc S e
  | _, _, .fix v            => NoConsumedLoc S v
  | _, _, .absurd v         => NoConsumedLoc S v
  | _, _, .borReg _ e       => NoConsumedLoc S e
  | _, _, .refNew _ v       => NoConsumedLoc S v
  | _, _, .get v            => NoConsumedLoc S v
  | _, _, .replace v1 v2    => NoConsumedLoc S v1 ∧ NoConsumedLoc S v2
  | _, _, .projRef _ v      => NoConsumedLoc S v
  | _, _, .withAlgPass v e  => NoConsumedLoc S v ∧ NoConsumedLoc S e
  | _, _, .withAlgAct v e   => NoConsumedLoc S v ∧ NoConsumedLoc S e
  | _, _, .resume vK _ v    => NoConsumedLoc S vK ∧ NoConsumedLoc S v
  | _, _, .consumeLin v     => NoConsumedLoc S v
  | _, _, _                 => True

/-- Stack-level form of `NoConsumedLoc`. -/
def StackNoConsumedLoc (S : Store) : List Frame → Prop
  | []               => True
  | .letCont e2 :: F => NoConsumedLoc S e2 ∧ StackNoConsumedLoc S F
  | .letMark _ :: F  => StackNoConsumedLoc S F
  | .prompt _ :: F   => StackNoConsumedLoc S F

/-- A captured slice is fully well-formed: it is a polymorphic `unit`-context, it is covered in
    every store, it owns no linear location in any store, its location literals are unconsumed in
    every store, and it contains no prompt frames. -/
def ContSliceOk (slice : List Frame) : Prop :=
  ContSliceCtx slice ∧ (∀ S : Store, StackCoverAll S slice) ∧
    (∀ S : Store, stackObligs S slice = []) ∧
    (∀ S : Store, StackNoConsumedLoc S slice) ∧
    promptFrames slice = []


/-- The continuation table is well typed: every cell's slice is a polymorphic `unit`-context and
    is covered.  `used` cells keep their (now dead) slice, so the requirement is uniform. -/
class ContTableOk (K : outParam (List ContCell)) : Prop where
  slice : ∀ (k : ContId) (cell : ContCell), K[k]? = some cell → ContSliceCtx cell.slice
  cover : ∀ (S : Store) (k : ContId) (cell : ContCell), K[k]? = some cell →
    StackCoverAll S cell.slice
  /-- A parked slice owns no linear location, in *any* store: splicing it back adds nothing to
      the linear accounting. -/
  lin : ∀ (S : Store) (k : ContId) (cell : ContCell), K[k]? = some cell →
    stackObligs S cell.slice = []
  /-- A parked slice contains no already-consumed linear location literals. -/
  freshLoc : ∀ (S : Store) (k : ContId) (cell : ContCell), K[k]? = some cell →
    StackNoConsumedLoc S cell.slice
  /-- A parked slice contains no prompt frames. -/
  noPrompt : ∀ (k : ContId) (cell : ContCell), K[k]? = some cell →
    promptFrames cell.slice = []


/-- The number of handles a table still owes: one per unused cell, none for a used one. -/
def contUsedFlag (K : List ContCell) (k : ContId) : Nat :=
  match K[k]? with
  | some cell => (if cell.used then 0 else 1)
  | none => 0


instance contTableOk_nil : ContTableOk ([] : List ContCell) :=
  ⟨fun k cell h => by simp at h, fun S k cell h => by simp at h,
   fun S k cell h => by simp at h, fun S k cell h => by simp at h,
   fun k cell h => by simp at h⟩


/-- **Single-shot accounting.**  Every handle occurrence in a running configuration is
    charged to a still-unused cell: the number of `.contD k` occurrences in the control
    expression, the pending frames and the slices of the still-unused cells is bounded by the
    cell's `used` flag (one while unused, zero once marked).  The bound is deliberately an
    *upper* bound: discarding a `case` branch or a `replace`d value may drop occurrences, which
    is harmless, while duplicating a handle would push the count above the flag.  In particular
    a used cell has flag `0`, so `.resume (.contD k) _ _` (which contributes at least one
    occurrence) cannot occur in an accounted configuration; this is what rules out
    `.reentered`. -/
class ContAccounting (e : EExpr 0) (F : List Frame) (K : List ContCell) : Prop where
  budget : ∀ k : ContId, contOccCfg k e F K ≤ contUsedFlag K k


/-- The configuration-level form of the invariant (closed control expression). -/
def CoverCfgAll (S : Store) (e : EExpr 0) : Prop := CoverAll S e


/-- The store-level form: every stored payload is covered (`get`/`replace`/`projRef` move
    payloads into the control position). -/
def StoreCoverAll (S : Store) : Prop :=
  ∀ (j c : Nat) (cells : List RCell) (cell : RCell),
    S[j]? = some (.active cells) → cells[c]? = some cell → CoverAll S cell.val



/-! ### 11.9 The configuration typing that carries the cover invariant

`ConfigTypingLinCov` is `ConfigTypingLin` plus the three assignment-free cover facts and the
single-shot continuation table invariant, kept in this module so that `Runtime.lean` is
untouched.
-/

inductive ConfigTypingLinCov : MachineState → RTy → Prop where
  | mk {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
       {ST : StoreTy} {bound : Nat} {a b : RTy} :
      bound ≤ ST.length →
      ActiveBelow bound ST →
      StoreOk ST S →
      StoreLin ST S →
      StoreUnlocked S →
      RTyping ST bound RCtx.empty e a →
      StackTyping ST bound F a b →
      [ContTableOk K] →
      LinAccounting S (exprObligs S e ++ stackObligs S F) →
      CoverCfgAll S e →
      StackCoverAll S F →
      StoreCoverAll S →
      NoConsumedLoc S e →
      StackNoConsumedLoc S F →
      ContAccounting e F K →
      ConfigTypingLinCov (.running e F S K) b

  /-- A configuration poised at `capture`.  The runtime typing of `.capture` cannot name the
      dynamic handle `K.length`, so the capture state carries the two facts the transition
      needs directly: the stack below the innermost prompt accepts the fresh handle type, and
      the slice above the prompt is a fully well-formed `unit`-context (the fields of
      `ContTableOk` for the cell `captureOk` is about to allocate). -/
  | captureMk {F : List Frame} {S : Store} {K : List ContCell}
       {ST : StoreTy} {bound : Nat} {b : RTy} :
      bound ≤ ST.length →
      ActiveBelow bound ST →
      StoreOk ST S →
      StoreLin ST S →
      StoreUnlocked S →
      0 < bound →
      StackTyping ST bound (contSplit F).2 (.contD K.length .unit) b →
      ContSliceOk (contSplit F).1 →
      [ContTableOk K] →
      LinAccounting S (stackObligs S F) →
      StackCoverAll S F →
      StoreCoverAll S →
      StackNoConsumedLoc S F →
      ContAccounting (.capture) F K →
      ConfigTypingLinCov (.running (.capture) F S K) b


/-! ## Protocol simulation invariant (`ProtocolSpec` ↔ `Semantics` / `ConfigTypingLinCov`) -/

/-- Structural protocol-transition soundness on erased terms: `TermProtoOk proto s t b` means
    executing `t` from active protocol state `s` either diverges (`.bot`) or reaches `.live s'`
    by valid bipartite `PState.fire` transitions, with `case` branches agreeing via `mergeTwo`. -/
inductive TermProtoOk (proto : ProtoSchema (Ty 0 0)) :
    {s : TermSort} → {n : Nat} → PState proto → ETerm s n → Branch proto → Prop where
  | var {n : Nat} {s : PState proto} {x : Fin n} :
      TermProtoOk proto s (.var x) (.live s)
  | unit {n : Nat} {s : PState proto} :
      TermProtoOk proto s .unit (.live s)
  | loc {n : Nat} {s : PState proto} {l : Loc} :
      TermProtoOk proto s (.loc l) (.live s)
  | pair {n : Nat} {s : PState proto} {v1 v2 : EVal n} :
      TermProtoOk proto s v1 (.live s) →
      TermProtoOk proto s v2 (.live s) →
      TermProtoOk proto s (.pair v1 v2) (.live s)
  | inl {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.inl v) (.live s)
  | inr {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.inr v) (.live s)
  | roll {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.roll v) (.live s)
  | algPass {n : Nat} {s : PState proto} :
      TermProtoOk proto s .algPass (.live s)
  | algAct {n : Nat} {s : PState proto} :
      TermProtoOk proto s .algAct (.live s)
  | contP {n : Nat} {s : PState proto} {p : PromptId} :
      TermProtoOk proto s (.contP p) (.live s)
  | contD {n : Nat} {s : PState proto} {k : ContId} :
      TermProtoOk proto s (.contD k) (.live s)
  | lam {n : Nat} {s : PState proto} {e : EExpr (n + 1)} :
      (∀ s', TermProtoOk proto s' e (.live s')) →
      TermProtoOk proto s (.lam e) (.live s)
  | recLam {n : Nat} {s : PState proto} {e : EExpr (n + 1)} :
      (∀ s', TermProtoOk proto s' e (.live s')) →
      TermProtoOk proto s (.recLam e) (.live s)
  | val {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.val v) (.live s)
  | app {n : Nat} {s : PState proto} {v1 v2 : EVal n} :
      TermProtoOk proto s v1 (.live s) →
      TermProtoOk proto s v2 (.live s) →
      TermProtoOk proto s (.app v1 v2) (.live s)
  | letRegLive {n : Nat} {s sMid : PState proto} {e1 : EExpr n} {e2 : EExpr (n + 1)}
      {bOut : Branch proto} :
      TermProtoOk proto s e1 (.live sMid) →
      TermProtoOk proto sMid e2 bOut →
      TermProtoOk proto s (.letReg e1 e2) bOut
  | letRegBot {n : Nat} {s : PState proto} {e1 : EExpr n} {e2 : EExpr (n + 1)} :
      TermProtoOk proto s e1 .bot →
      TermProtoOk proto s (.letReg e1 e2) .bot
  | split {n : Nat} {s : PState proto} {v : EVal n} {e : EExpr (n + 2)} {bOut : Branch proto} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s e bOut →
      TermProtoOk proto s (.split v e) bOut
  | case {n : Nat} {s : PState proto} {v : EVal n} {e1 e2 : EExpr (n + 1)}
      {b1 b2 bOut : Branch proto} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s e1 b1 →
      TermProtoOk proto s e2 b2 →
      mergeTwo b1 b2 = some bOut →
      TermProtoOk proto s (.case v e1 e2) bOut
  | unroll {n : Nat} {s : PState proto} {v : EVal n} {e : EExpr (n + 1)} {bOut : Branch proto} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s e bOut →
      TermProtoOk proto s (.unroll v e) bOut
  | fix {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.fix v) (.live s)
  | absurd {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.absurd v) .bot
  | borReg {n : Nat} {s : PState proto} {x : Fin n} {e : EExpr (n + 1)} {bOut : Branch proto} :
      TermProtoOk proto s e bOut →
      TermProtoOk proto s (.borReg x e) bOut
  | refNew {n : Nat} {s : PState proto} {r : Nat} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.refNew r v) (.live s)
  | get {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.get v) (.live s)
  | replace {n : Nat} {s : PState proto} {v1 v2 : EVal n} :
      TermProtoOk proto s v1 (.live s) →
      TermProtoOk proto s v2 (.live s) →
      TermProtoOk proto s (.replace v1 v2) (.live s)
  | projRef {n : Nat} {s : PState proto} {fst : Bool} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.projRef fst v) (.live s)
  | withAlgPass {n : Nat} {s : PState proto} {vAlg : EVal n} {e : EExpr (n + 1)}
      {bOut : Branch proto} :
      TermProtoOk proto s vAlg (.live s) →
      TermProtoOk proto s e bOut →
      TermProtoOk proto s (.withAlgPass vAlg e) bOut
  | withAlgAct {n : Nat} {s : PState proto} {vAlg : EVal n} {e : EExpr (n + 1)}
      {bInner : Branch proto} :
      TermProtoOk proto s vAlg (.live s) →
      TermProtoOk proto (.primal proto.q0) e bInner →
      TermProtoOk proto s (.withAlgAct vAlg e) (.live s)
  | capture {n : Nat} {qP : Fin proto.nP} {a : Fin (proto.nActP qP)} {qD : Fin proto.nD} :
      PState.fire (.primal qP) (.primal a) = some (.dual qD) →
      TermProtoOk proto (.primal qP) (.capture : EExpr n) (.live (.dual qD))
  | resume {n : Nat} {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)} {qP : Fin proto.nP}
      {vK v : EVal n} :
      proto.isResuming qD = true →
      PState.fire (.dual qD) (.dual beta) = some (.primal qP) →
      TermProtoOk proto (.dual qD) vK (.live (.dual qD)) →
      TermProtoOk proto (.dual qD) v (.live (.dual qD)) →
      TermProtoOk proto (.dual qD) (.resume vK beta.val v) (.live (.primal qP))
  | allocLin {n : Nat} {s : PState proto} {r : Nat} :
      TermProtoOk proto s (.allocLin r) (.live s)
  | consumeLin {n : Nat} {s : PState proto} {v : EVal n} :
      TermProtoOk proto s v (.live s) →
      TermProtoOk proto s (.consumeLin v) (.live s)

/-- Stack-level protocol soundness: relates the evaluation stack `F` to the current
    protocol state `s` and the suspended protocol stack `row` of `ProtoCfg`. -/
inductive StackProtoOk (proto : ProtoSchema (Ty 0 0)) :
    List Frame → PState proto → Row proto → Branch proto → Prop where
  | nil {s : PState proto} :
      StackProtoOk proto [] s [] (.live s)
  | letContLive {e2 : EExpr 1} {F : List Frame} {s sMid : PState proto}
      {row : Row proto} {bOut : Branch proto} :
      TermProtoOk proto s e2 (.live sMid) →
      StackProtoOk proto F sMid row bOut →
      StackProtoOk proto (.letCont e2 :: F) s row bOut
  | letContBot {e2 : EExpr 1} {F : List Frame} {s : PState proto} {row : Row proto} :
      TermProtoOk proto s e2 .bot →
      StackProtoOk proto (.letCont e2 :: F) s row .bot
  | letMark {i : Nat} {F : List Frame} {s : PState proto} {row : Row proto}
      {bOut : Branch proto} :
      StackProtoOk proto F s row bOut →
      StackProtoOk proto (.letMark i :: F) s row bOut
  | prompt {p : PromptId} {F : List Frame} {sInner sOuter : PState proto}
      {row : Row proto} {bOut : Branch proto} :
      StackProtoOk proto F sOuter row bOut →
      StackProtoOk proto (.prompt p :: F) sInner (sOuter :: row) bOut

/-- Every continuation cell slice in `K` preserves any protocol state when resumed. -/
def ContTableProtoOk (proto : ProtoSchema (Ty 0 0)) (K : List ContCell) : Prop :=
  ∀ (k : ContId) (cell : ContCell), K[k]? = some cell →
    ∀ s : PState proto, StackProtoOk proto cell.slice s [] (.live s)

/-- Every stored cell value in `S` preserves any protocol state (since stored payloads are
    values without active `capture`/`resume`). -/
def StoreProtoOk (proto : ProtoSchema (Ty 0 0)) (S : Store) : Prop :=
  ∀ (j c : Nat) (cells : List RCell) (cell : RCell),
    S[j]? = some (.active cells) → cells[c]? = some cell →
    ∀ s : PState proto, TermProtoOk proto s cell.val (.live s)

/-- Simulation relation connecting a `ProtoCfg` (`ProtocolSpec`) to a typed CEK machine
    configuration (`Semantics` + `ConfigTypingLinCov`). -/
inductive ConfigMatchesProto (proto : ProtoSchema (Ty 0 0)) :
    ProtoCfg proto → MachineState → RTy → Prop where
  | mk {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
       {pcfg : ProtoCfg proto} {b : RTy} {bOut : Branch proto} {bEnd : Branch proto} :
      e ≠ .capture →
      ConfigTypingLinCov (.running e F S K) b →
      pcfg.row.length = (promptFrames F).length →
      TermProtoOk proto pcfg.cur e bOut →
      (∀ s, bOut = .live s → StackProtoOk proto F s pcfg.row bEnd) →
      StoreProtoOk proto S →
      ContTableProtoOk proto K →
      ConfigMatchesProto proto pcfg (.running e F S K) b

  | captureMk {F : List Frame} {S : Store} {K : List ContCell}
       {pcfg : ProtoCfg proto} {b : RTy} {qP : Fin proto.nP}
       {a : Fin (proto.nActP qP)} {qD : Fin proto.nD} {bEnd : Branch proto} :
      ConfigTypingLinCov (.running (.capture) F S K) b →
      pcfg.cur = .primal qP →
      PState.fire (.primal qP) (.primal a) = some (.dual qD) →
      pcfg.row.length = (promptFrames F).length →
      (∀ s : PState proto, StackProtoOk proto (contSplit F).1 s [] (.live s)) →
      StackProtoOk proto (contSplit F).2 (.dual qD) pcfg.row bEnd →
      StoreProtoOk proto S →
      ContTableProtoOk proto K →
      ConfigMatchesProto proto pcfg (.running (.capture) F S K) b

end Irinquia
