import Modality
import Region
import Protocol
import Types
import Usage
import Syntax
import Typing

namespace Irinquia

/-- Runtime prompt / linear continuation cell identifiers. -/
abbrev PromptId := Nat
abbrev ContId   := Nat

/-- Single unified type-erased runtime syntax `ETerm s n` (supports standard `induction`). -/
inductive ETerm : TermSort → Nat → Type where
  -- Erased values (`ETerm .val n`)
  | var     {n : Nat} (idx : Fin n) : ETerm .val n
  | unit    {n : Nat} : ETerm .val n
  | loc     {n : Nat} (l : Loc) : ETerm .val n
  | lam     {n : Nat} (body : ETerm .expr (n + 1)) : ETerm .val n
  | pair    {n : Nat} (v1 v2 : ETerm .val n) : ETerm .val n
  | inl     {n : Nat} (v : ETerm .val n) : ETerm .val n
  | inr     {n : Nat} (v : ETerm .val n) : ETerm .val n
  | roll    {n : Nat} (v : ETerm .val n) : ETerm .val n
  | algPass {n : Nat} : ETerm .val n
  | algAct  {n : Nat} : ETerm .val n
  | contP   {n : Nat} (p : PromptId) : ETerm .val n
  | contD   {n : Nat} (k : ContId) : ETerm .val n
  /-- Recursive closure value: the fixed point of `λx. body` *after one unfolding*, i.e. the
      value that `fix (λx. body)` reduces to.  It is a first-class value of the fixed-point
      type `A`, carrying the body whose bound variable denotes the fixed point itself.  This
      is the ANF witness for recursion: a fixed point of type `A` cannot be substituted for
      a value variable of type `A` unless it *is* a value, so the unfolding introduces this
      form instead of a non-value substitution. -/
  | recLam  {n : Nat} (body : ETerm .expr (n + 1)) : ETerm .val n

  -- Erased expressions (`ETerm .expr n`)
  | val         {n : Nat} (v : ETerm .val n) : ETerm .expr n
  | app         {n : Nat} (v1 v2 : ETerm .val n) : ETerm .expr n
  | letReg      {n : Nat} (e1 : ETerm .expr n) (e2 : ETerm .expr (n + 1)) : ETerm .expr n
  | split       {n : Nat} (v : ETerm .val n) (body : ETerm .expr (n + 2)) : ETerm .expr n
  | case        {n : Nat} (v : ETerm .val n) (e1 e2 : ETerm .expr (n + 1)) : ETerm .expr n
  | unroll      {n : Nat} (v : ETerm .val n) (body : ETerm .expr (n + 1)) : ETerm .expr n
  | fix         {n : Nat} (v : ETerm .val n) : ETerm .expr n
  | absurd      {n : Nat} (v : ETerm .val n) : ETerm .expr n
  | borReg      {n : Nat} (x : Fin n) (body : ETerm .expr (n + 1)) : ETerm .expr n
  | refNew      {n : Nat} (r : Nat) (v : ETerm .val n) : ETerm .expr n
  | get         {n : Nat} (v : ETerm .val n) : ETerm .expr n
  | replace     {n : Nat} (v1 v2 : ETerm .val n) : ETerm .expr n
  | projRef     {n : Nat} (fst : Bool) (v : ETerm .val n) : ETerm .expr n
  | withAlgPass {n : Nat} (vAlg : ETerm .val n) (body : ETerm .expr (n + 1)) : ETerm .expr n
  | withAlgAct  {n : Nat} (vAlg : ETerm .val n) (body : ETerm .expr (n + 1)) : ETerm .expr n
  | resume      {n : Nat} (vK : ETerm .val n) (beta : ActionId) (v : ETerm .val n) : ETerm .expr n
  | allocLin    {n : Nat} (r : Nat) : ETerm .expr n
  | consumeLin  {n : Nat} (v : ETerm .val n) : ETerm .expr n
  /-- Delimited continuation capture: grab the frames above the innermost prompt into a fresh
      single-shot continuation cell and hand back its handle `.contD k`. -/
  | capture     {n : Nat} : ETerm .expr n

abbrev EVal  (n : Nat) := ETerm .val n
abbrev EExpr (n : Nat) := ETerm .expr n

/-- Unified type, modality, region, reborrow, `to-dyn` & `end-reg` erasure `|t| : Term s tv d n → ETerm s n`. -/
def erase {s : TermSort} {tv d n : Nat} : Term s tv d n → ETerm s n
  | .var x                 => .var x
  | .unit                  => .unit
  | .loc _ l               => .loc l
  | .lam _ _ _ e           => .lam (erase e)
  | .pair v1 v2            => .pair (erase v1) (erase v2)
  | .inl v _               => .inl (erase v)
  | .inr _ v               => .inr (erase v)
  | .roll _ v              => .roll (erase v)
  | .algPass _ _ _ _       => .algPass
  | .algAct _ _ _ _ _      => .algAct
  | .val v                 => .val (erase v)
  | .app v1 v2             => .app (erase v1) (erase v2)
  | .letIn e1 e2           => .letReg (erase e1) (erase e2)
  | .split v e             => .split (erase v) (erase e)
  | .case v e1 e2          => .case (erase v) (erase e1) (erase e2)
  | .unroll v e            => .unroll (erase v) (erase e)
  | .fix v                 => .fix (erase v)
  | .absurd _ v            => .absurd (erase v)
  | .borrowLocal _ x e     => .borReg x (erase e)
  | .borrowOuter _ _ x e   => .borReg x (erase e)
  | .endReg _ e            => erase e
  | .refNew r v            => .refNew (match r with | .topReg => 0 | .local i => i.val + 1) (erase v)
  | .get v                 => .get (erase v)
  | .replace v1 v2         => .replace (erase v1) (erase v2)
  | .reborrow _ _ v        => .val (erase v)
  | .reborrowNested _ _ v  => .val (erase v)
  | .toDyn _ v             => .val (erase v)
  | .projRef fst v         => .projRef fst (erase v)
  | .splitRef v e          => .split (erase v) (erase e)
  | .caseRef v e1 e2       => .case (erase v) (erase e1) (erase e2)
  | .withAlgPass _ vAlg e  => .withAlgPass (erase vAlg) (erase e)
  | .withAlgAct _ vAlg e   => .withAlgAct (erase vAlg) (erase e)
  | .resume vK b v         => .resume (erase vK) b (erase v)

/-- Parallel variable renaming on erased terms. -/
def renETerm {s : TermSort} {n m : Nat} (ρ : Fin n → Fin m) : ETerm s n → ETerm s m
  | .var x              => .var (ρ x)
  | .unit               => .unit
  | .loc l              => .loc l
  | .lam e              => .lam (renETerm (liftRen ρ) e)
  | .pair v1 v2         => .pair (renETerm ρ v1) (renETerm ρ v2)
  | .inl v              => .inl (renETerm ρ v)
  | .inr v              => .inr (renETerm ρ v)
  | .roll v             => .roll (renETerm ρ v)
  | .algPass            => .algPass
  | .algAct             => .algAct
  | .contP p            => .contP p
  | .contD k            => .contD k
  | .recLam e           => .recLam (renETerm (liftRen ρ) e)
  | .val v              => .val (renETerm ρ v)
  | .app v1 v2          => .app (renETerm ρ v1) (renETerm ρ v2)
  | .letReg e1 e2       => .letReg (renETerm ρ e1) (renETerm (liftRen ρ) e2)
  | .split v e          => .split (renETerm ρ v) (renETerm (liftRen (liftRen ρ)) e)
  | .case v e1 e2       => .case (renETerm ρ v) (renETerm (liftRen ρ) e1) (renETerm (liftRen ρ) e2)
  | .unroll v e         => .unroll (renETerm ρ v) (renETerm (liftRen ρ) e)
  | .fix v              => .fix (renETerm ρ v)
  | .absurd v           => .absurd (renETerm ρ v)
  | .borReg x e         => .borReg (ρ x) (renETerm (liftRen ρ) e)
  | .refNew r v         => .refNew r (renETerm ρ v)
  | .get v              => .get (renETerm ρ v)
  | .replace v1 v2      => .replace (renETerm ρ v1) (renETerm ρ v2)
  | .projRef fst v      => .projRef fst (renETerm ρ v)
  | .withAlgPass vAlg e => .withAlgPass (renETerm ρ vAlg) (renETerm (liftRen ρ) e)
  | .withAlgAct vAlg e  => .withAlgAct (renETerm ρ vAlg) (renETerm (liftRen ρ) e)
  | .resume vK b v      => .resume (renETerm ρ vK) b (renETerm ρ v)
  | .allocLin r         => .allocLin r
  | .consumeLin v       => .consumeLin (renETerm ρ v)
  | .capture            => .capture

/-- Lift a parallel substitution under one binder. -/
def liftSub {n m : Nat} (σ : Fin n → EVal m) : Fin (n + 1) → EVal (m + 1) :=
  Fin.cases (.var 0) (fun i => renETerm Fin.succ (σ i))

/-- Parallel substitution on erased terms. -/
def subETerm {s : TermSort} {n m : Nat} (σ : Fin n → EVal m) : ETerm s n → ETerm s m
  | .var x              => σ x
  | .unit               => .unit
  | .loc l              => .loc l
  | .lam e              => .lam (subETerm (liftSub σ) e)
  | .pair v1 v2         => .pair (subETerm σ v1) (subETerm σ v2)
  | .inl v              => .inl (subETerm σ v)
  | .inr v              => .inr (subETerm σ v)
  | .roll v             => .roll (subETerm σ v)
  | .algPass            => .algPass
  | .algAct             => .algAct
  | .contP p            => .contP p
  | .contD k            => .contD k
  | .recLam e           => .recLam (subETerm (liftSub σ) e)
  | .val v              => .val (subETerm σ v)
  | .app v1 v2          => .app (subETerm σ v1) (subETerm σ v2)
  | .letReg e1 e2       => .letReg (subETerm σ e1) (subETerm (liftSub σ) e2)
  | .split v e          => .split (subETerm σ v) (subETerm (liftSub (liftSub σ)) e)
  | .case v e1 e2       => .case (subETerm σ v) (subETerm (liftSub σ) e1) (subETerm (liftSub σ) e2)
  | .unroll v e         => .unroll (subETerm σ v) (subETerm (liftSub σ) e)
  | .fix v              => .fix (subETerm σ v)
  | .absurd v           => .absurd (subETerm σ v)
  | .borReg x e         => .letReg (.val (σ x)) (subETerm (liftSub σ) e)
  | .refNew r v         => .refNew r (subETerm σ v)
  | .get v              => .get (subETerm σ v)
  | .replace v1 v2      => .replace (subETerm σ v1) (subETerm σ v2)
  | .projRef fst v      => .projRef fst (subETerm σ v)
  | .withAlgPass vAlg e => .withAlgPass (subETerm σ vAlg) (subETerm (liftSub σ) e)
  | .withAlgAct vAlg e  => .withAlgAct (subETerm σ vAlg) (subETerm (liftSub σ) e)
  | .resume vK b v      => .resume (subETerm σ vK) b (subETerm σ v)
  | .allocLin r         => .allocLin r
  | .consumeLin v       => .consumeLin (subETerm σ v)
  | .capture            => .capture

/-- Closed 1-variable substitution `e[0 := v]`. -/
def subst0 (v : EVal 0) (e : EExpr 1) : EExpr 0 :=
  subETerm (Fin.cases v Fin.elim0) e

/-- Closed 2-variable substitution `e[0 := v2, 1 := v1]`. -/
def subst00 (v1 v2 : EVal 0) (e : EExpr 2) : EExpr 0 :=
  subETerm (Fin.cases v2 (Fin.cases v1 Fin.elim0)) e

/-- Runtime trap kinds (`dangled`, `leaked`, `reentered`). -/
inductive Trap where
  | dangled
  | leaked
  | reentered
  deriving DecidableEq, Repr, BEq

/-- Runtime store cell: payload plus modality, single-shot consumption and
    exclusive-lock flags (Layer 1.5 linearity bookkeeping, ported into Layer 1). -/
structure RCell where
  val      : EVal 0
  mod      : Modality
  consumed : Bool
  locked   : Bool

/-- Replace the payload of cell `c`, keeping modality and flags. -/
def RCell.withVal (cells : List RCell) (c : Nat) (v : EVal 0) : List RCell :=
  match cells[c]? with
  | some cell => cells.set c { cell with val := v }
  | none => cells

/-- Does a region still hold an undischarged linear (`l1`) obligation? -/
def hasUnconsumedLinR (cells : List RCell) : Bool :=
  cells.any (fun c => decide (c.mod.lower = .l1) && !c.consumed)

/-- Region store entry: active cell list (indexed by `cellId`) or freed region. -/
inductive RegionState where
  | active (cells : List RCell)
  | freed

/-- Store indexed directly by position (`regId = index`, `nextReg = S.length`). -/
abbrev Store := List RegionState

/-- Clean 3-way store lookup result (replaces double `Option (Option _)`). -/
inductive LookupResult where
  | ok (v : EVal 0)
  | freed
  | oob

def storeLookup (S : Store) (l : Loc) : LookupResult :=
  match S[l.regId]? with
  | none => .oob
  | some .freed => .freed
  | some (.active cells) =>
      match cells[l.cellId]? with
      | some cell => .ok cell.val
      | none => .oob

def storeFree (S : Store) (regId : Nat) : Store :=
  S.set regId .freed

def storeUpdate (S : Store) (l : Loc) (v : EVal 0) : Store :=
  match S[l.regId]? with
  | some (.active cells) => S.set l.regId (.active (RCell.withVal cells l.cellId v))
  | _ => S

/-- CEK evaluation frames for closed erased terms (`formal.typ` Section 7). -/
inductive Frame where
  | letCont (e2 : EExpr 1)
  | letMark (regId : Nat)
  | prompt  (p : PromptId)

/-- Active prompt identifiers on the evaluation stack, innermost first. -/
def promptFrames : List Frame → List PromptId
  | []               => []
  | .prompt p :: F   => p :: promptFrames F
  | _ :: F           => promptFrames F

/-- Single-shot linear continuation cell `cLin(used?, slice)`. -/
structure ContCell where
  used  : Bool
  slice : List Frame

/-- CEK machine state `⟨e, F, S, K_cells⟩` or `Trap`. -/
inductive MachineState where
  | running
      (ctrl  : EExpr 0)
      (stack : List Frame)
      (store : Store)
      (conts : List ContCell)
  | trapped (t : Trap)

/-- The runtime cell produced by a linear allocation: a `unit` of linear modality, not yet
    consumed and not locked. -/
def linCell : RCell := ⟨.unit, Modality.lin, false, false⟩

/-- Append one linear cell to the active region `r` (no-op if `r` is not active). -/
def storeAllocLinear (S : Store) (r : Nat) : Store :=
  match S[r]? with
  | some (.active cells) => S.set r (.active (cells ++ [linCell]))
  | _ => S

/-- The runtime cell produced by a mutable-reference allocation `refNew`: a droppable (`l0`)
    payload cell, not yet consumed and not locked.  The payload is the initial value of the
    reference. -/
def refCell (v : EVal 0) : RCell := ⟨v, Modality.aff, false, false⟩

/-- Append one `l0` reference cell holding `v` to the active region `r` (no-op if `r` is not
    active).  This is the store effect of `refNew`: the fresh cell sits at index
    `cells.length` of the region, which is exactly the location the step hands back. -/
def storeAllocRef (S : Store) (r : Nat) (v : EVal 0) : Store :=
  match S[r]? with
  | some (.active cells) => S.set r (.active (cells ++ [refCell v]))
  | _ => S

/-- Mark the cell addressed by `l` as consumed (no-op if the address does not resolve). -/
def storeConsumeLinear (S : Store) (l : Loc) : Store :=
  match S[l.regId]? with
  | some (.active cells) =>
      match cells[l.cellId]? with
      | some c => S.set l.regId (.active (cells.set l.cellId { c with consumed := true }))
      | none => S
  | _ => S

/-- Mark the continuation cell `k` as used: the single-shot discipline is recorded in the cell
    itself, so a second resumption of the same handle is observable (and traps). -/
def contMarkUsed : List ContCell → ContId → List ContCell
  | [], _ => []
  | cell :: rest, 0 => { cell with used := true } :: rest
  | cell :: rest, k + 1 => cell :: contMarkUsed rest k

/-- Allocate a fresh continuation cell holding the captured `slice`; its handle is
    `.contD K.length`, i.e. the position it occupies in the table. -/
def contAlloc (K : List ContCell) (slice : List Frame) : List ContCell :=
  K ++ [⟨false, slice⟩]

/-- Split a frame stack at its innermost prompt: the frames above the prompt form the captured
    slice and the prompt frame (with everything below it) stays in place.  With no prompt in
    scope the whole stack is captured, which makes capture total and hence always progressive;
    a *typed* configuration never captures without a prompt (see `RTyping`'s absent `capture`
    rule) so the fallback is only reachable from untyped states. -/
def contSplit : List Frame → List Frame × List Frame
  | [] => ([], [])
  | .prompt p :: rest => ([], .prompt p :: rest)
  | f :: rest =>
      match contSplit rest with
      | (sl, rest') => (f :: sl, rest')

/-- The slice parked in cell `k` (empty when the handle names no cell). -/
def contSliceOf (K : List ContCell) (k : ContId) : List Frame :=
  match K[k]? with
  | some cell => cell.slice
  | none => []

/-- CEK small-step transition relation (`formal.typ` Section 7). -/
inductive Step : MachineState → MachineState → Prop where
  | letPush {e1 : EExpr 0} {e2 : EExpr 1} {F S K} :
      Step (.running (.letReg e1 e2) F S K)
           (.running e1 (.letCont e2 :: F) S K)

  | letBind {v : EVal 0} {e2 : EExpr 1} {F S K} :
      Step (.running (.val v) (.letCont e2 :: F) S K)
           (.running (subst0 v e2) (.letMark S.length :: F) (S ++ [.active []]) K)

  | letExit {v : EVal 0} {i : Nat} {F S K} :
      (∀ cells, S[i]? = some (.active cells) → hasUnconsumedLinR cells = false) →
      Step (.running (.val v) (.letMark i :: F) S K)
           (.running (.val v) F (storeFree S i) K)

  | appBeta {e : EExpr 1} {v : EVal 0} {F S K} :
      Step (.running (.app (.lam e) v) F S K)
           (.running (subst0 v e) F S K)

  | appRecBeta {e : EExpr 1} {v : EVal 0} {F S K} :
      Step (.running (.app (.recLam e) v) F S K)
           (.running (.letReg (subst0 (.recLam e) e) (.app (.var 0) (renETerm Fin.succ v))) F S K)

  | splitPair {v1 v2 : EVal 0} {e : EExpr 2} {F S K} :
      Step (.running (.split (.pair v1 v2) e) F S K)
           (.running (subst00 v1 v2 e) F S K)

  | caseInl {v : EVal 0} {e1 e2 : EExpr 1} {F S K} :
      Step (.running (.case (.inl v) e1 e2) F S K)
           (.running (subst0 v e1) F S K)

  | caseInr {v : EVal 0} {e1 e2 : EExpr 1} {F S K} :
      Step (.running (.case (.inr v) e1 e2) F S K)
           (.running (subst0 v e2) F S K)

  | unrollRoll {v : EVal 0} {e : EExpr 1} {F S K} :
      Step (.running (.unroll (.roll v) e) F S K)
           (.running (subst0 v e) F S K)

  | projRefFst {l : Loc} {v1 v2 : EVal 0} {F S K} :
      storeLookup S l = .ok (.pair v1 v2) →
      Step (.running (.projRef true (.loc l)) F S K)
           (.running (.val v1) F S K)

  | projRefSnd {l : Loc} {v1 v2 : EVal 0} {F S K} :
      storeLookup S l = .ok (.pair v1 v2) →
      Step (.running (.projRef false (.loc l)) F S K)
           (.running (.val v2) F S K)

  /-- Resuming a single-shot continuation: the captured slice of the cell named by the handle
      is spliced back in front of the current stack, and the cell is marked used.  The rule
      requires the cell to still be unused, so it is disjoint from `resumeReentered`.  The
      single-shot `used` flag is recorded in the table and constrained by the configuration
      invariant `ContAccounting` (see `Proofs/MainSoundness.lean`). -/
  | resumeContD {k : ContId} {beta : ActionId} {v : EVal 0} {F S K} {cell : ContCell} :
      K[k]? = some cell →
      cell.used = false →
      Step (.running (.resume (.contD k) beta v) F S K)
           (.running (.val v) (contSliceOf K k ++ F) S (contMarkUsed K k))

  /-- Re-entering an already-used single-shot continuation handle is a trap. -/
  | resumeReentered {k : ContId} {beta : ActionId} {v : EVal 0} {F S K} {cell : ContCell} :
      K[k]? = some cell →
      cell.used = true →
      Step (.running (.resume (.contD k) beta v) F S K)
           (.trapped .reentered)

  /-- Resuming a handle that names no cell is the dangling-continuation trap.  A typed,
      exactly-accounted configuration never reaches this rule, but keeping it explicit makes
      `Step` total on resumes, so progress has no missing branch. -/
  | resumeDangled {k : ContId} {beta : ActionId} {v : EVal 0} {F S K} :
      K[k]? = none →
      Step (.running (.resume (.contD k) beta v) F S K)
           (.trapped .dangled)

  /-- Delimited capture: the frames above the innermost prompt are moved into a fresh
      single-shot cell and the configuration continues with the handle `.contD K.length`. -/
  | captureOk {F S K} :
      Step (.running (.capture) F S K)
           (.running (.val (.contD K.length)) (contSplit F).2 S
             (contAlloc K (contSplit F).1))

  | getOk {l : Loc} {v : EVal 0} {F S K} :
      storeLookup S l = .ok v →
      Step (.running (.get (.loc l)) F S K)
           (.running (.val v) F S K)

  | getDangled {l : Loc} {F S K} :
      storeLookup S l = .freed ∨ storeLookup S l = .oob →
      Step (.running (.get (.loc l)) F S K)
           (.trapped .dangled)

  | replaceOk {l : Loc} {vOld vNew : EVal 0} {F S K} :
      storeLookup S l = .ok vOld →
      Step (.running (.replace (.loc l) vNew) F S K)
           (.running (.val vOld) F (storeUpdate S l vNew) K)

  | replaceDangled {l : Loc} {vNew : EVal 0} {F S K} :
      storeLookup S l = .freed ∨ storeLookup S l = .oob →
      Step (.running (.replace (.loc l) vNew) F S K)
           (.trapped .dangled)

  | withAlgPassEnter {vAlg : EVal 0} {e : EExpr 1} {F S K} :
      Step (.running (.withAlgPass vAlg e) F S K)
           (.running (subst0 vAlg e) F S K)

  | withAlgActEnter {e : EExpr 1} {F S K} :
      Step (.running (.withAlgAct .algAct e) F S K)
           (.running (subst0 (.contP S.length) e) (.prompt S.length :: F) (S ++ [.active []]) K)

  | promptReturn {v : EVal 0} {p : PromptId} {F S K} :
      (∀ cells, S[p]? = some (.active cells) → hasUnconsumedLinR cells = false) →
      Step (.running (.val v) (.prompt p :: F) S K)
           (.running (.val v) F (storeFree S p) K)

  /-- Exiting a `let` region that still holds an undischarged linear (`l1`) cell
      leaks it: the machine traps. -/
  | letExitLeaked {v : EVal 0} {i : Nat} {cells : List RCell} {F S K} :
      S[i]? = some (.active cells) →
      hasUnconsumedLinR cells = true →
      Step (.running (.val v) (.letMark i :: F) S K) (.trapped .leaked)

  /-- Prompt return with an undischarged linear (`l1`) cell in the region: leak trap. -/
  | promptReturnLeaked {v : EVal 0} {p : PromptId} {cells : List RCell} {F S K} :
      S[p]? = some (.active cells) →
      hasUnconsumedLinR cells = true →
      Step (.running (.val v) (.prompt p :: F) S K) (.trapped .leaked)

  /-- Recursive fixed point: `fix (λx. e)` unfolds one step to `e[x := recLam e]`.  The
      substituted value is the *recursive closure* `recLam e`, whose body may refer to the
      fixed point through its bound variable; this is the ANF form of `fix f = f (fix f)`,
      where the recursive occurrence is a value of the fixed-point type. -/
  | fixBeta {e : EExpr 1} {F S K} :
      Step (.running (.fix (.lam e)) F S K)
           (.running (subst0 (.recLam e) e) F S K)

  /-- Recursive fixed point applied to a recursive closure `recLam e : a → a`:
      unfold `recLam e` one step in a `letReg` and apply `fix` to its result,
      mirroring `appRecBeta`. -/
  | fixRecBeta {e : EExpr 1} {F S K} :
      Step (.running (.fix (.recLam e)) F S K)
           (.running (.letReg (subst0 (.recLam e) e) (.fix (.var 0))) F S K)

  /-- Mutable reference allocation: append a fresh droppable (`l0`) cell holding `v` to the
      active region `r` and yield its location `⟨r, cells.length⟩`. -/
  | refNewOk {r : Nat} {v : EVal 0} {cells : List RCell} {F S K} :
      S[r]? = some (.active cells) →
      Step (.running (.refNew r v) F S K)
           (.running (.val (.loc ⟨r, cells.length⟩)) F (storeAllocRef S r v) K)

  /-- Allocation into a region that is freed or absent: the dangling-region trap. -/
  | refNewDangled {r : Nat} {v : EVal 0} {F S K} :
      S[r]? = some .freed ∨ S[r]? = none →
      Step (.running (.refNew r v) F S K) (.trapped .dangled)

  /-- Linear allocation: append a fresh linear cell to the active region `r`. -/
  | allocLinOk {r : Nat} {cells : List RCell} {F S K} :
      S[r]? = some (.active cells) →
      Step (.running (.allocLin r) F S K)
           (.running (.val (.loc ⟨r, cells.length⟩)) F (storeAllocLinear S r) K)

  /-- Allocation into a region that is freed or absent: dangling-region trap. -/
  | allocLinDangled {r : Nat} {F S K} :
      S[r]? = some .freed ∨ S[r]? = none →
      Step (.running (.allocLin r) F S K) (.trapped .dangled)

  /-- Consuming an active, unconsumed, unlocked linear cell. -/
  | consumeLinOk {l : Loc} {cells : List RCell} {c : RCell} {F S K} :
      S[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some c →
      c.consumed = false →
      c.locked = false →
      Step (.running (.consumeLin (.loc l)) F S K)
           (.running (.val (.unit : EVal 0)) F (storeConsumeLinear S l) K)

  /-- Consuming through a dangling location (absent region, freed region, or out-of-bounds cell):
      dangling-region trap. -/
  | consumeLinDangled {l : Loc} {F S K} :
      (S[l.regId]? = none ∨ S[l.regId]? = some .freed ∨
        (∃ cells, S[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = none)) →
      Step (.running (.consumeLin (.loc l)) F S K) (.trapped .dangled)

  /-- Consuming an already locked cell is a double-use: leak trap. -/
  | consumeLinLeaked {l : Loc} {cells : List RCell} {c : RCell} {F S K} :
      S[l.regId]? = some (.active cells) → cells[l.cellId]? = some c → c.locked = true →
      Step (.running (.consumeLin (.loc l)) F S K) (.trapped .leaked)

  /-- Double-consuming an already-consumed linear cell: reentered trap. -/
  | consumeLinConsumed {l : Loc} {cells : List RCell} {c : RCell} {F S K} :
      S[l.regId]? = some (.active cells) → cells[l.cellId]? = some c →
      c.locked = false → c.consumed = true →
      Step (.running (.consumeLin (.loc l)) F S K) (.trapped .reentered)

/-- Reflexive-transitive closure of `Step`. -/
inductive StepStar : MachineState → MachineState → Prop where
  | refl (st : MachineState) : StepStar st st
  | tail {st1 st2 st3 : MachineState} : Step st1 st2 → StepStar st2 st3 → StepStar st1 st3
/-- A machine state is final (successfully terminated with a closed value and empty stack). -/
def MachineState.isFinal : MachineState → Prop
  | .running (.val _) [] _ _ => True
  | _ => False

/-- A machine state is trapped. -/
def MachineState.isTrapped : MachineState → Prop
  | .trapped _ => True
  | _ => False

end Irinquia
