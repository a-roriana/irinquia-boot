import Modality
import Region
import Protocol
import Semantics

/-!
# Layer 1.5 Modality, Linearity & Single-Shot Protocol Continuation Runtime

Self-contained small-step runtime calculus extending the region-safety model of
`Runtime.lean` with:
1. Modality-annotated values and references (`Modality.Lower` `l0`/`l1`,
   `Modality.Upper` `u0`/`ueps`/`u1`/`uomega`);
2. Linear resource (`l1`) allocation, consumption, and region-exit leak checks
   (`.trapped .leaked`) backed by global linear obligation accounting (`NoDup`
   partition across control expression and evaluation stack);
3. Single-shot linear continuation table (`LContCell` with `used : Bool`,
   captured frame slice, and `ProtoSchema` Dual state `qD`) with explicit
   re-entry traps (`.trapped .reentered`) and `CleanupOblig.mustCleanup`
   drop traps (`.trapped .leaked`).
-/

namespace Irinquia

/-- Modality- and protocol-indexed runtime types. -/
inductive LTy where
  | unit
  | prod   (a b : LTy)
  | linRes (r : Nat)
  | ref    (r : Nat) (m : Modality) (a : LTy)
  | contD  (k : ContId) (cBound : Nat) (bRet : LTy)
  deriving DecidableEq, Repr

/-- Decidable region well-formedness: `a` only mentions regions `< bound`. -/
def LTy.wfB (bound : Nat) : LTy → Bool
  | .unit          => true
  | .prod a b      => a.wfB bound && b.wfB bound
  | .linRes r      => decide (r < bound)
  | .ref r _ a     => decide (r < bound) && a.wfB (r + 1)
  | .contD _ cb b  => decide (cb ≤ bound) && b.wfB bound

def LTy.wf (bound : Nat) (a : LTy) : Prop :=
  a.wfB bound = true

/-- Intrinsic modality of a runtime type (linear resources & single-shot
    continuations carry `l1`/`u1`; references carry their modality `m`). -/
def LTy.modality : LTy → Modality
  | .unit         => Modality.any
  | .prod a b     => Modality.meet a.modality b.modality
  | .linRes _     => Modality.lin
  | .ref _ m _    => m
  | .contD _ _ _  => Modality.lin

/-- Closed runtime values for the Layer 1.5 modality/protocol machine. -/
inductive LVal where
  | unit
  | pair  (v1 v2 : LVal)
  | loc   (l : Loc)
  | contD (k : ContId)
  deriving DecidableEq, Repr

/-- Closed runtime expressions for the Layer 1.5 modality/protocol machine. -/
inductive LExpr where
  | val        (v : LVal)
  | seq        (e1 e2 : LExpr)
  | newRegion  (body : LExpr)
  | allocLin   (r : Nat)
  | consumeLin (v : LVal)
  | get        (v : LVal)
  | replace    (v1 v2 : LVal)
  | resume     (vK : LVal) (beta : ActionId) (v : LVal)
  | dropCont   (vK : LVal)
  deriving DecidableEq, Repr

/-- Evaluation stack frames. -/
inductive LFrame where
  | seqCont (e2 : LExpr)
  | letMark (regId : Nat)
  deriving DecidableEq, Repr

/-- Runtime store cell carrying modality, consumption flag (`l1`), and exclusive lock (`aff`). -/
structure LCell where
  val      : LVal
  mod      : Modality
  consumed : Bool
  locked   : Bool
  deriving DecidableEq, Repr

/-- Region store state: active cell list or freed region. -/
inductive LRegState where
  | active (cells : List LCell)
  | freed
  deriving DecidableEq, Repr

abbrev LStore := List LRegState

/-- 3-way store cell lookup. -/
inductive LLookupResult where
  | ok (cell : LCell)
  | freed
  | oob
  deriving DecidableEq, Repr

def lStoreLookup (S : LStore) (l : Loc) : LLookupResult :=
  match S[l.regId]? with
  | none => .oob
  | some .freed => .freed
  | some (.active cells) =>
      match cells[l.cellId]? with
      | some c => .ok c
      | none => .oob

def lStoreFree (S : LStore) (regId : Nat) : LStore :=
  S.set regId .freed

def lStoreUpdate (S : LStore) (l : Loc) (c : LCell) : LStore :=
  match S[l.regId]? with
  | some (.active cells) => S.set l.regId (.active (cells.set l.cellId c))
  | _ => S

def lStoreAlloc (S : LStore) (regId : Nat) (c : LCell) : LStore :=
  match S[regId]? with
  | some (.active cells) => S.set regId (.active (cells ++ [c]))
  | _ => S

/-- Decidable check: a region cell list has an undischarged linear (`l1`) obligation. -/
def hasUnconsumedLin (cells : List LCell) : Bool :=
  cells.any (fun c => decide (c.mod.lower = .l1) && !c.consumed)

/-- Single-shot continuation cell paired with its bipartite `ProtoSchema` state. -/
structure LContCell where
  used  : Bool
  proto : ProtoSchema LTy
  qD    : Fin proto.nD
  bRet  : LTy
  slice : List LFrame

def lContMarkUsed (K : List LContCell) (k : ContId) : List LContCell :=
  match K[k]? with
  | some cell => K.set k { cell with used := true }
  | none => K

/-- Layer 1.5 CEK machine configuration `⟨e, F, S, K⟩` or `Trap`. -/
inductive LState where
  | running
      (ctrl  : LExpr)
      (stack : List LFrame)
      (store : LStore)
      (conts : List LContCell)
  | trapped (t : Trap)

def LState.isFinal : LState → Prop
  | .running (.val _) [] _ _ => True
  | _ => False

def LState.isTrapped : LState → Prop
  | .trapped _ => True
  | _ => False

/-- Small-step transition relation `LStep` with explicit rules for all three traps:
    `.dangled`, `.leaked`, and `.reentered`. -/
inductive LStep : LState → LState → Prop where
  | seqPush {e1 e2 : LExpr} {F S K} :
      LStep (.running (.seq e1 e2) F S K)
            (.running e1 (.seqCont e2 :: F) S K)

  | seqNext {v : LVal} {e2 : LExpr} {F S K} :
      LStep (.running (.val v) (.seqCont e2 :: F) S K)
            (.running e2 F S K)

  | regionEnter {body : LExpr} {F S K} :
      LStep (.running (.newRegion body) F S K)
            (.running body (.letMark S.length :: F) (S ++ [.active []]) K)

  | regionExitOk {v : LVal} {i : Nat} {cells : List LCell} {F S K} :
      S[i]? = some (.active cells) →
      hasUnconsumedLin cells = false →
      LStep (.running (.val v) (.letMark i :: F) S K)
            (.running (.val v) F (lStoreFree S i) K)

  | regionExitLeaked {v : LVal} {i : Nat} {cells : List LCell} {F S K} :
      S[i]? = some (.active cells) →
      hasUnconsumedLin cells = true →
      LStep (.running (.val v) (.letMark i :: F) S K)
            (.trapped .leaked)

  | allocLinOk {r : Nat} {cells : List LCell} {F S K} :
      S[r]? = some (.active cells) →
      LStep (.running (.allocLin r) F S K)
            (.running (.val (.loc ⟨r, cells.length⟩)) F
              (lStoreAlloc S r ⟨.unit, Modality.lin, false, false⟩) K)

  | allocLinDangled {r : Nat} {F S K} :
      S[r]? = some .freed ∨ S[r]? = none →
      LStep (.running (.allocLin r) F S K)
            (.trapped .dangled)

  | consumeLinOk {l : Loc} {c : LCell} {F S K} :
      lStoreLookup S l = .ok c →
      c.consumed = false →
      LStep (.running (.consumeLin (.loc l)) F S K)
            (.running (.val .unit) F (lStoreUpdate S l { c with consumed := true }) K)

  | consumeLinReentered {l : Loc} {c : LCell} {F S K} :
      lStoreLookup S l = .ok c →
      c.consumed = true →
      LStep (.running (.consumeLin (.loc l)) F S K)
            (.trapped .reentered)

  | consumeLinDangled {l : Loc} {F S K} :
      lStoreLookup S l = .freed ∨ lStoreLookup S l = .oob →
      LStep (.running (.consumeLin (.loc l)) F S K)
            (.trapped .dangled)

  | getOk {l : Loc} {c : LCell} {F S K} :
      lStoreLookup S l = .ok c →
      c.consumed = false →
      LStep (.running (.get (.loc l)) F S K)
            (.running (.val c.val) F S K)

  | getDangled {l : Loc} {F S K} :
      lStoreLookup S l = .freed ∨ lStoreLookup S l = .oob →
      LStep (.running (.get (.loc l)) F S K)
            (.trapped .dangled)

  | replaceOk {l : Loc} {c : LCell} {vNew : LVal} {F S K} :
      lStoreLookup S l = .ok c →
      c.consumed = false →
      LStep (.running (.replace (.loc l) vNew) F S K)
            (.running (.val c.val) F (lStoreUpdate S l { c with val := vNew }) K)

  | replaceDangled {l : Loc} {vNew : LVal} {F S K} :
      lStoreLookup S l = .freed ∨ lStoreLookup S l = .oob →
      LStep (.running (.replace (.loc l) vNew) F S K)
            (.trapped .dangled)

  | resumeOk {k : ContId} {beta : ActionId} {v : LVal} {cell : LContCell}
      {hAct : beta < cell.proto.nActD cell.qD} {qP' : Fin cell.proto.nP} {F S K} :
      K[k]? = some cell →
      cell.used = false →
      cell.proto.deltaD cell.qD ⟨beta, hAct⟩ = .inl qP' →
      LStep (.running (.resume (.contD k) beta v) F S K)
            (.running (.val v) (cell.slice ++ F) S (lContMarkUsed K k))

  | resumeFinOk {k : ContId} {beta : ActionId} {v : LVal} {cell : LContCell}
      {hAct : beta < cell.proto.nActD cell.qD} {exitIdx : Nat} {F S K} :
      K[k]? = some cell →
      cell.used = false →
      cell.proto.deltaD cell.qD ⟨beta, hAct⟩ = .inr exitIdx →
      LStep (.running (.resume (.contD k) beta v) F S K)
            (.running (.val v) F S (lContMarkUsed K k))

  | resumeReentered {k : ContId} {beta : ActionId} {v : LVal} {cell : LContCell} {F S K} :
      K[k]? = some cell →
      cell.used = true →
      LStep (.running (.resume (.contD k) beta v) F S K)
            (.trapped .reentered)

  | dropContOk {k : ContId} {cell : LContCell} {F S K} :
      K[k]? = some cell →
      cell.used = false →
      cell.proto.obligD cell.qD = .droppable →
      LStep (.running (.dropCont (.contD k)) F S K)
            (.running (.val .unit) F S (lContMarkUsed K k))

  | dropContLeaked {k : ContId} {cell : LContCell} {F S K} :
      K[k]? = some cell →
      cell.used = false →
      cell.proto.obligD cell.qD = .mustCleanup →
      LStep (.running (.dropCont (.contD k)) F S K)
            (.trapped .leaked)

  | dropContReentered {k : ContId} {cell : LContCell} {F S K} :
      K[k]? = some cell →
      cell.used = true →
      LStep (.running (.dropCont (.contD k)) F S K)
            (.trapped .reentered)

/-- Reflexive-transitive closure of `LStep`. -/
inductive LStepStar : LState → LState → Prop where
  | refl (st : LState) : LStepStar st st
  | tail {st1 st2 st3 : LState} : LStep st1 st2 → LStepStar st2 st3 → LStepStar st1 st3

/-! ## Store, Continuation Table & Ownership-Indexed Configuration Typing -/

/-- Store typing entry for a single cell. -/
structure LCellTy where
  ty       : LTy
  mod      : Modality
  consumed : Bool
  locked   : Bool
  deriving DecidableEq, Repr

inductive LRegTy where
  | active (cells : List LCellTy)
  | freed
  deriving DecidableEq, Repr

abbrev LStoreTy := List LRegTy

def lStoreTyFree (ST : LStoreTy) (regId : Nat) : LStoreTy :=
  ST.set regId .freed

def lStoreTyUpdate (ST : LStoreTy) (l : Loc) (ct : LCellTy) : LStoreTy :=
  match ST[l.regId]? with
  | some (.active cells) => ST.set l.regId (.active (cells.set l.cellId ct))
  | _ => ST

def lStoreTyAlloc (ST : LStoreTy) (regId : Nat) (ct : LCellTy) : LStoreTy :=
  match ST[regId]? with
  | some (.active cells) => ST.set regId (.active (cells ++ [ct]))
  | _ => ST

/-- Continuation table typing entry. -/
structure LContTy where
  used   : Bool
  cBound : Nat
  proto  : ProtoSchema LTy
  qD     : Fin proto.nD
  bRet   : LTy

abbrev LContEnv := List LContTy

def lContEnvMarkUsed (KT : LContEnv) (k : ContId) : LContEnv :=
  match KT[k]? with
  | some ct => KT.set k { ct with used := true }
  | none => KT

/-- Every active region in `ST` has index `< bound`. -/
def LActiveBelow (bound : Nat) (ST : LStoreTy) : Prop :=
  ∀ j cells, ST[j]? = some (.active cells) → j < bound

/-- No region in `[lo, hi)` is active in `ST`. -/
def LFreedRange (lo hi : Nat) (ST : LStoreTy) : Prop :=
  ∀ j cells, lo ≤ j → j < hi → ST[j]? ≠ some (.active cells)

/-- Predicate: `l` is an active, unconsumed `l1` linear cell in `ST`. -/
def IsUnconsumedLin (ST : LStoreTy) (l : Loc) : Prop :=
  ∃ cells ct, ST[l.regId]? = some (.active cells) ∧
    cells[l.cellId]? = some ct ∧ ct.mod.lower = .l1 ∧ ct.consumed = false

/-- Global linear obligation accounting: `O` contains *exactly* the unconsumed `l1`
    locations in `ST` with no duplicates. -/
def LinAccounting (ST : LStoreTy) (O : List Loc) : Prop :=
  O.Nodup ∧ ∀ l, IsUnconsumedLin ST l ↔ l ∈ O

/-- Global single-shot continuation ownership: `C` contains every unused
    continuation handle in `KT` with no duplicates. -/
def ContAccounting (KT : LContEnv) (C : List ContId) : Prop :=
  C.Nodup ∧ ∀ k ct, KT[k]? = some ct → ct.used = false → k ∈ C

/-- Store evolution preserving active regions `< bound`, `l0` reference cells `< bound`,
    owned unconsumed `l1` cells in `O`, and never resurrecting freed regions `< bound`. -/
def StoreMono (bound : Nat) (O : List Loc) (ST ST' : LStoreTy) : Prop :=
  (∀ j cells, j < bound → ST[j]? = some (LRegTy.active cells) →
    ∃ cells', ST'[j]? = some (LRegTy.active cells') ∧
      ∀ (c : Nat) (ct : LCellTy), cells[c]? = some ct → ct.mod.lower = .l0 → cells'[c]? = some ct) ∧
  (∀ l, l ∈ O → l.regId < bound →
    ∀ cells (ct : LCellTy), ST[l.regId]? = some (LRegTy.active cells) → cells[l.cellId]? = some ct →
      ct.mod = Modality.lin → ct.consumed = false →
      ∃ cells', ST'[l.regId]? = some (LRegTy.active cells') ∧ cells'[l.cellId]? = some ct) ∧
  (∀ j cells, j < bound → ST'[j]? = some (LRegTy.active cells) →
    ∃ cells0, ST[j]? = some (LRegTy.active cells0))

/-- Continuation table evolution preserving all owned handles in `C`. -/
def ContMono (C : List ContId) (KT KT' : LContEnv) : Prop :=
  ∀ k, k ∈ C → KT'[k]? = KT[k]?

/-- Ownership-indexed value typing `ST; KT; bound ⊢_v v : A | (O, C)`:
    `O` lists the linear `l1` locations owned by `v`, and `C` lists the
    single-shot continuation handles owned by `v`. -/
inductive LValTyping :
    LStoreTy → LContEnv → Nat → LVal → LTy → List Loc → List ContId → Prop where
  | vUnit {ST KT bound} :
      LValTyping ST KT bound .unit .unit [] []

  | vPair {ST KT bound v1 v2 a b O1 O2 C1 C2} :
      LValTyping ST KT bound v1 a O1 C1 →
      LValTyping ST KT bound v2 b O2 C2 →
      LValTyping ST KT bound (.pair v1 v2) (.prod a b) (O1 ++ O2) (C1 ++ C2)

  | vLinLoc {ST KT bound l cells ct} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some ct →
      ct.mod = Modality.lin →
      ct.consumed = false →
      LValTyping ST KT bound (.loc l) (.linRes l.regId) [l] []

  | vRefLoc {ST KT bound l cells ct m} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some ct →
      ct.mod.lower = .l0 →
      ct.consumed = false →
      ct.ty.wf (l.regId + 1) →
      Modality.sat ct.mod m = true →
      LValTyping ST KT bound (.loc l) (.ref l.regId m ct.ty) [] []

  | vContD {ST KT bound k ct} :
      KT[k]? = some ct →
      ct.used = false →
      ct.cBound ≤ bound →
      ct.bRet.wf bound →
      LValTyping ST KT bound (.contD k) (.contD k ct.cBound ct.bRet) [] [k]

/-- Ownership-indexed expression typing `ST; KT; bound ⊢_e e : A | (O, C)`. -/
inductive LExprTyping :
    LStoreTy → LContEnv → Nat → LExpr → LTy → List Loc → List ContId → Prop where
  | eVal {ST KT bound v a O C} :
      LValTyping ST KT bound v a O C →
      LExprTyping ST KT bound (.val v) a O C

  | eSeq {ST KT bound e1 e2 a b O1 O2 C1 C2} :
      LExprTyping ST KT bound e1 a O1 C1 →
      a.modality.lower = .l0 →
      LExprTyping ST KT bound e2 b O2 C2 →
      LExprTyping ST KT bound (.seq e1 e2) b (O1 ++ O2) (C1 ++ C2)

  | eNewRegion {ST KT bound body b O C} :
      b.wf bound →
      (∀ l ∈ O, l.regId < bound) →
      (∀ k ∈ C, ∀ ct, KT[k]? = some ct → ct.cBound ≤ bound) →
      (∀ (ST' : LStoreTy) (KT' : LContEnv) (i : Nat),
        bound ≤ i →
        i = ST'.length →
        StoreMono bound O ST ST' →
        ContMono C KT KT' →
        LExprTyping (ST' ++ [.active []]) KT' (i + 1) body b O C) →
      LExprTyping ST KT bound (.newRegion body) b O C

  | eAllocLin {ST KT bound r cells} :
      r < bound →
      ST[r]? = some (.active cells) →
      LExprTyping ST KT bound (.allocLin r) (.linRes r) [] []

  | eConsumeLin {ST KT bound v r O C} :
      LValTyping ST KT bound v (.linRes r) O C →
      LExprTyping ST KT bound (.consumeLin v) .unit O C

  | eGet {ST KT bound v r m a} :
      LValTyping ST KT bound v (.ref r m a) [] [] →
      Upper.le .ueps m.upper = true →
      LExprTyping ST KT bound (.get v) a [] []

  | eReplace {ST KT bound v1 v2 r a} :
      LValTyping ST KT bound v1 (.ref r Modality.aff a) [] [] →
      LValTyping ST KT bound v2 a [] [] →
      a.wf (r + 1) →
      a.modality.lower = .l0 →
      LExprTyping ST KT bound (.replace v1 v2) a [] []

  | eResume {ST KT bound vK k beta v ct O_v C_v} :
      LValTyping ST KT bound vK (.contD k ct.cBound ct.bRet) [] [k] →
      KT[k]? = some ct →
      ct.used = false →
      (hAct : beta < ct.proto.nActD ct.qD) →
      LValTyping ST KT bound v (ct.proto.payloadD ct.qD ⟨beta, hAct⟩) O_v C_v →
      ct.proto.payloadD ct.qD ⟨beta, hAct⟩ = ct.bRet →
      LExprTyping ST KT bound (.resume vK beta v) ct.bRet O_v (k :: C_v)

  | eDropCont {ST KT bound vK k ct} :
      LValTyping ST KT bound vK (.contD k ct.cBound ct.bRet) [] [k] →
      KT[k]? = some ct →
      ct.used = false →
      ct.proto.obligD ct.qD = .droppable →
      LExprTyping ST KT bound (.dropCont vK) .unit [] [k]

/-- Store well-typedness `ST; KT ⊨ S`: stored payloads are droppable (`O = []`, `C = []`)
    and match `ST` in modality, consumption flag, lock flag, and region bound. -/
def LStoreOk (ST : LStoreTy) (KT : LContEnv) (S : LStore) : Prop :=
  S.length = ST.length ∧
  ∀ j, match ST[j]?, S[j]? with
    | none, none => True
    | some LRegTy.freed, some LRegState.freed => True
    | some (LRegTy.active ctys), some (LRegState.active cells) =>
        cells.length = ctys.length ∧
        ∀ (c : Nat) (ct : LCellTy) (cell : LCell),
          ctys[c]? = some ct → cells[c]? = some cell →
          cell.mod = ct.mod ∧
          cell.consumed = ct.consumed ∧
          cell.locked = ct.locked ∧
          ct.ty.wf (j + 1) ∧
          LValTyping ST KT (j + 1) cell.val ct.ty [] []
    | _, _ => False

/-- Ownership-indexed evaluation stack typing `ST; KT; bound ⊢ F : A ⇒ B | (O, C)`. -/
inductive LStackTyping (ST : LStoreTy) (KT : LContEnv) :
    Nat → List LFrame → LTy → LTy → List Loc → List ContId → Prop where
  | sNil {bound a} :
      LStackTyping ST KT bound [] a a [] []

  | sSeqCont {bound e2 F a b1 b O2 O_F C2 C_F} :
      a.modality.lower = .l0 →
      LExprTyping ST KT bound e2 b1 O2 C2 →
      LStackTyping ST KT bound F b1 b O_F C_F →
      LStackTyping ST KT bound (.seqCont e2 :: F) a b (O2 ++ O_F) (C2 ++ C_F)

  | sLetMark {outerBound i cells F a b O_F C_F} :
      outerBound ≤ i →
      i < ST.length →
      ST[i]? = some (.active cells) →
      LFreedRange outerBound i ST →
      a.wf outerBound →
      LStackTyping ST KT outerBound F a b O_F C_F →
      LStackTyping ST KT (i + 1) (.letMark i :: F) a b O_F C_F

/-- Covariant typing for captured continuation slices `ST; KT; bound ⊢_slice slice : A ⇒ B`
    (droppable, non-owning continuation frames spliced onto the stack upon `resume`). -/
inductive LSliceTyping (ST : LStoreTy) (KT : LContEnv) (bound : Nat) :
    List LFrame → LTy → LTy → Prop where
  | slNil {a} :
      LSliceTyping ST KT bound [] a a

  | slSeqCont {e2 slice a b1 b} :
      a.modality.lower = .l0 →
      LExprTyping ST KT bound e2 b1 [] [] →
      LSliceTyping ST KT bound slice b1 b →
      LSliceTyping ST KT bound (.seqCont e2 :: slice) a b

/-- Continuation table well-typedness `ST; KT ⊨ K`: every unused cell's
    captured slice is well-typed at its own prompt region bound `ct.cBound`. -/
def LContOk (ST : LStoreTy) (KT : LContEnv) (K : List LContCell) : Prop :=
  K.length = KT.length ∧
  ∀ (k : ContId), match KT[k]?, K[k]? with
    | none, none => True
    | some ct, some cell =>
        cell.used = ct.used ∧
        cell.proto = ct.proto ∧
        HEq cell.qD ct.qD ∧
        cell.bRet = ct.bRet ∧
        (ct.used = false → LSliceTyping ST KT ct.cBound cell.slice ct.bRet ct.bRet)
    | _, _ => False

/-- Closed Layer 1.5 configuration typing `⊢ st : B` combining region bounds,
    store/continuation well-typedness, and global linear/single-shot accounting. -/
inductive LConfigTyping : LState → LTy → Prop where
  | mk {e : LExpr} {F : List LFrame} {S : LStore} {K : List LContCell}
       {ST : LStoreTy} {KT : LContEnv} {bound : Nat} {a b : LTy}
       {O_e O_F : List Loc} {C_e C_F : List ContId} :
      bound ≤ ST.length →
      LActiveBelow bound ST →
      LStoreOk ST KT S →
      LContOk ST KT K →
      LExprTyping ST KT bound e a O_e C_e →
      LStackTyping ST KT bound F a b O_F C_F →
      LinAccounting ST (O_e ++ O_F) →
      ContAccounting KT (C_e ++ C_F) →
      LConfigTyping (.running e F S K) b

end Irinquia
