import Semantics

/-!
# Runtime Configuration Typing (Store, Stack & CEK Machine)

Clean Agda-style runtime typing for the erased CEK machine (`Semantics.lean`),
tracking stack-disciplined region bounds so that `letExit` / `promptReturn`
freeing preserves store, value, and stack well-typedness without dangling pointers.
-/

namespace Irinquia

/-- Runtime ground types with explicit region bounds on closures (`arrow`) and
    live region IDs on references (`ref`) and prompts (`contP`). -/
inductive RTy where
  | unit
  | bot
  | prod    (a b : RTy)
  | sum     (a b : RTy)
  | arrow   (r : Nat) (a b : RTy)
  | ref     (r : Nat) (a : RTy)
  | algPass (a : RTy)
  | algAct  (bRet : RTy)
  | contP   (p : PromptId)
  /-- Recursive (iso-recursive, erased) type `μa.A`: `roll`/`unroll` fold and unfold it. -/
  | mu      (a : RTy)
  /-- Linear continuation handle `cont_D(k)` abbreviated at the payload/return type `a`. -/
  | contD   (k : ContId) (a : RTy)
  /-- Capability type of a fresh linear (`l1`) cell living in region `r`.  A location of
      this type is the *only* way to consume the cell, so the obligation cannot be
      duplicated. -/
  | linRes  (r : Nat)
  deriving DecidableEq, Repr

/-- Decidable check: runtime type `A` only mentions regions strictly below `bound`. -/
def RTy.wfB (bound : Nat) : RTy → Bool
  | .unit        => true
  | .bot         => true
  | .prod a b    => a.wfB bound && b.wfB bound
  | .sum a b     => a.wfB bound && b.wfB bound
  | .arrow r a b => decide (r ≤ bound) && a.wfB r && b.wfB r
  | .ref r a     => decide (r < bound) && a.wfB (r + 1)
  | .algPass a   => a.wfB bound
  | .algAct bRet => bRet.wfB bound
  | .contP p     => decide (p < bound)
  | .mu a        => a.wfB bound
  | .contD _ a   => a.wfB bound
  | .linRes r    => decide (r < bound)

/-- Prop wrapper: `A` only mentions regions strictly below `bound`. -/
def RTy.wf (bound : Nat) (a : RTy) : Prop :=
  a.wfB bound = true

/-- Runtime typing context for `n` value variables (`none` = region-inaccessible). -/
abbrev RCtx (n : Nat) := Fin n → Option RTy

def RCtx.empty : RCtx 0 := Fin.elim0

def RCtx.extend {n : Nat} (a : RTy) (Γ : RCtx n) : RCtx (n + 1) :=
  Fin.cases (some a) Γ

/-- Filter context to variables whose types are well-formed at region bound `r`
    (runtime analogue of `CapturesWf`). -/
def RCtx.filterWf {n : Nat} (r : Nat) (Γ : RCtx n) : RCtx n :=
  fun x => match Γ x with
    | some a => if a.wfB r then some a else none
    | none => none

/-- Region store typing entry (1-to-1 with `RegionState` in `Semantics.lean`). -/
inductive RegTy where
  | active (cells : List RTy)
  | freed

abbrev StoreTy := List RegTy

def storeTyFree (ST : StoreTy) (regId : Nat) : StoreTy :=
  ST.set regId .freed

/-- Append one cell type to region `r` of a store typing (no-op when `r` is not active). -/
def storeTyAppendCell (ST : StoreTy) (r : Nat) (ty : RTy) : StoreTy :=
  match ST[r]? with
  | some (RegTy.active tys) => ST.set r (RegTy.active (tys ++ [ty]))
  | _ => ST

/-- Pointwise cell-level comparison of two region entries: active type lists may only grow
    at the end, freed stays freed, absent stays absent. -/
def CellListLe : Option RegTy → Option RegTy → Prop
  | some (RegTy.active tys), some (RegTy.active tys') =>
      tys.length ≤ tys'.length ∧ ∀ i, i < tys.length → tys'[i]? = tys[i]?
  | some RegTy.freed, some RegTy.freed => True
  | none, none => True
  | _, _ => False

/-- **Cell-level extension** of a store typing: same number of regions and every region
    entry only grows its cell-type list at the end.  This is the variance needed to type a
    store that gained a freshly allocated cell without retyping the surrounding program. -/
def STCellsLe (ST ST' : StoreTy) : Prop :=
  ST.length = ST'.length ∧ ∀ j, j < ST.length → CellListLe ST[j]? ST'[j]?

/-- Cell-level extension truncated to the regions below `bound`: only the region entries
    that are visible at `bound` need to be related.  This is the variance used by the
    allocation rules (`allocLin` appends a cell to a region below the bound) and it is
    implied by pointwise agreement below `bound`, so the region-append rules keep working
    unchanged. -/
def STCellsLeBelow (bound : Nat) (ST ST' : StoreTy) : Prop :=
  ∀ j, j < bound → CellListLe ST[j]? ST'[j]?

/-- Every active region in `ST` has index `< bound`. -/
def ActiveBelow (bound : Nat) (ST : StoreTy) : Prop :=
  ∀ j cells, ST[j]? = some (.active cells) → j < bound

/-- No region in `[lo, hi)` is active in `ST`. -/
def FreedRange (lo hi : Nat) (ST : StoreTy) : Prop :=
  ∀ j cells, lo ≤ j → j < hi → ST[j]? ≠ some (.active cells)

/-- Runtime typing judgment `ST; bound; Γ ⊢_s t : A` on erased `ETerm s n`. -/
inductive RTyping :
    StoreTy → Nat → {s : TermSort} → {n : Nat} → RCtx n → ETerm s n → RTy → Prop where
  -- Runtime values (`s = .val`)
  | rVar {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {x : Fin n} {a : RTy} :
      Γ x = some a →
      a.wf bound →
      RTyping ST bound Γ (.var x) a

  | rUnit {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} :
      RTyping ST bound Γ .unit .unit

  | rLoc {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {l : Loc} {cells : List RTy} {a : RTy} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some a →
      a.wf (l.regId + 1) →
      RTyping ST bound Γ (.loc l) (.ref l.regId a)

  | rLam {ST : StoreTy} {bound r n : Nat} {Γ : RCtx n} {a b : RTy} {e : EExpr (n + 1)} :
      r ≤ bound →
      a.wf r →
      b.wf r →
      RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ)) e b →
      RTyping ST bound Γ (.lam e) (.arrow r a b)

  | rPair {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v1 v2 : EVal n} {a b : RTy} :
      RTyping ST bound Γ v1 a →
      RTyping ST bound Γ v2 b →
      RTyping ST bound Γ (.pair v1 v2) (.prod a b)

  | rInl {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a b : RTy} :
      RTyping ST bound Γ v a →
      b.wf bound →
      RTyping ST bound Γ (.inl v) (.sum a b)

  | rInr {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a b : RTy} :
      RTyping ST bound Γ v b →
      a.wf bound →
      RTyping ST bound Γ (.inr v) (.sum a b)

  | rAlgPass {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {a : RTy} :
      a.wf bound →
      RTyping ST bound Γ .algPass (.algPass a)

  | rAlgAct {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {bRet : RTy} :
      bRet.wf bound →
      RTyping ST bound Γ .algAct (.algAct bRet)

  | rContP {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {p : PromptId} :
      p < bound →
      RTyping ST bound Γ (.contP p) (.contP p)

  | rRoll {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy} :
      RTyping ST bound Γ v a →
      RTyping ST bound Γ (.roll v) (.mu a)

  | rContD {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {k : ContId} {a : RTy} :
      a.wf bound →
      RTyping ST bound Γ (.contD k) (.contD k a)

  -- Runtime expressions (`s = .expr`)
  | rVal {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy} :
      RTyping ST bound Γ v a →
      RTyping ST bound Γ (.val v) a

  | rApp {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v1 v2 : EVal n} {r : Nat} {a b : RTy} :
      RTyping ST bound Γ v1 (.arrow r a b) →
      RTyping ST bound Γ v2 a →
      RTyping ST bound Γ (.app v1 v2) b

  | rLetReg {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {e1 : EExpr n} {e2 : EExpr (n + 1)} {a b : RTy} :
      RTyping ST bound Γ e1 a →
      a.wf bound →
      b.wf bound →
      RTyping ST bound (RCtx.extend a Γ) e2 b →
      RTyping ST bound Γ (.letReg e1 e2) b

  | rSplit {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e : EExpr (n + 2)} {a1 a2 b : RTy} :
      RTyping ST bound Γ v (.prod a1 a2) →
      RTyping ST bound (RCtx.extend a2 (RCtx.extend a1 Γ)) e b →
      RTyping ST bound Γ (.split v e) b

  | rCase {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e1 e2 : EExpr (n + 1)} {a1 a2 b : RTy} :
      RTyping ST bound Γ v (.sum a1 a2) →
      RTyping ST bound (RCtx.extend a1 Γ) e1 b →
      RTyping ST bound (RCtx.extend a2 Γ) e2 b →
      RTyping ST bound Γ (.case v e1 e2) b

  | rAbsurd {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy} :
      RTyping ST bound Γ v .bot →
      a.wf bound →
      RTyping ST bound Γ (.absurd v) a

  | rGet {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {r : Nat} {a : RTy} :
      RTyping ST bound Γ v (.ref r a) →
      RTyping ST bound Γ (.get v) a

  | rReplace {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v1 v2 : EVal n} {r : Nat} {a : RTy} :
      RTyping ST bound Γ v1 (.ref r a) →
      RTyping ST bound Γ v2 a →
      RTyping ST bound Γ (.replace v1 v2) a

  | rWithAlgPass {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {vAlg : EVal n} {e : EExpr (n + 1)} {a b : RTy} :
      RTyping ST bound Γ vAlg (.algPass a) →
      RTyping ST bound (RCtx.extend (.algPass a) Γ) e b →
      RTyping ST bound Γ (.withAlgPass vAlg e) b

  | rWithAlgAct {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {vAlg : EVal n} {e : EExpr (n + 1)} {b : RTy} :
      RTyping ST bound Γ vAlg (.algAct b) →
      b.wf bound →
      (∀ (ST' : StoreTy) (p : PromptId),
        bound ≤ p →
        p = ST'.length →
        STCellsLeBelow bound ST ST' →
        RTyping (ST' ++ [RegTy.active []]) (p + 1) (RCtx.extend (.contP p) Γ) e b) →
      RTyping ST bound Γ (.withAlgAct vAlg e) b

  /-- `unroll(v, x ⇒ e)`: the `roll`ed payload `a` is bound for the body, mirroring `t-unroll`. -/
  | rUnroll {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e : EExpr (n + 1)}
      {a b : RTy} :
      RTyping ST bound Γ v (.mu a) →
      a.wf bound →
      RTyping ST bound (RCtx.extend a Γ) e b →
      RTyping ST bound Γ (.unroll v e) b

  /-- Erased `borrow_r^m(x) in e`: at run time the borrow is a region-scoped `let` of `x`,
      so the body is typed in `Γ` extended by `x`'s own type (`t-borrow-*` with loans dropped). -/
  | rBorReg {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {x : Fin n} {e : EExpr (n + 1)}
      {a b : RTy} :
      Γ x = some a →
      a.wf bound →
      RTyping ST bound (RCtx.extend a Γ) e b →
      RTyping ST bound Γ (.borReg x e) b

  /-- `proj-ref` reads the selected field of a product behind a reference (`t-proj-ref`). -/
  | rProjRefFst {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {r : Nat}
      {a1 a2 : RTy} :
      RTyping ST bound Γ v (.ref r (.prod a1 a2)) →
      RTyping ST bound Γ (.projRef true v) a1

  | rProjRefSnd {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {r : Nat}
      {a1 a2 : RTy} :
      RTyping ST bound Γ v (.ref r (.prod a1 a2)) →
      RTyping ST bound Γ (.projRef false v) a2

  /-- `resume(v_k, β, v)` (`t-resume`).  The current machine never allocates continuation
      cells (no transition populates `K`), so every `cont_D(k)` handle carries the empty
      slice: resuming splices nothing and hands the payload back at the same type.
      M6 generalizes this to non-empty slices via continuation-cell typing. -/
  | rResume {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {vK v : EVal n} {k : ContId}
      {beta : ActionId} {b : RTy} :
      RTyping ST bound Γ vK (.contD k b) →
      RTyping ST bound Γ v b →
      RTyping ST bound Γ (.resume vK beta v) b

/-- Store well-typedness `ST ⊨ S`: every region matches `ST` in status and length,
    and every active cell at region `j` is well-typed at bound `j + 1`. -/
def StoreOk (ST : StoreTy) (S : Store) : Prop :=
  S.length = ST.length ∧
  ∀ j, match ST[j]?, S[j]? with
    | none, none => True
    | some RegTy.freed, some RegionState.freed => True
    | some (RegTy.active tys), some (RegionState.active cells) =>
        cells.length = tys.length ∧
        ∀ (c : Nat) (a : RTy) (cell : RCell), tys[c]? = some a → cells[c]? = some cell →
          a.wf (j + 1) ∧ RTyping ST (j + 1) RCtx.empty cell.val a
    | _, _ => False

/-- Evaluation stack typing `ST; bound ⊢ F : A ⇒ B`. -/
inductive StackTyping (ST : StoreTy) : Nat → List Frame → RTy → RTy → Prop where
  | sNil {bound : Nat} {a : RTy} :
      StackTyping ST bound [] a a

  | sLetCont {bound : Nat} {e2 : EExpr 1} {F : List Frame} {a b1 b : RTy} :
      a.wf bound →
      b1.wf bound →
      RTyping ST bound (RCtx.extend a RCtx.empty) e2 b1 →
      StackTyping ST bound F b1 b →
      StackTyping ST bound (.letCont e2 :: F) a b

  | sLetMark {outerBound i : Nat} {F : List Frame} {a b : RTy} :
      outerBound ≤ i →
      i < ST.length →
      FreedRange outerBound i ST →
      a.wf outerBound →
      StackTyping ST outerBound F a b →
      StackTyping ST (i + 1) (.letMark i :: F) a b

  | sPrompt {outerBound p : Nat} {F : List Frame} {a b : RTy} :
      outerBound ≤ p →
      p < ST.length →
      FreedRange outerBound p ST →
      a.wf outerBound →
      StackTyping ST outerBound F a b →
      StackTyping ST (p + 1) (.prompt p :: F) a b

/-- The continuation table holds only *fresh* (never resumed) single-shot cells.
    Kept as a `class` so configuration typings can carry it as an instance. -/
class FreshK (K : List ContCell) : Prop where
  fresh : ∀ (k : Nat) (cell : ContCell), K[k]? = some cell → cell.used = false

/-- Every region of the store is free of undischarged linear (`l1`) cells. -/
class LinFresh (S : Store) : Prop where
  fresh : ∀ (j c : Nat) (cells : List RCell) (cell : RCell),
    S[j]? = some (RegionState.active cells) → cells[c]? = some cell →
    cell.mod.lower = .l1 → cell.consumed = true

set_option linter.unusedVariables false in
/-- Closed CEK machine configuration typing `⊢ st : B`. -/
inductive ConfigTyping : MachineState → RTy → Prop where
  | mk {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
       {ST : StoreTy} {bound : Nat} {a b : RTy} :
      bound ≤ ST.length →
      ActiveBelow bound ST →
      StoreOk ST S →
      RTyping ST bound RCtx.empty e a →
      StackTyping ST bound F a b →
      [hFreshK : FreshK K] →
      [hLinFresh : LinFresh S] →
      ConfigTyping (.running e F S K) b

end Irinquia
