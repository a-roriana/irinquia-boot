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

/-- Decidable check: runtime type `A` only mentions regions strictly below `bound`.

A continuation handle type `.contD k a` additionally requires a *positive* bound: no closure
typed at bound `0` may mention a handle.  That is what keeps droppable (`l0`) closures free of
single-shot capabilities — otherwise discarding or duplicating such a closure could duplicate
the handle and re-enter the continuation. -/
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
  | .contD _ a   => decide (0 < bound) && a.wfB bound
  | .linRes r    => decide (r < bound)

/-- Prop wrapper: `A` only mentions regions strictly below `bound`. -/
def RTy.wf (bound : Nat) (a : RTy) : Prop :=
  a.wfB bound = true

/-- Intrinsic modality of a runtime type (the Layer 1 analogue of the source-level type
    modality).  A linear resource capability `linRes r` and a single-shot
    continuation handle `contD k a` carry the `l1` consumption obligation; references,
    prompts, algorithm handles and `unit`/`bot` are droppable (`l0`); products/sums are
    linear only if a component is, and `μ a` inherits `a`'s modality.

    A closure is droppable exactly when its region bound is `0`: a closure typed at
    `.arrow 0 a b` may be discarded (its body owns nothing at bound `0`, since no region is
    live there), whereas a closure typed at `.arrow (r + 1) a b` captures live regions and
    must be used.  Splitting the two cases this way is what lets `BinderOK` cover `l1`
    arrow-typed binders without ever having to drop their captured obligations.

    Keeping this a *function of the structure* (rather than a new `RTy` field) means the
    ownership discipline can be layered on top of `RTyping` without changing any existing
    `RTy` constructor or any existing typing derivation. -/
def RTy.modality : RTy → Modality
  | .unit        => Modality.any
  | .bot         => Modality.any
  | .prod a b    => Modality.meet a.modality b.modality
  | .sum a b     => Modality.meet a.modality b.modality
  | .arrow 0 _ _ => Modality.any
  | .arrow (_ + 1) _ _ => Modality.lin
  | .ref _ _     => Modality.any
  | .algPass _   => Modality.any
  | .algAct _    => Modality.any
  | .contP _     => Modality.any
  | .mu a        => a.modality
  | .contD _ _   => Modality.lin
  | .linRes _    => Modality.lin

/-- A store-typing cell type is a linear-capability cell iff it is `.linRes r`. -/
def RTy.isLinRes : RTy → Bool
  | .linRes _ => true
  | _         => false

/-- Boolean check: the runtime type `a` admits a recursive-closure value `recLam`.

    A recursive closure is a value of the *fixed-point* type, so it may only be admitted at
    types whose values no elimination transition inspects.  The canonical-value discipline is
    what every elimination step relies on: `app` demands a `.lam`, `split` a `.pair`, `case`
    an `inl`/`inr`, `unroll` a `.roll`, `get`/`replace`/`projRef` a `.loc`, `absurd` a
    `.bot`-typed value, `resume` a `.contD`, `consumeLin` a `.loc`, and each is justified by
    the matching inversion lemma (`rtyping_empty_lam`, `rtyping_empty_pair`, …).  Admitting a
    recursive closure at any of those types would leave a *well-typed* elimination stuck, so
    the check `recOk` keeps `recLam` (and therefore `fix`) at the *opaque* types `unit`,
    `algPass` and `contP`, whose values are never taken apart. -/
def RTy.recOk : RTy → Bool
  | .unit      => true
  | .algPass _ => true
  | .contP _   => true
  | _          => false

/-- Payload type of a stored cell: a linear-capability cell stores a `unit` payload (the
    capability, not the resource, has type `.linRes r`); every other cell stores a value of
    its own type. -/
def RTy.payloadTy (a : RTy) : RTy :=
  if a.isLinRes then .unit else a

theorem isLinRes_linRes (r : Nat) : (RTy.linRes r).isLinRes = true := rfl

theorem payloadTy_of_not_linRes {a : RTy} (h : a.isLinRes = false) : a.payloadTy = a := by
  simp [RTy.payloadTy, h]

/-- `Modality.meet` has `l0` lower component exactly when both factors do. -/
theorem modality_meet_lower_l0 {m1 m2 : Modality} (h : (Modality.meet m1 m2).lower = .l0) :
    m1.lower = .l0 ∧ m2.lower = .l0 := by
  cases hm1 : m1.lower <;> cases hm2 : m2.lower <;>
    simp [Modality.meet, Lower.add, hm1, hm2] at h
  exact ⟨rfl, rfl⟩

/-- A droppable product type has droppable components. -/
theorem rty_modality_prod_l0 {a b : RTy} (h : (RTy.modality (.prod a b)).lower = .l0) :
    a.modality.lower = .l0 ∧ b.modality.lower = .l0 :=
  modality_meet_lower_l0 h

/-- A droppable sum type has droppable components. -/
theorem rty_modality_sum_l0 {a b : RTy} (h : (RTy.modality (.sum a b)).lower = .l0) :
    a.modality.lower = .l0 ∧ b.modality.lower = .l0 :=
  modality_meet_lower_l0 h

/-- A droppable (`l0`) type is never a linear capability type. -/
theorem isLinRes_false_of_l0 {a : RTy} (h : a.modality.lower = .l0) : a.isLinRes = false := by
  cases a with
  | unit => rfl
  | bot => rfl
  | prod a b => rfl
  | sum a b => rfl
  | arrow r a b => rfl
  | ref r a => rfl
  | algPass a => rfl
  | algAct a => rfl
  | contP a => rfl
  | mu a => rfl
  | contD a b => exact absurd h (by simp [RTy.modality, Modality.lin])
  | linRes r => exact absurd h (by simp [RTy.modality, Modality.lin])

/-- Every `recOk` (opaque) type is droppable (`l0`): the three admitted types are `unit`,
    `algPass` and `contP`, all of which have the `any` (`l0`) modality. -/
theorem recOk_modality_l0 {a : RTy} (h : a.recOk = true) : a.modality.lower = .l0 := by
  cases a with
  | unit => rfl
  | bot => simp [RTy.recOk] at h
  | prod a b => simp [RTy.recOk] at h
  | sum a b => simp [RTy.recOk] at h
  | arrow r a b => simp [RTy.recOk] at h
  | ref r a => simp [RTy.recOk] at h
  | algPass a => rfl
  | algAct a => simp [RTy.recOk] at h
  | contP p => rfl
  | mu a => simp [RTy.recOk] at h
  | contD k a => simp [RTy.recOk] at h
  | linRes r => simp [RTy.recOk] at h

/-- Linear capability types are `l1`. -/
theorem rty_modality_linRes (r : Nat) : (RTy.modality (.linRes r)) = Modality.lin := rfl

/-- Continuation handle types are `l1`. -/
theorem rty_modality_contD (k : ContId) (a : RTy) :
    (RTy.modality (.contD k a)) = Modality.lin := rfl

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

/-- Boolean-to-`Nat` indicator, as an explicit `match` so that no `ite` congruence (and
    hence no `Classical.choice`) is involved when the condition is definitionally decided. -/
def bit : Bool → Nat
  | true  => 1
  | false => 0

/-- Number of *owning* occurrences of the variable at de Bruijn level `lvl`.  The body of a
    closure counts as well (at the level its own binder occupies), so that the occurrence
    count and the obligation function `termObligsσ` traverse exactly the same positions.
    The context size `n` of each subterm is the one supplied by its type, so levels below a
    binder are unchanged. -/
def usesLevel (n : Nat) : {s : TermSort} → ETerm s n → Nat → Nat
  | _, .var y, lvl        => bit (n - 1 - y.val == lvl)
  | _, .unit, _           => 0
  | _, .loc _, _          => 0
  | _, .lam e, lvl        => usesLevel (n + 1) e lvl
  | _, .pair v1 v2, lvl   => usesLevel n v1 lvl + usesLevel n v2 lvl
  | _, .inl v, lvl        => usesLevel n v lvl
  | _, .inr v, lvl        => usesLevel n v lvl
  | _, .roll v, lvl       => usesLevel n v lvl
  | _, .algPass, _        => 0
  | _, .algAct, _         => 0
  | _, .contP _, _        => 0
  | _, .contD _, _        => 0
  /- A recursive-closure value owns nothing, so it contributes no occurrence count: the
     fixed-point type is always `recOk` (droppable), and `BinderOK` is discharged through the
     `l0` branch. -/
  | _, .recLam _, _       => 0
  | _, .val v, lvl        => usesLevel n v lvl
  | _, .app v1 v2, lvl    => usesLevel n v1 lvl + usesLevel n v2 lvl
  | _, .letReg e1 e2, lvl => usesLevel n e1 lvl + usesLevel (n + 1) e2 lvl
  | _, .split v e, lvl    => usesLevel n v lvl + usesLevel (n + 2) e lvl
  | _, .case v e1 e2, lvl =>
      usesLevel n v lvl + usesLevel (n + 1) e1 lvl + usesLevel (n + 1) e2 lvl
  | _, .unroll v e, lvl   => usesLevel n v lvl + usesLevel (n + 1) e lvl
  | _, .fix v, lvl        => usesLevel n v lvl
  | _, .absurd v, lvl     => usesLevel n v lvl
  | _, .borReg x e, lvl   => bit ((n - 1 - x.val) == lvl) + usesLevel (n + 1) e lvl
  | _, .refNew v, lvl     => usesLevel n v lvl
  | _, .get v, lvl        => usesLevel n v lvl
  | _, .replace v1 v2, lvl => usesLevel n v1 lvl + usesLevel n v2 lvl
  | _, .projRef _ v, lvl  => usesLevel n v lvl
  | _, .withAlgPass v e, lvl => usesLevel n v lvl + usesLevel (n + 1) e lvl
  | _, .withAlgAct v e, lvl  => usesLevel n v lvl + usesLevel (n + 1) e lvl
  | _, .resume vK _ v, lvl   => usesLevel n vK lvl + usesLevel n v lvl
  | _, .allocLin _, _        => 0
  | _, .consumeLin v, lvl    => usesLevel n v lvl
  | _, .capture, _           => 0

theorem usesLevel_withAlgAct {n : Nat} (v : EVal n) (e : EExpr (n + 1)) (lvl : Nat) :
    usesLevel n (ETerm.withAlgAct v e) lvl
      = usesLevel n v lvl + usesLevel (n + 1) e lvl := rfl

/-- `BinderOK a e`: the binder of type `a` and body `e : ETerm s (n+1)` is used correctly.
    A droppable (`l0`) binder is affine; a linear binder must be used exactly once in an
    owning position (its level is `n`, the context size of the body minus one). -/
def BinderOK {n : Nat} (a : RTy) (e : ETerm .expr (n + 1)) : Prop :=
  a.modality.lower = .l0 ∨ usesLevel (n + 1) e n = 1

theorem binderOK_l0 {n : Nat} {a : RTy} (e : ETerm .expr (n + 1))
    (h : a.modality.lower = .l0) : BinderOK a e :=
  Or.inl h

/-- Two-binder usage check (for `split`): the two bound variables, at levels `n` and
    `n + 1` of the body's context `n + 2`, are each used exactly once unless droppable. -/
def BinderOK2 {n : Nat} (a1 a2 : RTy) (e : ETerm .expr (n + 2)) : Prop :=
  (a1.modality.lower = .l0 ∨ usesLevel (n + 2) e n = 1) ∧
  (a2.modality.lower = .l0 ∨ usesLevel (n + 2) e (n + 1) = 1)

/-- The level of the innermost bound variable is the body's context size minus one. -/
theorem usesLevel_letReg {n : Nat} (e1 : EExpr n) (e2 : EExpr (n + 1)) (lvl : Nat) :
    usesLevel n (.letReg e1 e2) lvl = usesLevel n e1 lvl + usesLevel (n + 1) e2 lvl :=
  rfl

/-- Choice-free reflexivity of `Nat`'s boolean equality (the `LawfulBEq Nat` instance
    route pulls in `Classical.choice`). -/
theorem nat_beq_self (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem usesLevel_var_level {n : Nat} (y : Fin n) :
    usesLevel n (ETerm.var y) (n - 1 - y.val) = 1 :=
  Eq.trans (congrArg bit (nat_beq_self (n - 1 - y.val))) rfl

theorem usesLevel_var_other {n : Nat} (y : Fin n) {lvl : Nat} (h : n - 1 - y.val ≠ lvl) :
    usesLevel n (ETerm.var y) lvl = 0 := by
  show bit ((n - 1 - y.val) == lvl) = 0
  cases hb : ((n - 1 - y.val) == lvl) with
  | true => exact absurd (Nat.beq_eq.mp hb) h
  | false => rfl


/-! ## Linear obligation accounting (shared by the runtime configurations) -/

namespace Proofs

def IsUnconsumedLinR (S : Store) (l : Loc) : Prop :=
  ∃ cells cell, S[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = some cell ∧
    cell.mod.lower = .l1 ∧ cell.consumed = false

def LinAccounting (S : Store) (O : List Loc) : Prop :=
  O.Nodup ∧ ∀ l, IsUnconsumedLinR S l ↔ l ∈ O

def StoreLin (ST : StoreTy) (S : Store) : Prop :=
  S.length = ST.length ∧
  ∀ (j c : Nat) (tys : List RTy) (a : RTy) (cells : List RCell) (cell : RCell),
    ST[j]? = some (.active tys) → tys[c]? = some a →
    S[j]? = some (.active cells) → cells[c]? = some cell →
    (a.isLinRes = true → cell.mod.lower = .l1) ∧
    (a.isLinRes = false → cell.mod.lower = .l0)

def locLin (S : Store) (l : Loc) : Bool :=
  match S[l.regId]? with
  | some (.active cells) =>
      match cells[l.cellId]? with
      | some cell => decide (cell.mod.lower = Lower.l1) && decide (cell.consumed = false)
      | none => false
  | _ => false

def locOblig (S : Store) (l : Loc) : List Loc :=
  match locLin S l with
  | true => [l]
  | false => []

def liftOblig {n : Nat} (σ : Fin n → List Loc) : Fin (n + 1) → List Loc :=
  Fin.cases [] σ

def termObligsσ (S : Store) {n : Nat} (σ : Fin n → List Loc) :
    {s : TermSort} → ETerm s n → List Loc
  | _, .var x        => σ x
  | _, .unit         => []
  | _, .loc l        => locOblig S l
  /- A closure body is traversed like any other binder body: the bound variable owns
     nothing (`liftOblig`), so only the live locations of the body are collected.  This is
     what makes the obligation of `.lam e` agree with `exprObligs S e` and keeps
     `oblCount`/`usesLevel` in lockstep. -/
  | _, .lam e        => termObligsσ S (liftOblig σ) e
  | _, .pair v1 v2   => termObligsσ S σ v1 ++ termObligsσ S σ v2
  | _, .inl v        => termObligsσ S σ v
  | _, .inr v        => termObligsσ S σ v
  | _, .roll v       => termObligsσ S σ v
  | _, .algPass      => []
  | _, .algAct       => []
  | _, .contP _      => []
  | _, .contD _      => []
  /- A recursive-closure *value* owns no store obligation of its own: its body is unevaluated
     code that never contributes an owned location.  This is what makes the `fix` unfolding
     accounting-neutral — substituting the closure for its recursion variable leaves the
     obligation list of the body literally unchanged. -/
  | _, .recLam _     => []
  | _, .val v        => termObligsσ S σ v
  | _, .app v1 v2    => termObligsσ S σ v1 ++ termObligsσ S σ v2
  | _, .letReg e1 e2 => termObligsσ S σ e1 ++ termObligsσ S (liftOblig σ) e2
  | _, .split v e    =>
      termObligsσ S σ v ++ termObligsσ S (liftOblig (liftOblig σ)) e
  | _, .case v e1 e2 =>
      termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e1 ++
        termObligsσ S (liftOblig σ) e2
  | _, .unroll v e   => termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
  | _, .fix v        => termObligsσ S σ v
  | _, .absurd v     => termObligsσ S σ v
  | _, .borReg x e   => σ x ++ termObligsσ S (liftOblig σ) e
  | _, .refNew v     => termObligsσ S σ v
  | _, .get v        => termObligsσ S σ v
  | _, .replace v1 v2 => termObligsσ S σ v1 ++ termObligsσ S σ v2
  | _, .projRef _ v  => termObligsσ S σ v
  | _, .withAlgPass v e => termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
  /- `withAlgAct` types its body under a *later* region bound (`p + 1` with `bound ≤ p`), so
     the body's locations may live in the freshly pushed region; the obligation function
     still traverses the body (the bound variable owns nothing), and `termObligs_lt`
     re-derives the visibility of those locations from the body's own typing at `p + 1`. -/
  | _, .withAlgAct v e  => termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
  | _, .resume vK _ v   => termObligsσ S σ vK ++ termObligsσ S σ v
  | _, .allocLin _      => []
  | _, .consumeLin v    => termObligsσ S σ v
  | _, .capture         => []

def exprObligs (S : Store) {n : Nat} (e : EExpr n) : List Loc :=
  termObligsσ S (fun _ => []) e

def valObligs (S : Store) {n : Nat} (v : EVal n) : List Loc :=
  termObligsσ S (fun _ => []) v

def stackObligs (S : Store) : List Frame → List Loc
  | []                => []
  | .letCont e2 :: F  => exprObligs S e2 ++ stackObligs S F
  | .letMark _ :: F   => stackObligs S F
  | .prompt _ :: F    => stackObligs S F

def StoreUnlocked (S : Store) : Prop :=
  ∀ (j c : Nat) (cells : List RCell) (cell : RCell),
    S[j]? = some (.active cells) → cells[c]? = some cell → cell.locked = false


end Proofs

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
      a.modality.lower = .l0 →
      a.wf (l.regId + 1) →
      RTyping ST bound Γ (.loc l) (.ref l.regId a)

  /-- A linear capability location: the cell type is the region's `.linRes r`.  The
      obligation/usage side is supplied by `StoreLin` and the accounting invariant; the
      typing rule itself needs no marker. -/
  | rLinLoc {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {l : Loc} {cells : List RTy} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some (.linRes l.regId) →
      RTyping ST bound Γ (.loc l) (.linRes l.regId)

  | rLam {ST : StoreTy} {bound r n : Nat} {Γ : RCtx n} {a b : RTy} {e : EExpr (n + 1)} :
      r ≤ bound →
      a.wf r →
      b.wf r →
      RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ)) e b →
      BinderOK a e →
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

  /-- A single-shot continuation handle `cont_D(k)` is typed at the *uniform* continuation type
      `.contD k unit`: the table-free runtime typing cannot see the continuation table, so the
      only payload it can fix uniformly across cells is `unit` (see `rResume`).  A positive
      bound is required, which is what keeps zero-bound closures — the droppable ones — free of
      handles, so that a handle can never be duplicated by discarding a closure. -/
  | rContD {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {k : ContId} :
      0 < bound →
      RTyping ST bound Γ (.contD k) (.contD k .unit)

  /-- A recursive-closure value `recLam e`: the value that `fix (λx. e)` unfolds to.  It is
      typed at the fixed-point type `a` with its body typed under the binder `x : a`, which
      denotes the fixed point itself.  The type must be `recOk` (opaque), so that no
      elimination rule can meet a `recLam` where it expects a canonical value. -/
  | rRecLam {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {a : RTy} {e : EExpr (n + 1)} :
      a.wf bound →
      a.wf 0 →
      a.recOk = true →
      RTyping ST 0 (RCtx.extend a (RCtx.filterWf 0 Γ)) e a →
      BinderOK a e →
      RTyping ST bound Γ (.recLam e) a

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
      BinderOK a e2 →
      RTyping ST bound Γ (.letReg e1 e2) b

  | rSplit {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e : EExpr (n + 2)} {a1 a2 b : RTy} :
      RTyping ST bound Γ v (.prod a1 a2) →
      RTyping ST bound (RCtx.extend a2 (RCtx.extend a1 Γ)) e b →
      BinderOK2 a1 a2 e →
      RTyping ST bound Γ (.split v e) b

  | rCase {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e1 e2 : EExpr (n + 1)} {a1 a2 b : RTy} :
      RTyping ST bound Γ v (.sum a1 a2) →
      RTyping ST bound (RCtx.extend a1 Γ) e1 b →
      RTyping ST bound (RCtx.extend a2 Γ) e2 b →
      BinderOK a1 e1 →
      BinderOK a2 e2 →
      RTyping ST bound Γ (.case v e1 e2) b

  | rAbsurd {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy} :
      RTyping ST bound Γ v .bot →
      a.wf bound →
      RTyping ST bound Γ (.absurd v) a

  /-- Recursive fixed point: `fix v` has the fixed-point type `a` whenever `v` is (a closure)
      of the self-arrow type `a → a`, mirroring the source rule `t-fix`.  The fixed-point type
      must be `recOk`: the unfolding step hands back the recursive closure `recLam`, which is
      only a canonical value at opaque types. -/
  | rFix {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy} :
      a.recOk = true →
      RTyping ST bound Γ v (.arrow 0 a a) →
      RTyping ST bound Γ (.fix v) a

  /-- Mutable reference allocation `refNew v`: the payload `v` must be droppable (`l0`) and
      well-formed at the region's interior bound `r + 1`, and the target region `r` must be
      active below the typing bound.  `StoreOk` then makes the machine's `refNewOk`
      transition apply, the fresh cell's index is exactly the region's current cell count,
      and the location is typed by `rLoc` at `.ref r a`. -/
  | rRefNew {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {tys : List RTy}
      {a : RTy} :
      0 < bound →
      ST[0]? = some (.active tys) →
      a.modality.lower = .l0 →
      a.wf 1 →
      RTyping ST bound Γ v a →
      RTyping ST bound Γ (.refNew v) (.ref 0 a)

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
      BinderOK (.algPass a) e →
      RTyping ST bound Γ (.withAlgPass vAlg e) b

  | rWithAlgAct {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {vAlg : EVal n} {e : EExpr (n + 1)} {b : RTy} :
      0 < bound →
      RTyping ST bound Γ vAlg (.algAct b) →
      b.wf bound →
      (∀ (ST' : StoreTy) (p : PromptId),
        bound ≤ p →
        p = ST'.length →
        STCellsLeBelow bound ST ST' →
        RTyping (ST' ++ [RegTy.active []]) (p + 1) (RCtx.extend (.contP p) Γ) e b) →
      BinderOK (.contP (bound + 1)) e →
      RTyping ST bound Γ (.withAlgAct vAlg e) b

  /-- `unroll(v, x ⇒ e)`: the `roll`ed payload `a` is bound for the body, mirroring `t-unroll`. -/
  | rUnroll {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {e : EExpr (n + 1)}
      {a b : RTy} :
      RTyping ST bound Γ v (.mu a) →
      a.wf bound →
      RTyping ST bound (RCtx.extend a Γ) e b →
      BinderOK a e →
      RTyping ST bound Γ (.unroll v e) b

  /-- Erased `borrow_r^m(x) in e`: at run time the borrow is a region-scoped `let` of `x`,
      so the body is typed in `Γ` extended by `x`'s own type (`t-borrow-*` with loans dropped). -/
  | rBorReg {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {x : Fin n} {e : EExpr (n + 1)}
      {a b : RTy} :
      Γ x = some a →
      a.wf bound →
      RTyping ST bound (RCtx.extend a Γ) e b →
      BinderOK a e →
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

  /-- Resuming a single-shot continuation handle: the payload and the result are the uniform
      continuation type `unit`, and the spliced slice is typed as a `unit`-context by the
      configuration invariant `ContTableOk` (the typing judgment itself has no access to the
      continuation table). -/
  | rResume {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {vK v : EVal n} {k : ContId}
      {beta : ActionId} :
      RTyping ST bound Γ vK (.contD k .unit) →
      RTyping ST bound Γ v .unit →
      RTyping ST bound Γ (.resume vK beta v) .unit

  /-- Linear allocation: `allocLin r` takes a fresh linear (`l1`) cell in the live region `r`
      (below the typing bound) and yields its capability at type `.linRes r`.  The region
      must be active in the store typing; `StoreOk` then makes the runtime store agree, so
      the machine's `allocLinOk` transition applies and the fresh cell's index is exactly
      the region's current cell count. -/
  | rAllocLin {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {r : Nat} {tys : List RTy} :
      r < bound →
      ST[r]? = some (.active tys) →
      RTyping ST bound Γ (.allocLin r) (.linRes r)

  /-- Consuming a linear capability: `consumeLin v` discharges the `l1` cell named by the
      capability `v : .linRes r` and yields `unit`, so the ownership obligation is given up
      exactly where the store marks the cell consumed. -/
  | rConsumeLin {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {r : Nat} :
      RTyping ST bound Γ v (.linRes r) →
      RTyping ST bound Γ (.consumeLin v) .unit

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
          a.wf (j + 1) ∧ RTyping ST (j + 1) RCtx.empty cell.val a.payloadTy
    | _, _ => False

/-- Evaluation stack typing `ST; bound ⊢ F : A ⇒ B`. -/
inductive StackTyping (ST : StoreTy) : Nat → List Frame → RTy → RTy → Prop where
  | sNil {bound : Nat} {a : RTy} :
      StackTyping ST bound [] a a

  | sLetCont {bound : Nat} {e2 : EExpr 1} {F : List Frame} {a b1 b : RTy} :
      a.wf bound →
      b1.wf bound →
      RTyping ST bound (RCtx.extend a RCtx.empty) e2 b1 →
      BinderOK a e2 →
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
      [hLinFresh : LinFresh S] →
      ConfigTyping (.running e F S K) b


/-- Layer 1 configuration typing with *dynamic* linear-resource accounting.

    This is the target replacement for `ConfigTyping`: the affine `LinFresh` invariant is
    replaced by three store-relative facts (coherence with the store typing, absence of
    exclusive locks, and exact ownership accounting of the unconsumed linear cells over the
    pending expression and stack obligations). -/
inductive ConfigTypingLin : MachineState → RTy → Prop where
  | mk {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
       {ST : StoreTy} {bound : Nat} {a b : RTy} :
      bound ≤ ST.length →
      ActiveBelow bound ST →
      StoreOk ST S →
      Proofs.StoreLin ST S →
      Proofs.StoreUnlocked S →
      RTyping ST bound RCtx.empty e a →
      StackTyping ST bound F a b →
      Proofs.LinAccounting S (Proofs.exprObligs S e ++ Proofs.stackObligs S F) →
      ConfigTypingLin (.running e F S K) b

/-- A `ConfigTypingLin` state is a running configuration. -/
theorem ConfigTypingLin.running {st : MachineState} {b : RTy}
    (h : ConfigTypingLin st b) : ∃ e F S K, st = .running e F S K := by
  cases h
  exact ⟨_, _, _, _, rfl⟩

end Irinquia
