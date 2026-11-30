import Runtime

/-!
# Layer 1 runtime metatheory

Facts about the *definitions* of `Runtime.lean` — payload types, modalities, the usage
discipline `usesLevel`/`BinderOK`, the boolean equality used by the occurrence counts, and
the shape of the `ConfigTypingLin` derivation.  Nothing here is part of the specification:
this module holds proofs only and is untrusted, exactly like the rest of `prf/Proofs/`.
-/

namespace Irinquia.Proofs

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
  | arrow r a b =>
      cases r with
      | zero => rfl
      | succ r => simp [RTy.recOk] at h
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


theorem usesLevel_withAlgAct {n : Nat} (v : EVal n) (e : EExpr (n + 1)) (lvl : Nat) :
    usesLevel n (ETerm.withAlgAct v e) lvl
      = usesLevel n v lvl + usesLevel (n + 1) e lvl := rfl


theorem binderOK_l0 {n : Nat} {a : RTy} (e : ETerm .expr (n + 1))
    (h : a.modality.lower = .l0) : BinderOK a e :=
  Or.inl h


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


/-- A `ConfigTypingLin` state is a running configuration. -/
theorem ConfigTypingLin.running {st : MachineState} {b : RTy}
    (h : ConfigTypingLin st b) : ∃ e F S K, st = .running e F S K := by
  cases h
  exact ⟨_, _, _, _, rfl⟩

/-! ### Determinism of the single-step relation -/

/-- **The CEK machine is deterministic.**  Every `Step` rule applies to a disjoint shape of
    source configuration: the source state fixes the head constructor of the control expression,
    the top frame and — for the two-operand stack forms — the value shape, and the rules that do
    share a source shape (`getOk`/`getDangled`, `replaceOk`/`replaceDangled`,
    `refNewOk`/`refNewDangled`, `allocLinOk`/`allocLinDangled`, the four `consumeLin` rules,
    `letExit`/`letExitLeaked`, `promptReturn`/`promptReturnLeaked`, and the three `resume`
    rules) are separated by mutually exclusive hypotheses on the store lookup, the cell flags
    or the continuation-table entry. -/
theorem step_deterministic {st st1 st2 : MachineState}
    (h1 : Step st st1) (h2 : Step st st2) : st1 = st2 := by
  cases h1 <;> cases h2 <;> first | rfl | (exfalso; assumption) | simp_all

end Irinquia.Proofs
