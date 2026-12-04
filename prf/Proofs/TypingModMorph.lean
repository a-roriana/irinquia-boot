import Init.Omega
import Proofs.TypingMorph

/-!
# Modality Morphism Transport & Substitution Scaffolding

This module splits `typing_modMorphism` and `typing_subst` into small, single-purpose,
independently provable helper theorems:

* **Section 0 — Context & value-typing plumbing** (proved): `ctx_shiftR_popLocal`,
  `ctx_addLoan_shiftR_popLocal`, `ty_wfAt_topReg_any`, `typing_val_loans`, `canBorrow_of_val`.
* **Section 1 (Part A) — Modality morphism transport (`typing_modMorphism`)**:
  Extends `invD` / `CtxInvD` from `Proofs.TypingMorph` to `invAbs` / `CtxInvAbs` so that
  `tAbsurd`'s `Upper.le` relaxation and dropped `loans` equality are handled soundly (using the
  `{id, use, closureArmOut, tSub, tAbsurd}` reachability tables `reachAbsL0` / `reachAbsL1`,
  verified by `decide`).  Factors `typing_modMorphism_gen` into small per-family helpers.
* **Section 2 (Part B) — Gap / `SubstInvGen` transport lemmas**:
  Bridges `SubstInv` across `extend`, `shiftR`, `popLocal`, `addLoan` (unused), and `tail`.
* **Section 3 (Part C) — Generalized substitution (`typing_subst_gen`)**:
  Factors substitution over `gapσ` / `Ctx.ins` into small per-family helpers under
  `noAbsurdTerm t = true`, plus `typing_subst_noAbsurd` and the `typing_subst` wrapper.

## Mathematical soundness note on `Theorems.typing_subst` vs `tAbsurd`

`Theorems.typing_subst` (`prf/Theorems.lean`) is **not** provable as stated when `t` contains
`tAbsurd`, because `tAbsurd` relaxes `loans` and `lower` on unreachable leftovers: for
`Γ_in = [z : ⟨.unit, ⟨.l0, .u1⟩, []⟩, w : ⟨.bot, ⟨.l1, .u1⟩, []⟩]`, `v = .var 0`,
`t = .letIn (.absurd .unit (.var 2)) (.val (.var 1))`, `m = ⟨.l1, .u1⟩`, `m_out = ⟨.l0, .u0⟩`,
`ht` can fabricate `z : ⟨.unit, ⟨.l1, .u0⟩, [⟨.topReg, .shared⟩]⟩` in `Γ_out` via `e₁ = absurd`,
whereas `subTerm0 (.var 0) t` evaluates `.var z` in `e₂`, forcing `(Γ_out.get z).loans = []` and
`(Γ_out.get z).mod = ⟨.l0, .u0⟩`.  Accordingly, `typing_subst_gen` and `typing_subst_noAbsurd`
carry `noAbsurdTerm t = true`, while `typing_subst` retains the exact `Theorems.typing_subst`
signature as an explicit documented `sorry`.
-/

namespace Irinquia.Proofs

attribute [local semireducible] Ty.strengthen

/-! ## Section 0 — Context, `wfAt`, `loans`, and `canBorrow` plumbing -/

/-- `popLocal` is a left inverse of `shiftR` on contexts. -/
theorem ctx_shiftR_popLocal {tv d n : Nat} (Γ : Ctx tv d n) :
    Γ.shiftR.popLocal = Γ := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih =>
      show Ctx.extend
        { ty := b.ty.shiftR.strengthen.getD .unit
        , mod := b.mod
        , loans := (b.loans.map Loan.shiftR).filterMap Loan.strengthen }
        Γ.shiftR.popLocal = Ctx.extend b Γ
      rw [ty_strengthen_shiftR, filterMap_strengthen_map_shiftR, ih]
      rfl

/-- `popLocal` cancels `shiftR` even after recording a depth-`0` local loan. -/
theorem ctx_addLoan_shiftR_popLocal {tv d n : Nat} (Γ : Ctx tv d n)
    (x : Fin n) (bk : BorrowKind) :
    (Ctx.addLoan Γ.shiftR x ⟨.local 0, bk⟩).popLocal = Γ := by
  apply Ctx.ext
  intro z
  rw [ctx_popLocal_get]
  by_cases hxz : x = z
  · subst hxz
    rw [ctx_addLoan_get_self, ctx_shiftR_get]
    simp only [entryPop, entryShiftR, List.filterMap_cons, loan_strengthen_local_zero,
      ty_strengthen_shiftR, filterMap_strengthen_map_shiftR]
    rfl
  · rw [ctx_addLoan_get_ne _ _ hxz, ctx_shiftR_get]
    simp only [entryPop, entryShiftR, ty_strengthen_shiftR, filterMap_strengthen_map_shiftR]
    rfl

/-- A region well-formed at `.topReg` is `.topReg`, hence well-formed at any region `r`. -/
theorem reg_wfAt_topReg_any {d : Nat} (r0 r : Reg d) (h : r0.wfAt .topReg = true) :
    r0.wfAt r = true := by
  cases r0 with
  | topReg => cases r <;> rfl
  | «local» i =>
      exfalso
      simp only [Reg.wfAt, Reg.le] at h
      exact Bool.noConfusion h

/-- A type well-formed at `.topReg` is well-formed at any region `r : Reg d`. -/
theorem ty_wfAt_topReg_any {tv d : Nat} (r : Reg d) (a : Ty tv d)
    (h : a.wfAt .topReg = true) : a.wfAt r = true := by
  induction a with
  | var _ | unit | bot => rfl
  | prod a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨iha r h.1, ihb r h.2⟩
  | sum a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨iha r h.1, ihb r h.2⟩
  | mu body ih => exact ih r h
  | arrow ra _ a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨reg_wfAt_topReg_any ra r h.1.1, iha r h.1.2⟩, ihb r h.2⟩
  | forallTy _ body ih => exact ih r h
  | forallReg ra _ bd a iha =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨reg_wfAt_topReg_any ra r h.1.1, reg_wfAt_topReg_any bd r h.1.2⟩, iha r h.2⟩
  | forallMod _ _ a ih | forallSig _ a ih | dyn _ a ih => exact ih r h
  | algPass ra _ _ _ => exact reg_wfAt_topReg_any ra r h
  | algAct ra _ _ b _ ih =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨reg_wfAt_topReg_any ra r h.1, ih r h.2⟩
  | ref ra _ a ih =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨reg_wfAt_topReg_any ra r h.1, ih r h.2⟩
  | contP ra _ _ _ => exact reg_wfAt_topReg_any ra r h
  | contD ra _ _ _ b ih =>
      simp only [Ty.wfAt, Bool.and_eq_true] at h ⊢
      exact ⟨reg_wfAt_topReg_any ra r h.1, ih r h.2⟩

/-- `Ty.shiftR` preserves `wfAt .topReg`. -/
theorem ty_wfAt_shiftR_topReg {tv d : Nat} (a : Ty tv d) (h : a.wfAt .topReg = true) :
    a.shiftR.wfAt .topReg = true := by
  have h1 := ty_wfAt_ren (regRen_succ d) .topReg a h
  rw [ty_renR_succ] at h1
  exact h1

/-- Every value typing preserves active loan lists at every index. -/
theorem typing_val_loans {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ_in t a Γ_out → ∀ z : Fin n, (Γ_out.get z).loans = (Γ_in.get z).loans := by
  intro s d n Γ_in Γ_out t a hs ht
  induction ht with
  | vVar hl hu =>
      intro z
      exact ctx_setMod_loans _ _ _ z
  | vUnit | vAlgAct _ | vAlgPass => intro z; rfl
  | vPair _ _ ih1 ih2 => intro z; exact (ih2 rfl z).trans (ih1 rfl z)
  | vInl _ _ ih | vInr _ _ ih | vRoll _ ih => intro z; exact ih rfl z
  | vLam _ hcl _ _ _ _ _ =>
      intro z
      obtain ⟨-, -, -, -, -, h6, -⟩ := hcl z
      exact h6
  | tSub _ hle ih => intro z; exact (hle z).2.1.trans (ih hs z)
  | _ => intro z; cases hs

/-- `modWk` preserves `Modality.discharged`. -/
theorem modWk_discharged {m₁ m : Modality} (hwk : modWk m₁ m = true)
    (hdis : m.discharged = true) : m₁.discharged = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert hwk hdis
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> decide

/-- `modWk` never lowers the source upper bound (`m.upper ≤ m₁.upper`). -/
theorem modWk_upper_le {m₁ m : Modality} (hwk : modWk m₁ m = true) :
    Upper.le m.upper m₁.upper = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert hwk
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> decide

/-- `canBorrow` is preserved backwards along `modWk` (with matching loans). -/
theorem canBorrow_of_modWk {d : Nat} {bk : BorrowKind} {m₁ m : Modality}
    {l₁ l : List (Loan d)} (hwk : modWk m₁ m = true) (hl : l₁ = l)
    (hcan : canBorrow bk m l = true) : canBorrow bk m₁ l₁ = true := by
  rw [hl]
  simp only [canBorrow, Bool.and_eq_true] at hcan ⊢
  refine ⟨?_, hcan.2⟩
  have hup := modWk_upper_le hwk
  cases hu₁ : m₁.upper <;> cases hu : m.upper <;> simp_all [Upper.le] <;>
    first | decide | exact absurd hcan.1 (by decide)

/-- `canBorrow` in the output context of a value typing implies `canBorrow` in its input. -/
theorem canBorrow_of_val {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_mid : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ Γ_in v a Γ_mid) (z : Fin n) (bk : BorrowKind)
    (hcan : canBorrow bk (Γ_mid.get z).mod (Γ_mid.get z).loans = true) :
    canBorrow bk (Γ_in.get z).mod (Γ_in.get z).loans = true := by
  have hlo : (Γ_mid.get z).loans = (Γ_in.get z).loans := typing_val_loans rfl hv z
  have hup : Upper.le (Γ_mid.get z).mod.upper (Γ_in.get z).mod.upper = true :=
    typing_val_upper_mono rfl hv z
  rw [← hlo]
  simp only [canBorrow, Bool.and_eq_true] at hcan ⊢
  refine ⟨?_, hcan.2⟩
  cases hu₁ : (Γ_in.get z).mod.upper <;> cases hu₂ : (Γ_mid.get z).mod.upper <;>
    simp_all [Upper.le] <;>
    first | decide | exact absurd hcan.1 (by decide)

/-- Equality-based `CtxLe` when two contexts match entrywise on `ty` and `loans` and satisfy
    pointwise `Modality.le`. -/
theorem ctxLe_of_pointwise {tv d n : Nat} {Γ₁ Γ₂ : Ctx tv d n}
    (hty : ∀ z : Fin n, (Γ₂.get z).ty = (Γ₁.get z).ty)
    (hlo : ∀ z : Fin n, (Γ₂.get z).loans = (Γ₁.get z).loans)
    (hmod : ∀ z : Fin n, Modality.le (Γ₁.get z).mod (Γ₂.get z).mod = true) :
    CtxLe Γ₁ Γ₂ :=
  fun z => ⟨hty z, hlo z, hmod z⟩

/-- `Ctx.popLocal` preserves `CtxLe`. -/
theorem ctxLe_popLocal {tv d n : Nat} {Γ₁ Γ₂ : Ctx tv (d+1) n} (h : CtxLe Γ₁ Γ₂) :
    CtxLe Γ₁.popLocal Γ₂.popLocal := by
  intro z
  obtain ⟨hty, hlo, hmod⟩ := h z
  rw [ctx_popLocal_get, ctx_popLocal_get]
  refine ⟨?_, ?_, hmod⟩
  · simp only [entryPop]; rw [hty]
  · simp only [entryPop]; rw [hlo]

/-- `Ctx.addLoan` preserves `CtxLe`. -/
theorem ctxLe_addLoan {tv d n : Nat} {Γ₁ Γ₂ : Ctx tv d n} (h : CtxLe Γ₁ Γ₂)
    (x : Fin n) (l : Loan d) : CtxLe (Γ₁.addLoan x l) (Γ₂.addLoan x l) := by
  intro z
  obtain ⟨hty, hlo, hmod⟩ := h z
  by_cases hxz : x = z
  · subst hxz
    rw [ctx_addLoan_get_self, ctx_addLoan_get_self]
    exact ⟨hty, congrArg (List.cons l) hlo, hmod⟩
  · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz]
    exact ⟨hty, hlo, hmod⟩

/-! ## Section 1 (Part A) — `invAbs`, `CtxInvAbs`, and `typing_modMorphism` -/

private theorem mem_mods6_subst (m : Modality) : m ∈ mods6 := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> simp [mods6]

private theorem modIdx_lt_subst (m : Modality) : modIdx m < 6 := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

private theorem pairIdx_lt_subst (a b : Modality) : pairIdx a b < 36 := by
  have h1 := modIdx_lt_subst a
  have h2 := modIdx_lt_subst b
  simp only [pairIdx]
  omega

/-- Precomputed reachability table for `{id, use, closureArmOut, tSub, tAbsurd}` on the
    `P`-channel when the initial transported lower preference is `.l0`. -/
def reachAbsL0 : List (List Nat) :=
[
  [0, 18],
  [0, 1, 18],
  [2, 20],
  [3],
  [4],
  [5],
  [6],
  [7],
  [2, 8, 20, 26],
  [9],
  [10],
  [11],
  [12],
  [13],
  [2, 8, 14, 20, 26, 32],
  [15],
  [16],
  [17],
  [0, 18],
  [0, 18, 19],
  [2, 20],
  [21],
  [22],
  [2, 20, 23],
  [24],
  [25],
  [2, 8, 20, 26],
  [27],
  [28],
  [2, 8, 20, 23, 26, 29],
  [30],
  [31],
  [2, 8, 14, 20, 26, 32],
  [33],
  [34],
  [35],
]

/-- Precomputed reachability table for `{id, use, closureArmOut, tSub, tAbsurd}` on the
    `P`-channel when the initial transported lower preference is `.l1`. -/
def reachAbsL1 : List (List Nat) :=
[
  [0, 21],
  [1],
  [2, 23],
  [3],
  [4],
  [5],
  [6],
  [7],
  [2, 8, 20, 23, 26],
  [9],
  [10],
  [11],
  [12],
  [13],
  [2, 8, 14, 20, 23, 26, 32],
  [15],
  [16],
  [17],
  [18],
  [19],
  [2, 20, 23],
  [0, 21],
  [0, 21, 22],
  [2, 23],
  [24],
  [25],
  [2, 8, 20, 23, 26],
  [27],
  [28],
  [2, 8, 20, 23, 26, 29],
  [30],
  [31],
  [2, 8, 14, 20, 23, 26, 32],
  [33],
  [34],
  [35],
]

/-- `tAbsurd`-closed `P`-channel reachability, parameterized by the lower-bound preference. -/
def reachAbs (pref : Lower) (m1 mIn mOut m2 : Modality) : Bool :=
  let rows := match pref with | .l0 => reachAbsL0 | .l1 => reachAbsL1
  (rows.getD (pairIdx mIn m1) []).contains (pairIdx mOut m2)

/-- Input precondition for `invAbs` (preserved along every step including `comp`). -/
def invAbsPre (d : Bool) (pref : Lower) (m1 mIn : Modality) : Bool :=
  if d then m1 == mIn
  else P mIn m1 && modWk m1 mIn &&
       ((m1.lower == pref) || (m1.upper == .uomega) ||
        (m1 == Modality.zero && mIn == Modality.zero)) &&
       ((m1 != mIn) || (m1.upper != .u1))

/-- Output invariant for `typing_modMorphism`, supporting `tAbsurd` as well as `tSub`/`tCase`. -/
def invAbs (d : Bool) (pref : Lower) (m1 mIn mOut m2 : Modality) : Bool :=
  if d then (m1 == mIn && m2 == mOut) else (P mIn m1 && reachAbs pref m1 mIn mOut m2)

/-- Closed-form `tAbsurd` witness for the transported modality. -/
def absWit (d : Bool) (pref : Lower) (m2Mid mOut : Modality) : Modality :=
  if d then mOut
  else if mOut.upper == .u0 then
    let l := if mOut.lower == .l1 then pref else .l0
    if m2Mid.upper == .uomega then ⟨l, .uomega⟩ else ⟨l, .u0⟩
  else if mOut.lower == .l0 then ⟨.l0, .uomega⟩
  else m2Mid

private theorem reachAbsL0_trans :
    (List.range 36).all (fun i => (reachAbsL0.getD i []).all (fun j =>
      (reachAbsL0.getD j []).all (fun k => (reachAbsL0.getD i []).contains k))) = true := by decide

private theorem reachAbsL1_trans :
    (List.range 36).all (fun i => (reachAbsL1.getD i []).all (fun j =>
      (reachAbsL1.getD j []).all (fun k => (reachAbsL1.getD i []).contains k))) = true := by decide

/-- Transitivity of `reachAbs`. -/
theorem reachAbs_trans {pref : Lower} {m1 mIn mMid mA mOut m2 : Modality}
    (h1 : reachAbs pref m1 mIn mMid mA = true)
    (h2 : reachAbs pref mA mMid mOut m2 = true) :
    reachAbs pref m1 mIn mOut m2 = true := by
  cases pref with
  | l0 =>
      simp only [reachAbs] at h1 h2 ⊢
      have hall : ∀ i < 36, ∀ j ∈ reachAbsL0.getD i [], ∀ k ∈ reachAbsL0.getD j [],
          k ∈ reachAbsL0.getD i [] := by
        intro i hi j hj k hk
        have h3 := List.all_eq_true.mp reachAbsL0_trans i (List.mem_range.mpr hi)
        have h4 := List.all_eq_true.mp h3 j hj
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h4 k hk)
      exact List.contains_iff_mem.mpr
        (hall _ (pairIdx_lt_subst _ _) _ (List.contains_iff_mem.mp h1) _
          (List.contains_iff_mem.mp h2))
  | l1 =>
      simp only [reachAbs] at h1 h2 ⊢
      have hall : ∀ i < 36, ∀ j ∈ reachAbsL1.getD i [], ∀ k ∈ reachAbsL1.getD j [],
          k ∈ reachAbsL1.getD i [] := by
        intro i hi j hj k hk
        have h3 := List.all_eq_true.mp reachAbsL1_trans i (List.mem_range.mpr hi)
        have h4 := List.all_eq_true.mp h3 j hj
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h4 k hk)
      exact List.contains_iff_mem.mpr
        (hall _ (pairIdx_lt_subst _ _) _ (List.contains_iff_mem.mp h1) _
          (List.contains_iff_mem.mp h2))

private theorem invAbs_wk_all :
    [false, true].all (fun d => [Lower.l0, Lower.l1].all (fun pref =>
      mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mOut => mods6.all (fun m2 =>
        !(invAbsPre d pref m1 mIn && invAbs d pref m1 mIn mOut m2) ||
        (modWk m2 mOut && invAbsPre d pref m2 mOut))))))) = true := by decide

/-- `invAbs` implies output `modWk` and preserves the precondition `invAbsPre`. -/
theorem invAbs_wk {d : Bool} {pref : Lower} {m1 mIn mOut m2 : Modality}
    (hpre : invAbsPre d pref m1 mIn = true) (hi : invAbs d pref m1 mIn mOut m2 = true) :
    modWk m2 mOut = true ∧ invAbsPre d pref m2 mOut = true := by
  have h0 := List.all_eq_true.mp invAbs_wk_all d (by cases d <;> simp)
  have h1 := List.all_eq_true.mp h0 pref (by cases pref <;> simp)
  have h2 := List.all_eq_true.mp h1 m1 (mem_mods6_subst m1)
  have h3 := List.all_eq_true.mp h2 mIn (mem_mods6_subst mIn)
  have h4 := List.all_eq_true.mp h3 mOut (mem_mods6_subst mOut)
  have h5 := List.all_eq_true.mp h4 m2 (mem_mods6_subst m2)
  rw [hpre, hi] at h5
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h5
  exact h5

/-- Untouched entries satisfy `invAbs`. -/
theorem invAbs_untouched {d : Bool} {pref : Lower} {m1 mIn : Modality}
    (hpre : invAbsPre d pref m1 mIn = true) :
    invAbs d pref m1 mIn mIn m1 = true := by
  obtain ⟨la, ua⟩ := m1
  obtain ⟨lb, ub⟩ := mIn
  revert hpre
  cases d <;> cases pref <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> decide

/-- `vVar` action satisfies `invAbs`. -/
theorem invAbs_use {d : Bool} {pref : Lower} {m1 mIn mOut m2 : Modality}
    (hpre : invAbsPre d pref m1 mIn = true)
    (h1 : Modality.use m1 = some m2) (h2 : Modality.use mIn = some mOut) :
    invAbs d pref m1 mIn mOut m2 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
  revert hpre h1 h2
  cases d <;> cases pref <;> cases la <;> cases ua <;> cases lb <;> cases ub <;>
    cases lc <;> cases uc <;> cases ld <;> cases ud <;> decide

/-- Diagonal entries satisfy `invAbs`. -/
theorem invAbs_diag (pref : Lower) (m : Modality) : invAbs true pref m m m m = true := by
  obtain ⟨l, u⟩ := m
  cases pref <;> cases l <;> cases u <;> decide

/-- Diagonal entries force equality on both sides. -/
theorem invAbs_true_eq {pref : Lower} {m1 mIn mOut m2 : Modality}
    (h : invAbs true pref m1 mIn mOut m2 = true) : m1 = mIn ∧ m2 = mOut := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
  revert h
  cases pref <;> cases la <;> cases ua <;> cases lb <;> cases ub <;>
    cases lc <;> cases uc <;> cases ld <;> cases ud <;> decide

/-- Composition of `invAbs` steps. -/
theorem invAbs_comp {d : Bool} {pref : Lower} {m1 mIn mMid mA mOut m2 : Modality}
    (h1 : invAbs d pref m1 mIn mMid mA = true)
    (h2 : invAbs d pref mA mMid mOut m2 = true) :
    invAbs d pref m1 mIn mOut m2 = true := by
  cases d with
  | true =>
      simp only [invAbs, ↓reduceIte, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨h1.1, h2.2⟩
  | false =>
      simp only [invAbs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨h1.1, reachAbs_trans h1.2 h2.2⟩

set_option maxHeartbeats 8000000 in
/-- Closure-arm action satisfies `invAbs`. -/
theorem invAbs_arm {d : Bool} {pref : Lower} {mC mIn m1 : Modality}
    (hpre : invAbsPre d pref m1 mIn = true) (hmu : mC.upper ≠ .u0)
    (harm : closureArmIn mC mIn ≠ Modality.zero) :
    invAbs d pref m1 mIn (closureArmOut mC mIn) (closureArmOut mC m1) = true := by
  obtain ⟨lM, uM⟩ := mC; obtain ⟨lb, ub⟩ := mIn; obtain ⟨la, ua⟩ := m1
  revert hpre hmu harm
  cases d <;> cases pref <;> cases lM <;> cases uM <;> cases lb <;> cases ub <;>
    cases la <;> cases ua <;> decide

set_option maxHeartbeats 4000000 in
/-- `tSub` witness step for `invAbs`. -/
private theorem invAbs_tSub_all :
    [false, true].all (fun d => [Lower.l0, Lower.l1].all (fun pref =>
      mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mMid =>
        mods6.all (fun m2 => mods6.all (fun mOut =>
          !(invAbsPre d pref m1 mIn && invAbs d pref m1 mIn mMid m2 && Modality.le mMid mOut) ||
          (Modality.le m2 (if d then mOut else m2) &&
           invAbs d pref m1 mIn mOut (if d then mOut else m2))))))))) = true := by decide

/-- `tSub` step for `invAbs`. -/
theorem invAbs_tSub_wit {d : Bool} {pref : Lower} {m1 mIn mMid mOut m2 : Modality}
    (hpre : invAbsPre d pref m1 mIn = true)
    (hi : invAbs d pref m1 mIn mMid m2 = true) (hle : Modality.le mMid mOut = true) :
    Modality.le m2 (if d then mOut else m2) = true ∧
      invAbs d pref m1 mIn mOut (if d then mOut else m2) = true := by
  have h0 := List.all_eq_true.mp invAbs_tSub_all d (by cases d <;> simp)
  have h1 := List.all_eq_true.mp h0 pref (by cases pref <;> simp)
  have h2 := List.all_eq_true.mp h1 m1 (mem_mods6_subst m1)
  have h3 := List.all_eq_true.mp h2 mIn (mem_mods6_subst mIn)
  have h4 := List.all_eq_true.mp h3 mMid (mem_mods6_subst mMid)
  have h5 := List.all_eq_true.mp h4 m2 (mem_mods6_subst m2)
  have h6 := List.all_eq_true.mp h5 mOut (mem_mods6_subst mOut)
  rw [hpre, hi, hle] at h6
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h6
  exact h6

set_option maxHeartbeats 4000000 in
private theorem invAbs_join_all :
    [false, true].all (fun d => [Lower.l0, Lower.l1].all (fun pref =>
      mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mOut =>
        mods6.all (fun a => mods6.all (fun b =>
          !(invAbsPre d pref m1 mIn && invAbs d pref m1 mIn mOut a &&
            invAbs d pref m1 mIn mOut b) ||
          (Modality.le a (joinWit a b) && Modality.le b (joinWit a b) &&
           invAbs d pref m1 mIn mOut (joinWit a b))))))))) = true := by decide

/-- `tCase`-family join for `invAbs`. -/
theorem invAbs_joinWit {d : Bool} {pref : Lower} {m1 mIn mOut a b : Modality}
    (hpre : invAbsPre d pref m1 mIn = true)
    (ha : invAbs d pref m1 mIn mOut a = true)
    (hb : invAbs d pref m1 mIn mOut b = true) :
    Modality.le a (joinWit a b) = true ∧ Modality.le b (joinWit a b) = true ∧
      invAbs d pref m1 mIn mOut (joinWit a b) = true := by
  have h0 := List.all_eq_true.mp invAbs_join_all d (by cases d <;> simp)
  have h1 := List.all_eq_true.mp h0 pref (by cases pref <;> simp)
  have h2 := List.all_eq_true.mp h1 m1 (mem_mods6_subst m1)
  have h3 := List.all_eq_true.mp h2 mIn (mem_mods6_subst mIn)
  have h4 := List.all_eq_true.mp h3 mOut (mem_mods6_subst mOut)
  have h5 := List.all_eq_true.mp h4 a (mem_mods6_subst a)
  have h6 := List.all_eq_true.mp h5 b (mem_mods6_subst b)
  rw [hpre, ha, hb] at h6
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h6
  exact ⟨h6.1.1, h6.1.2, h6.2⟩

set_option maxHeartbeats 4000000 in
private theorem invAbs_tAbsurd_all :
    [false, true].all (fun d => [Lower.l0, Lower.l1].all (fun pref =>
      mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mMid =>
        mods6.all (fun m2Mid => mods6.all (fun mOut =>
          !(invAbsPre d pref m1 mIn && invAbs d pref m1 mIn mMid m2Mid &&
            Upper.le mOut.upper mMid.upper) ||
          (Upper.le (absWit d pref m2Mid mOut).upper m2Mid.upper &&
           invAbs d pref m1 mIn mOut (absWit d pref m2Mid mOut))))))))) = true := by decide

/-- `tAbsurd` witness step for `invAbs`. -/
theorem invAbs_tAbsurd_wit {d : Bool} {pref : Lower} {m1 mIn mMid mOut m2Mid : Modality}
    (hpre : invAbsPre d pref m1 mIn = true)
    (hi : invAbs d pref m1 mIn mMid m2Mid = true)
    (hu : Upper.le mOut.upper mMid.upper = true) :
    Upper.le (absWit d pref m2Mid mOut).upper m2Mid.upper = true ∧
      invAbs d pref m1 mIn mOut (absWit d pref m2Mid mOut) = true := by
  have h0 := List.all_eq_true.mp invAbs_tAbsurd_all d (by cases d <;> simp)
  have h1 := List.all_eq_true.mp h0 pref (by cases pref <;> simp)
  have h2 := List.all_eq_true.mp h1 m1 (mem_mods6_subst m1)
  have h3 := List.all_eq_true.mp h2 mIn (mem_mods6_subst mIn)
  have h4 := List.all_eq_true.mp h3 mMid (mem_mods6_subst mMid)
  have h5 := List.all_eq_true.mp h4 m2Mid (mem_mods6_subst m2Mid)
  have h6 := List.all_eq_true.mp h5 mOut (mem_mods6_subst mOut)
  rw [hpre, hi, hu] at h6
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h6
  exact h6

/-- Input precondition for `typing_modMorphism_gen`. -/
structure CtxModPrem {tv d n : Nat} (fl : Fin n → Bool) (pref : Fin n → Lower)
    (Γ₁ Γ_in : Ctx tv d n) : Prop where
  ty : ∀ z : Fin n, (Γ₁.get z).ty = (Γ_in.get z).ty
  loans : ∀ z : Fin n, (Γ₁.get z).loans = (Γ_in.get z).loans
  wk : ∀ z : Fin n, modWk (Γ₁.get z).mod (Γ_in.get z).mod = true
  pre : ∀ z : Fin n, invAbsPre (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod = true

/-- Four-context output invariant for `typing_modMorphism_gen` (with `tAbsurd` support). -/
structure CtxInvAbs {tv d n : Nat} (fl : Fin n → Bool) (pref : Fin n → Lower)
    (Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n) : Prop where
  ty : ∀ z : Fin n, (Γ₁.get z).ty = (Γ_in.get z).ty
  loans : ∀ z : Fin n, (Γ₁.get z).loans = (Γ_in.get z).loans
  tyOut : ∀ z : Fin n, (Γ_out.get z).ty = (Γ₂.get z).ty
  loansOut : ∀ z : Fin n, (Γ_out.get z).loans = (Γ₂.get z).loans
  wk : ∀ z : Fin n, modWk (Γ₁.get z).mod (Γ_in.get z).mod = true
  pre : ∀ z : Fin n, invAbsPre (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod = true
  inv : ∀ z : Fin n,
    invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod
      (Γ_out.get z).mod (Γ₂.get z).mod = true

/-- Output input-precondition (`CtxModPrem`) derived from `CtxInvAbs`. -/
theorem CtxInvAbs.outPrem {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n} (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂) :
    CtxModPrem fl pref Γ₂ Γ_out :=
  ⟨fun z => (h.tyOut z).symm, fun z => (h.loansOut z).symm,
   fun z => (invAbs_wk (h.pre z) (h.inv z)).1,
   fun z => (invAbs_wk (h.pre z) (h.inv z)).2⟩

/-- Output modality morphism (`modWk`) derived from `CtxInvAbs`. -/
theorem CtxInvAbs.outWk {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n} (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂) :
    ∀ z : Fin n, modWk (Γ₂.get z).mod (Γ_out.get z).mod = true :=
  fun z => (invAbs_wk (h.pre z) (h.inv z)).1

/-- Output `CtxWkMod` extracted from `CtxInvAbs`. -/
theorem CtxInvAbs.toCtxWkMod {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n} (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂) :
    CtxWkMod Γ₂ Γ_out :=
  ⟨fun z => (h.tyOut z).symm, fun z => (h.loansOut z).symm, h.outWk⟩

/-- `CtxInvAbs` for identical input/output (untouched contexts). -/
theorem CtxInvAbs.untouched {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem fl pref Γ₁ Γ_in) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_in Γ₁ :=
  ⟨h.ty, h.loans, fun z => (h.ty z).symm, fun z => (h.loans z).symm, h.wk, h.pre,
   fun z => invAbs_untouched (h.pre z)⟩

private theorem modality_beq_refl (m : Modality) : (m == m) = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

private theorem modality_beq_iff (a b : Modality) : (a == b) = true ↔ a = b := by
  obtain ⟨la, ua⟩ := a
  obtain ⟨lb, ub⟩ := b
  cases la <;> cases ua <;> cases lb <;> cases ub <;> decide

private theorem modality_bne_iff (a b : Modality) : (a != b) = true ↔ a ≠ b := by
  obtain ⟨la, ua⟩ := a
  obtain ⟨lb, ub⟩ := b
  cases la <;> cases ua <;> cases lb <;> cases ub <;> decide

/-- Extending `CtxModPrem` with a common head entry on the diagonal channel. -/
theorem CtxModPrem.cons {tv d n : Nat} {fl : Fin (n+1) → Bool} {pref : Fin (n+1) → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem (fun z => fl z.succ) (fun z => pref z.succ) Γ₁ Γ_in)
    (bIn : CtxEntry tv d) (hfl0 : fl 0 = true) :
    CtxModPrem fl pref (Ctx.extend bIn Γ₁) (Ctx.extend bIn Γ_in) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z; cases z using Fin.cases with | zero => rfl | succ j => exact h.ty j
  · intro z; cases z using Fin.cases with | zero => rfl | succ j => exact h.loans j
  · intro z; cases z using Fin.cases with | zero => exact mod_wk_refl _ | succ j => exact h.wk j
  · intro z
    cases z using Fin.cases with
    | zero =>
        rw [ctx_get_zero, ctx_get_zero]
        simp only [invAbsPre, hfl0, ↓reduceIte]
        exact modality_beq_refl _
    | succ j => exact h.pre j

/-- Extending `CtxModPrem` with head entries that agree up to an explicit equation. -/
theorem CtxModPrem.cons_head {tv d n : Nat} {fl : Fin (n+1) → Bool} {pref : Fin (n+1) → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem (fun z => fl z.succ) (fun z => pref z.succ) Γ₁ Γ_in)
    (bIn₁ bIn : CtxEntry tv d) (hb : bIn₁ = bIn) (hfl0 : fl 0 = true) :
    CtxModPrem fl pref (Ctx.extend bIn₁ Γ₁) (Ctx.extend bIn Γ_in) := by
  subst hb
  exact CtxModPrem.cons h _ hfl0

/-- Region shifting preserves `CtxModPrem`. -/
theorem CtxModPrem.shiftR {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem fl pref Γ₁ Γ_in) :
    CtxModPrem fl pref Γ₁.shiftR Γ_in.shiftR := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.ty z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.loans z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get]; exact h.wk z
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get]; exact h.pre z

/-- Recording the same loan on both sides preserves `CtxModPrem`. -/
theorem CtxModPrem.addLoan {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem fl pref Γ₁ Γ_in) (x : Fin n) (l : Loan d) :
    CtxModPrem fl pref (Γ₁.addLoan x l) (Γ_in.addLoan x l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z; rw [addLoan_ty, addLoan_ty]; exact h.ty z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact congrArg (List.cons l) (h.loans x)
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.loans z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.wk x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.wk z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.pre x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.pre z

/-- Region-`0` exit preserves `CtxInvAbs`. -/
theorem CtxInvAbs.popLocal {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv (d+1) n} (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂) :
    CtxInvAbs fl pref Γ₁.popLocal Γ_in.popLocal Γ_out.popLocal Γ₂.popLocal := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.ty z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.loans z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.tyOut z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.loansOut z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get]; exact h.wk z
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get]; exact h.pre z
  · intro z
    rw [ctx_popLocal_get, ctx_popLocal_get, ctx_popLocal_get, ctx_popLocal_get]
    exact h.inv z

/-- Dropping common head entries (`tail`) preserves `CtxInvAbs`. -/
theorem CtxInvAbs.tail {tv d n : Nat} {fl : Fin (n+1) → Bool} {pref : Fin (n+1) → Lower}
    {bIn₁ bIn bOut bOut₂ : CtxEntry tv d} {A B C D : Ctx tv d n}
    (h : CtxInvAbs fl pref (Ctx.extend bIn₁ A) (Ctx.extend bIn B)
      (Ctx.extend bOut C) (Ctx.extend bOut₂ D)) :
    CtxInvAbs (fun z => fl z.succ) (fun z => pref z.succ) A B C D :=
  ⟨fun z => by have hh := h.ty z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.loans z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.tyOut z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.loansOut z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.wk z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.pre z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by
     have hh := h.inv z.succ
     rwa [ctx_get_succ, ctx_get_succ, ctx_get_succ, ctx_get_succ] at hh⟩

/-- `setMod` on all four contexts (`vVar`). -/
theorem CtxInvAbs.setMod {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in : Ctx tv d n} (h : CtxModPrem fl pref Γ₁ Γ_in) (x : Fin n)
    {mOut m₂ : Modality} (hinv : invAbs (fl x) (pref x) (Γ₁.get x).mod (Γ_in.get x).mod mOut m₂ = true) :
    CtxInvAbs fl pref Γ₁ Γ_in (Ctx.setMod Γ_in x mOut) (Ctx.setMod Γ₁ x m₂) := by
  refine ⟨h.ty, h.loans, ?_, ?_, h.wk, h.pre, ?_⟩
  · intro z; rw [ctx_setMod_ty, ctx_setMod_ty, h.ty z]
  · intro z; rw [ctx_setMod_loans, ctx_setMod_loans, h.loans z]
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_setMod_get_self, ctx_setMod_get_self]; exact hinv
    · rw [ctx_setMod_get_ne _ Γ_in hz, ctx_setMod_get_ne _ Γ₁ hz]
      exact invAbs_untouched (h.pre z)

/-- Sequential composition of `CtxInvAbs`. -/
theorem CtxInvAbs.comp {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ A B : Ctx tv d n}
    (h1 : CtxInvAbs fl pref Γ₁ Γ_in A B) (h2 : CtxInvAbs fl pref B A Γ_out Γ₂) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂ :=
  ⟨h1.ty, h1.loans, h2.tyOut, h2.loansOut, h1.wk, h1.pre,
   fun z => invAbs_comp (h1.inv z) (h2.inv z)⟩

/-- `Ctx.joinMod` on `CtxInvAbs` (`tCase` / `tCaseRef`). -/
theorem CtxInvAbs.join {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂A Γ₂B : Ctx tv d n}
    (hA : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂A) (hB : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂B) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_out (Ctx.joinMod Γ₂A Γ₂B) ∧
      CtxLe Γ₂A (Ctx.joinMod Γ₂A Γ₂B) ∧
      CtxLe Γ₂B (Ctx.joinMod Γ₂A Γ₂B) := by
  have hj : ∀ z : Fin n,
      Modality.le (Γ₂A.get z).mod ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true ∧
      Modality.le (Γ₂B.get z).mod ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true ∧
      invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod (Γ_out.get z).mod
        ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true := by
    intro z
    rw [ctx_joinMod_get]
    exact invAbs_joinWit (hA.pre z) (hA.inv z) (hB.inv z)
  refine ⟨⟨hA.ty, hA.loans, ?_, ?_, hA.wk, hA.pre, ?_⟩, ?_, ?_⟩
  · intro z; rw [ctx_joinMod_get]; exact hA.tyOut z
  · intro z; rw [ctx_joinMod_get]; exact hA.loansOut z
  · intro z; exact (hj z).2.2
  · intro z
    have h := (hj z).1
    rw [ctx_joinMod_get] at h ⊢
    exact ⟨rfl, rfl, h⟩
  · intro z
    have h := (hj z).2.1
    rw [ctx_joinMod_get] at h ⊢
    exact ⟨((hB.tyOut z).symm.trans (hA.tyOut z)).symm,
      ((hB.loansOut z).symm.trans (hA.loansOut z)).symm, h⟩

/-- `tSub` witness step for `CtxInvAbs`. -/
theorem CtxInvAbs.tSub_step {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_mid Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_mid Γ₂) (hle : CtxLe Γ_mid Γ_out) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_out (Ctx.subMod fl Γ_out Γ₂) ∧
      CtxLe Γ₂ (Ctx.subMod fl Γ_out Γ₂) := by
  have hw : ∀ z : Fin n,
      Modality.le (Γ₂.get z).mod ((Ctx.subMod fl Γ_out Γ₂).get z).mod = true ∧
      invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod (Γ_out.get z).mod
        ((Ctx.subMod fl Γ_out Γ₂).get z).mod = true := by
    intro z
    rw [ctx_subMod_get]
    exact invAbs_tSub_wit (h.pre z) (h.inv z) (hle z).2.2
  refine ⟨⟨h.ty, h.loans, ?_, ?_, h.wk, h.pre, ?_⟩, ?_⟩
  · intro z; rw [ctx_subMod_get]; exact (hle z).1.trans (h.tyOut z)
  · intro z; rw [ctx_subMod_get]; exact (hle z).2.1.trans (h.loansOut z)
  · intro z; exact (hw z).2
  · intro z
    rw [ctx_subMod_get]
    exact ⟨rfl, rfl, by have hx := (hw z).1; rwa [ctx_subMod_get] at hx⟩

/-- Transported output context for `Typing.tAbsurd`. -/
def Ctx.absurdMod {tv d n : Nat} (fl : Fin n → Bool) (pref : Fin n → Lower)
    (Γ_out Γ₂mid : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun z =>
    ⟨(Γ_out.get z).ty, absWit (fl z) (pref z) (Γ₂mid.get z).mod (Γ_out.get z).mod,
     (Γ_out.get z).loans⟩)

theorem ctx_absurdMod_get {tv d n : Nat} (fl : Fin n → Bool) (pref : Fin n → Lower)
    (Γ_out Γ₂mid : Ctx tv d n) (z : Fin n) :
    (Ctx.absurdMod fl pref Γ_out Γ₂mid).get z =
      ⟨(Γ_out.get z).ty, absWit (fl z) (pref z) (Γ₂mid.get z).mod (Γ_out.get z).mod,
       (Γ_out.get z).loans⟩ :=
  Ctx.ofFn_get n _ z

/-- `tAbsurd` witness step for `CtxInvAbs`. -/
theorem CtxInvAbs.tAbsurd_step {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_mid Γ_out Γ₂mid : Ctx tv d n}
    (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_mid Γ₂mid)
    (hs : ∀ z : Fin n, (Γ_out.get z).ty = (Γ_mid.get z).ty)
    (hu : ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_mid.get z).mod.upper = true) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_out (Ctx.absurdMod fl pref Γ_out Γ₂mid) ∧
      (∀ z : Fin n, ((Ctx.absurdMod fl pref Γ_out Γ₂mid).get z).ty = (Γ₂mid.get z).ty) ∧
      (∀ z : Fin n, Upper.le ((Ctx.absurdMod fl pref Γ_out Γ₂mid).get z).mod.upper
        (Γ₂mid.get z).mod.upper = true) := by
  have ha : ∀ z : Fin n,
      Upper.le ((Ctx.absurdMod fl pref Γ_out Γ₂mid).get z).mod.upper
        (Γ₂mid.get z).mod.upper = true ∧
      invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod (Γ_out.get z).mod
        ((Ctx.absurdMod fl pref Γ_out Γ₂mid).get z).mod = true := by
    intro z
    rw [ctx_absurdMod_get]
    exact invAbs_tAbsurd_wit (h.pre z) (h.inv z) (hu z)
  refine ⟨⟨h.ty, h.loans, ?_, ?_, h.wk, h.pre, ?_⟩, ?_, ?_⟩
  · intro z; rw [ctx_absurdMod_get]
  · intro z; rw [ctx_absurdMod_get]
  · intro z; exact (ha z).2
  · intro z; rw [ctx_absurdMod_get]; exact (hs z).trans (h.tyOut z)
  · intro z; exact (ha z).1

/-- Transported body-in context of a closure (`vLam`): each entry's body-side modality is decided
    by `closureBodyIn`. -/
def closureBodyCtx {tv d n : Nat} (mC : Modality) (Γ₁ Γ_bodyIn : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun z =>
    ⟨(Γ₁.get z).ty, closureBodyIn mC (Γ₁.get z).mod (Γ_bodyIn.get z).mod, (Γ₁.get z).loans⟩)

theorem closureBodyCtx_get {tv d n : Nat} (mC : Modality) (Γ₁ Γ_bodyIn : Ctx tv d n)
    (z : Fin n) :
    (closureBodyCtx mC Γ₁ Γ_bodyIn).get z =
      ⟨(Γ₁.get z).ty, closureBodyIn mC (Γ₁.get z).mod (Γ_bodyIn.get z).mod,
        (Γ₁.get z).loans⟩ :=
  Ctx.ofFn_get n _ z

/-- Transported leftover entry of a closure (`vLam`): a dead body entry keeps the earlier input
    modality, a captured one moves to the earlier `closureArmOut` normal form. -/
def closureOut {tv d : Nat} (mC : Modality) (bIn₁ bBodyIn : CtxEntry tv d) : CtxEntry tv d :=
  ⟨bIn₁.ty,
   (match bBodyIn.mod with
    | ⟨_, .u0⟩ => bIn₁.mod
    | ⟨.l0, .uomega⟩ => bIn₁.mod
    | _ => closureArmOut mC bIn₁.mod),
   bIn₁.loans⟩

theorem closureOut_dead {tv d : Nat} {mC : Modality} {bIn₁ bBodyIn : CtxEntry tv d}
    (h : bBodyIn.mod.upper = .u0) : closureOut mC bIn₁ bBodyIn = bIn₁ := by
  obtain ⟨ty₁, md₁, ls₁⟩ := bIn₁
  obtain ⟨tyB, mdB, lsB⟩ := bBodyIn
  obtain ⟨li, ui⟩ := mdB
  revert h
  cases ui
  · intro _; rfl
  · intro h; cases h
  · intro h; cases h

theorem closureOut_keep {tv d : Nat} {mC : Modality} {bIn₁ bBodyIn : CtxEntry tv d}
    (h : bBodyIn.mod = ⟨.l0, .uomega⟩) : closureOut mC bIn₁ bBodyIn = bIn₁ := by
  obtain ⟨ty₁, md₁, ls₁⟩ := bIn₁
  obtain ⟨tyB, mdB, lsB⟩ := bBodyIn
  dsimp only at h
  simp only [closureOut, h]

theorem closureOut_arm {tv d : Nat} {mC : Modality} {bIn₁ bBodyIn : CtxEntry tv d}
    (h : bBodyIn.mod.upper ≠ .u0) (hk : bBodyIn.mod ≠ ⟨.l0, .uomega⟩) :
    closureOut mC bIn₁ bBodyIn = ⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩ := by
  obtain ⟨ty₁, md₁, ls₁⟩ := bIn₁
  obtain ⟨tyB, mdB, lsB⟩ := bBodyIn
  obtain ⟨li, ui⟩ := mdB
  revert h hk
  cases li <;> cases ui
  · intro h _; exact absurd rfl h
  · intro _ _; rfl
  · intro _ hk; exact absurd rfl hk
  · intro h _; exact absurd rfl h
  · intro _ _; rfl
  · intro _ _; rfl

/-- A dead body entry keeps the earlier input modality (`vLam`). -/
theorem modWk_closureBodyIn_dead (mC m₁ : Modality) :
    modWk (closureBodyIn mC m₁ Modality.zero) Modality.zero = true := by
  rw [closureBodyIn_mod_zero (mC := mC) (mIn := m₁)]
  exact mod_wk_refl _

/-- A keep-out `uomega` body entry keeps `⟨l0, uomega⟩` (`vLam`). -/
theorem modWk_closureBodyIn_keep (mC m₁ : Modality) :
    modWk (closureBodyIn mC m₁ ⟨.l0, .uomega⟩) ⟨.l0, .uomega⟩ = true := by
  rw [closureBodyIn_keep]
  exact mod_wk_refl _

/-- A captured body entry lands on the earlier arm normal form (`vLam`). -/
theorem modWk_closureBodyIn_arm {mC m₁ mIn mBodyIn : Modality}
    (hm : modWk m₁ mIn = true) (hbody : mBodyIn = closureArmIn mC mIn)
    (hlive : mBodyIn.upper ≠ .u0) (hnkeep : mBodyIn ≠ ⟨.l0, .uomega⟩) (hmu : mC.upper ≠ .u0)
    (harm : closureArmIn mC mIn ≠ Modality.zero) :
    modWk (closureBodyIn mC m₁ mBodyIn) mBodyIn = true := by
  subst hbody
  rw [closureBodyIn_live hlive hnkeep]
  exact (closureArm_transport hmu hm harm).1

/-- The preserved precondition of a dead body entry (`vLam`). -/
theorem invAbsPre_closureBodyIn_dead (d : Bool) (pref : Lower) (mC m₁ : Modality) :
    invAbsPre d pref (closureBodyIn mC m₁ Modality.zero) Modality.zero = true := by
  rw [closureBodyIn_mod_zero (mC := mC) (mIn := m₁)]
  cases d <;> cases pref <;> decide

/-- The preserved precondition of a keep-out `uomega` body entry (`vLam`). -/
theorem invAbsPre_closureBodyIn_keep (d : Bool) (pref : Lower) (mC m₁ : Modality) :
    invAbsPre d pref (closureBodyIn mC m₁ ⟨.l0, .uomega⟩) ⟨.l0, .uomega⟩ = true := by
  rw [closureBodyIn_keep]
  cases d <;> cases pref <;> decide

set_option maxHeartbeats 8000000 in
/-- The preserved precondition of a captured body entry (`vLam`). -/
theorem invAbsPre_closureBodyIn_arm {d : Bool} {pref : Lower} {mC m₁ mIn mBodyIn : Modality}
    (hpre : invAbsPre d pref m₁ mIn = true) (hm : modWk m₁ mIn = true)
    (hbody : mBodyIn = closureArmIn mC mIn) (hlive : mBodyIn.upper ≠ .u0)
    (hnkeep : mBodyIn ≠ ⟨.l0, .uomega⟩)
    (hmu : mC.upper ≠ .u0) (harm : closureArmIn mC mIn ≠ Modality.zero) :
    invAbsPre d pref (closureBodyIn mC m₁ mBodyIn) mBodyIn = true := by
  subst hbody
  rw [closureBodyIn_live hlive hnkeep]
  obtain ⟨ml, mu⟩ := mC
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  revert hmu harm hm hpre
  cases d <;> cases pref <;> cases ml <;> cases mu <;> cases lI <;> cases uI <;>
    cases l₁ <;> cases u₁ <;>
    (intro hmu harm hm hpre; first
      | (exfalso; exact hmu rfl)
      | (exact absurd hpre (by decide))
      | (exact absurd hm (by decide))
      | (exact absurd harm (by decide))
      | decide)

/-- **Closure-entry transport (`vLam`)** with a computable leftover entry: the transported body-in
    entry, the leftover entry, its `modWk` relation to the source leftover and its `invAbs` witness. -/
theorem closureEntry_transport {tv d : Nat} {r : Reg d} {mC : Modality} {fl : Bool}
    {pref : Lower} {bIn bBodyIn bBodyOut bOut bIn₁ bBodyOut₁ : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut)
    (hty : bIn₁.ty = bIn.ty) (hlo : bIn₁.loans = bIn.loans)
    (hm : modWk bIn₁.mod bIn.mod = true)
    (hpre : invAbsPre fl pref bIn₁.mod bIn.mod = true)
    (hBOty : bBodyOut₁.ty = bIn.ty) (hBOlo : bBodyOut₁.loans = bIn.loans)
    (hBOdis : bBodyOut₁.mod.discharged = true) :
    ClosureEntry r mC bIn₁ ⟨bIn₁.ty, closureBodyIn mC bIn₁.mod bBodyIn.mod, bIn₁.loans⟩
        bBodyOut₁ (closureOut mC bIn₁ bBodyIn) ∧
      modWk (closureOut mC bIn₁ bBodyIn).mod bOut.mod = true ∧
      (closureOut mC bIn₁ bBodyIn).ty = bIn.ty ∧
      (closureOut mC bIn₁ bBodyIn).loans = bIn.loans ∧
      invAbs fl pref bIn₁.mod bIn.mod bOut.mod (closureOut mC bIn₁ bBodyIn).mod = true := by
  by_cases hdead : bBodyIn.mod.upper = .u0
  · obtain ⟨hzero, hout⟩ := closureEntry_dead h hdead
    have hout₁ : closureOut mC bIn₁ bBodyIn = bIn₁ := closureOut_dead hdead
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, hBOty.trans hty.symm, rfl, rfl, hBOlo.trans hlo.symm, rfl, hBOdis,
        Or.inl ⟨?_, ?_⟩⟩
      · rw [hzero]
        exact closureBodyIn_mod_zero (mC := mC) (mIn := bIn₁.mod)
      · rw [hout₁]
    · rw [hout₁, hout]
      exact hm
    · rw [hout₁]
      exact hty
    · rw [hout₁]
      exact hlo
    · rw [hout₁, hout]
      exact invAbs_untouched hpre
  · by_cases hkeep : bBodyIn.mod = ⟨.l0, .uomega⟩
    · obtain ⟨hwf, hmu, hu, hout⟩ := closureEntry_keep h hkeep
      have hout₁ : closureOut mC bIn₁ bBodyIn = bIn₁ := closureOut_keep hkeep
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hout₁, hkeep, closureBodyIn_keep]
        exact closureEntry_keep_entry hty hlo hwf hmu hm hu hBOty hBOlo hBOdis
      · rw [hout₁, hout]; exact hm
      · rw [hout₁]; exact hty
      · rw [hout₁]; exact hlo
      · rw [hout₁, hout]; exact invAbs_untouched hpre
    · obtain ⟨hwf, hmu, hlive, hbodyEq, houtEq⟩ := closureEntry_captured h hdead hkeep
      have harm : closureArmIn mC bIn.mod ≠ Modality.zero := by
        intro hc
        exact hdead (by rw [hbodyEq, hc]; rfl)
      obtain ⟨-, hwkOut, -⟩ := closureArm_transport hmu hm harm
      have hout₁ : closureOut mC bIn₁ bBodyIn = ⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩ :=
        closureOut_arm hdead hkeep
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hout₁, closureBodyIn_live hdead hkeep]
        exact closureEntry_arm_entry hty hlo hwf hmu hm harm hBOty hBOlo hBOdis
      · rw [hout₁, houtEq]
        exact hwkOut
      · rw [hout₁]
        exact hty
      · rw [hout₁]
        exact hlo
      · rw [hout₁, houtEq]
        exact invAbs_arm hpre hmu harm

/-- Recording a common loan preserves `CtxInvAbs`. -/
theorem CtxInvAbs.addLoan {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n} (h : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂)
    (x : Fin n) (l : Loan d) :
    CtxInvAbs fl pref (Γ₁.addLoan x l) (Γ_in.addLoan x l) Γ_out Γ₂ := by
  refine ⟨?_, ?_, h.tyOut, h.loansOut, ?_, ?_, ?_⟩
  · intro z; rw [addLoan_ty, addLoan_ty]; exact h.ty z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; simpa using h.loans x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.loans z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.wk x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.wk z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.pre x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.pre z
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.inv x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.inv z

/-- Forgetting a loan that was recorded on both sides preserves `CtxInvAbs`. -/
theorem CtxInvAbs.addLoan_elim {tv d n : Nat} {fl : Fin n → Bool} {pref : Fin n → Lower}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n} (x : Fin n) (l : Loan d)
    (h : CtxInvAbs fl pref (Γ₁.addLoan x l) (Γ_in.addLoan x l) Γ_out Γ₂) :
    CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂ := by
  refine ⟨?_, ?_, h.tyOut, h.loansOut, ?_, ?_, ?_⟩
  · intro z
    exact ((addLoan_ty n Γ₁ x l z).symm.trans (h.ty z)).trans (addLoan_ty n Γ_in x l z)
  · intro z
    by_cases hz : x = z
    · subst hz
      have h1 : l :: (Γ₁.get x).loans = l :: (Γ_in.get x).loans := by
        have h2 := h.loans x
        rwa [ctx_addLoan_get_self, ctx_addLoan_get_self] at h2
      injection h1 with _ h2
    · have h1 := h.loans z
      rwa [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz] at h1
  · intro z
    by_cases hz : x = z
    · subst hz
      have h1 := h.wk x
      rwa [ctx_addLoan_get_self, ctx_addLoan_get_self] at h1
    · have h1 := h.wk z
      rwa [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz] at h1
  · intro z
    by_cases hz : x = z
    · subst hz
      have h1 := h.pre x
      rwa [ctx_addLoan_get_self, ctx_addLoan_get_self] at h1
    · have h1 := h.pre z
      rwa [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz] at h1
  · intro z
    by_cases hz : x = z
    · subst hz
      have h1 := h.inv x
      rwa [ctx_addLoan_get_self, ctx_addLoan_get_self] at h1
    · have h1 := h.inv z
      rwa [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz] at h1

/-- Inductive target of `typing_modMorphism_gen`. -/
def ModMorphismGoal {tv : Nat} (Δ : TyEnv tv) {s : TermSort} {d n : Nat}
    (Γ_in : Ctx tv d n) (t : Term s tv d n) (a : Ty tv d) (Γ_out : Ctx tv d n) : Prop :=
  ∀ (fl : Fin n → Bool) (pref : Fin n → Lower) (Γ₁ : Ctx tv d n),
    CtxModPrem fl pref Γ₁ Γ_in →
    ∃ Γ₂ : Ctx tv d n, Typing Δ Γ₁ t a Γ₂ ∧ CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂

/-! ### Per-family helpers for `typing_modMorphism_gen` -/

theorem modMorph_vVar {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
    {x : Fin n} {m' : Modality}
    (hl : (Γ.get x).loans = []) (hu : Modality.use (Γ.get x).mod = some m') :
    ModMorphismGoal Δ Γ (.var x) (Γ.get x).ty (Γ.setMod x m') := by
  intro fl pref Γ₁ hp
  obtain ⟨m₂, hu₁, -, -⟩ := use_of_modWk (hp.wk x) hu
  refine ⟨Ctx.setMod Γ₁ x m₂, ?_, ?_⟩
  · rw [← hp.ty x]
    exact Typing.vVar (by rw [hp.loans x]; exact hl) hu₁
  · exact CtxInvAbs.setMod hp x (invAbs_use (hp.pre x) hu₁ hu)

theorem modMorph_vUnit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} :
    ModMorphismGoal Δ Γ .unit .unit Γ :=
  fun _ _ Γ₁ hp => ⟨Γ₁, Typing.vUnit, CtxInvAbs.untouched hp⟩

theorem modMorph_vPair {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {v1 v2 : Val tv d n} {a b : Ty tv d}
    (ih1 : ModMorphismGoal Δ Γ0 v1 a Γ1) (ih2 : ModMorphismGoal Δ Γ1 v2 b Γ2) :
    ModMorphismGoal Δ Γ0 (.pair v1 v2) (.prod a b) Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  obtain ⟨Γ₂', h2, inv2⟩ := ih2 fl pref Γ₁' inv1.outPrem
  exact ⟨Γ₂', Typing.vPair h1 h2, inv1.comp inv2⟩

theorem modMorph_vInl {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d}
    (hk : Kinding Δ b .type) (ih : ModMorphismGoal Δ Γ_in v a Γ_out) :
    ModMorphismGoal Δ Γ_in (.inl v b) (.sum a b) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.vInl h1 hk, inv1⟩

theorem modMorph_vInr {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d}
    (hk : Kinding Δ a .type) (ih : ModMorphismGoal Δ Γ_in v b Γ_out) :
    ModMorphismGoal Δ Γ_in (.inr a v) (.sum a b) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.vInr h1 hk, inv1⟩

theorem modMorph_vRoll {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {body : Ty (tv + 1) d}
    (ih : ModMorphismGoal Δ Γ_in v (body.instTV (.mu body)) Γ_out) :
    ModMorphismGoal Δ Γ_in (.roll body v) (.mu body) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.vRoll h1, inv1⟩

theorem modMorph_vAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
    {r : Reg d} {m : Modality} {g : ProtoId} {ret : Ty tv d} {aid : AlgId}
    (hk : Kinding Δ ret .type) :
    ModMorphismGoal Δ Γ (.algAct r m g ret aid) (.algAct r m g ret aid) Γ :=
  fun _ _ Γ₁ hp => ⟨Γ₁, Typing.vAlgAct hk, CtxInvAbs.untouched hp⟩

theorem modMorph_vAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
    {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId} :
    ModMorphismGoal Δ Γ (.algPass r m sig aid) (.algPass r m sig aid) Γ :=
  fun _ _ Γ₁ hp => ⟨Γ₁, Typing.vAlgPass, CtxInvAbs.untouched hp⟩

/-- `vLam` case of `typing_modMorphism_gen`. -/
theorem modMorph_vLam {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n}
    {r : Reg d} {m : Modality} {a b : Ty tv d} {e : Expr tv d (n + 1)} {m_arg_out : Modality}
    (hk : Kinding Δ a .type) (hcl : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out)
    (hdis : m_arg_out.discharged = true) (hwa : a.wfAt r = true) (hwb : b.wfAt r = true)
    (ih : ModMorphismGoal Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_bodyIn) e b
      (Ctx.extend ⟨a, m_arg_out, []⟩ Γ_bodyOut)) :
    ModMorphismGoal Δ Γ_in (.lam r m a e) (.arrow r m a b) Γ_out := by
  intro fl pref Γ₁ hp
  let Γ₁bodyIn : Ctx tv d n := closureBodyCtx m Γ₁ Γ_bodyIn
  have hΓ₁bodyIn : ∀ z : Fin n,
      Γ₁bodyIn.get z =
        ⟨(Γ₁.get z).ty, closureBodyIn m (Γ₁.get z).mod (Γ_bodyIn.get z).mod, (Γ₁.get z).loans⟩ :=
    fun z => closureBodyCtx_get m Γ₁ Γ_bodyIn z
  have hbodyPrem : CtxModPrem fl pref Γ₁bodyIn Γ_bodyIn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨hBty, -, -, -, -, -, -, -⟩ := hcl z
      show (Γ₁bodyIn.get z).ty = (Γ_bodyIn.get z).ty
      rw [hΓ₁bodyIn z]
      exact (hp.ty z).trans hBty.symm
    · intro z
      obtain ⟨-, -, -, hBlo, -, -, -, -⟩ := hcl z
      show (Γ₁bodyIn.get z).loans = (Γ_bodyIn.get z).loans
      rw [hΓ₁bodyIn z]
      exact (hp.loans z).trans hBlo.symm
    · intro z
      show modWk (Γ₁bodyIn.get z).mod (Γ_bodyIn.get z).mod = true
      rw [hΓ₁bodyIn z]
      by_cases hdead : (Γ_bodyIn.get z).mod.upper = .u0
      · obtain ⟨hzero, -⟩ := closureEntry_dead (hcl z) hdead
        rw [hzero]
        exact modWk_closureBodyIn_dead m (Γ₁.get z).mod
      · by_cases hkeep : (Γ_bodyIn.get z).mod = ⟨.l0, .uomega⟩
        · rw [hkeep]
          exact modWk_closureBodyIn_keep m (Γ₁.get z).mod
        · obtain ⟨-, hmu, -, hbodyEq, -⟩ := closureEntry_captured (hcl z) hdead hkeep
          have harm : closureArmIn m (Γ_in.get z).mod ≠ Modality.zero := by
            intro hc
            exact hdead (by rw [hbodyEq, hc]; rfl)
          exact modWk_closureBodyIn_arm (hp.wk z) hbodyEq hdead hkeep hmu harm
    · intro z
      show invAbsPre (fl z) (pref z) (Γ₁bodyIn.get z).mod (Γ_bodyIn.get z).mod = true
      rw [hΓ₁bodyIn z]
      by_cases hdead : (Γ_bodyIn.get z).mod.upper = .u0
      · obtain ⟨hzero, -⟩ := closureEntry_dead (hcl z) hdead
        rw [hzero]
        exact invAbsPre_closureBodyIn_dead (fl z) (pref z) m (Γ₁.get z).mod
      · by_cases hkeep : (Γ_bodyIn.get z).mod = ⟨.l0, .uomega⟩
        · rw [hkeep]
          exact invAbsPre_closureBodyIn_keep (fl z) (pref z) m (Γ₁.get z).mod
        · obtain ⟨-, hmu, -, hbodyEq, -⟩ := closureEntry_captured (hcl z) hdead hkeep
          have harm : closureArmIn m (Γ_in.get z).mod ≠ Modality.zero := by
            intro hc
            exact hdead (by rw [hbodyEq, hc]; rfl)
          exact invAbsPre_closureBodyIn_arm (hp.pre z) (hp.wk z) hbodyEq hdead hkeep hmu harm
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ₁bodyIn)
      (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_bodyIn) :=
    CtxModPrem.cons hbodyPrem ⟨a, Modality.meet (tyMod Δ a) m, []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = a := (inv2.tyOut 0).symm
    have hmd2 : b2.mod = m_arg_out := (invAbs_true_eq (inv2.inv 0)).2
    have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
    have hb2 : b2 = ⟨a, m_arg_out, []⟩ := by
      obtain ⟨ty2, md2, ls2⟩ := b2
      simp only at hty2 hmd2 hls2
      rw [hty2, hmd2, hls2]
    subst hb2
    have invTail : CtxInvAbs fl pref Γ₁bodyIn Γ_bodyIn Γ_bodyOut Γ₂res := inv2.tail
    have hpack : ∀ z : Fin n,
        ClosureEntry r m (Γ₁.get z)
            ⟨(Γ₁.get z).ty, closureBodyIn m (Γ₁.get z).mod (Γ_bodyIn.get z).mod,
              (Γ₁.get z).loans⟩
            (Γ₂res.get z) (closureOut m (Γ₁.get z) (Γ_bodyIn.get z)) ∧
          (closureOut m (Γ₁.get z) (Γ_bodyIn.get z)).ty = (Γ_in.get z).ty ∧
          (closureOut m (Γ₁.get z) (Γ_bodyIn.get z)).loans = (Γ_in.get z).loans ∧
          invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod (Γ_out.get z).mod
            (closureOut m (Γ₁.get z) (Γ_bodyIn.get z)).mod = true := by
      intro z
      obtain ⟨-, hBOty0, -, -, hBOlo0, -, hOutDis, -⟩ := hcl z
      have hBOty : (Γ₂res.get z).ty = (Γ_in.get z).ty := (invTail.tyOut z).symm.trans hBOty0
      have hBOlo : (Γ₂res.get z).loans = (Γ_in.get z).loans :=
        (invTail.loansOut z).symm.trans hBOlo0
      have hBOdis : (Γ₂res.get z).mod.discharged = true :=
        modWk_discharged (invTail.outWk z) hOutDis
      obtain ⟨hEntry, -, hTy, hLo, hInv⟩ := closureEntry_transport (mC := m) (hcl z)
        (hp.ty z) (hp.loans z) (hp.wk z) (hp.pre z) hBOty hBOlo hBOdis
      exact ⟨hEntry, hTy, hLo, hInv⟩
    let Γ₂outer : Ctx tv d n := Ctx.ofFn n (fun z => closureOut m (Γ₁.get z) (Γ_bodyIn.get z))
    have hΓ₂outer : ∀ z : Fin n,
        Γ₂outer.get z = closureOut m (Γ₁.get z) (Γ_bodyIn.get z) :=
      fun z => Ctx.ofFn_get n _ z
    have hclT : ClosureCtx r m Γ₁ Γ₁bodyIn Γ₂res Γ₂outer := by
      intro z
      show ClosureEntry r m (Γ₁.get z) (Γ₁bodyIn.get z) (Γ₂res.get z) (Γ₂outer.get z)
      rw [hΓ₁bodyIn z, hΓ₂outer z]
      exact (hpack z).1
    refine ⟨Γ₂outer, Typing.vLam hk hclT h2 hdis hwa hwb, ?_⟩
    refine ⟨hp.ty, hp.loans, ?_, ?_, hp.wk, hp.pre, ?_⟩
    · intro z
      obtain ⟨-, -, hOutTy, -, -, -, -, -⟩ := hcl z
      show (Γ_out.get z).ty = (Γ₂outer.get z).ty
      rw [hΓ₂outer z]
      exact hOutTy.trans (hpack z).2.1.symm
    · intro z
      obtain ⟨-, -, -, -, -, hOutLo, -, -⟩ := hcl z
      show (Γ_out.get z).loans = (Γ₂outer.get z).loans
      rw [hΓ₂outer z]
      exact hOutLo.trans (hpack z).2.2.1.symm
    · intro z
      show invAbs (fl z) (pref z) (Γ₁.get z).mod (Γ_in.get z).mod (Γ_out.get z).mod
        (Γ₂outer.get z).mod = true
      rw [hΓ₂outer z]
      exact (hpack z).2.2.2

theorem modMorph_tVal {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (ih : ModMorphismGoal Δ Γ_in v a Γ_out) :
    ModMorphismGoal Δ Γ_in (.val v) a Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tVal h1, inv1⟩

theorem modMorph_tApp {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {v1 v2 : Val tv d n} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (hle : Upper.le .u1 m.upper = true)
    (ih1 : ModMorphismGoal Δ Γ0 v1 (.arrow r m a b) Γ1)
    (ih2 : ModMorphismGoal Δ Γ1 v2 a Γ2) :
    ModMorphismGoal Δ Γ0 (.app v1 v2) b Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  obtain ⟨Γ₂', h2, inv2⟩ := ih2 fl pref Γ₁' inv1.outPrem
  exact ⟨Γ₂', Typing.tApp h1 h2 hle, inv1.comp inv2⟩

theorem modMorph_tFix {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {r : Reg d} {a : Ty tv d}
    (ih : ModMorphismGoal Δ Γ_in v (.arrow r Modality.any a a) Γ_out) :
    ModMorphismGoal Δ Γ_in (.fix v) a Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tFix h1, inv1⟩

/-- `tLet` case of `typing_modMorphism_gen`. -/
theorem modMorph_tLet {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 : Ctx tv d n} {Γ2 : Ctx tv (d + 1) n}
    {e1 : Expr tv d n} {e2 : Expr tv (d + 1) (n + 1)}
    {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d}
    {m_x_out : Modality} {ls_x_out : List (Loan (d + 1))}
    (hk : Kinding Δ a .type) (hdis : m_x_out.discharged = true)
    (hls : ls_x_out.filterMap Loan.strengthen = []) (hstr : bBody.strengthen = some b)
    (ih1 : ModMorphismGoal Δ Γ0 e1 a Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ1.shiftR) e2 bBody
      (Ctx.extend ⟨a.shiftR, m_x_out, ls_x_out⟩ Γ2)) :
    ModMorphismGoal Δ Γ0 (.letIn e1 e2) b Γ2.popLocal := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ₁'.shiftR)
      (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ1.shiftR) :=
    CtxModPrem.cons inv1.outPrem.shiftR _ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 (Fin.cases true fl) (Fin.cases .l0 pref) _ hp2
  cases Γ₂full with
  | extend b2 Γ₂body =>
      have hdis2 : b2.mod.discharged = true :=
        modWk_discharged (inv2.outWk 0) hdis
      have hty2 : b2.ty = a.shiftR := (inv2.tyOut 0).symm
      have hls' : ls_x_out = b2.loans := inv2.loansOut 0
      have hls2 : b2.loans.filterMap Loan.strengthen = [] := by
        rw [← hls', hls]
      have h2' : Typing Δ (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ₁'.shiftR) e2 bBody
          (Ctx.extend ⟨a.shiftR, b2.mod, b2.loans⟩ Γ₂body) := by
        cases b2; simp only at hty2; subst hty2; exact h2
      refine ⟨Γ₂body.popLocal, Typing.tLet h1 hk h2' hdis2 hls2 hstr, ?_⟩
      have invTail := inv2.tail
      have invPop := invTail.popLocal
      rw [ctx_shiftR_popLocal, ctx_shiftR_popLocal] at invPop
      exact inv1.comp invPop

/-- `tSplit` case of `typing_modMorphism_gen`. -/
theorem modMorph_tSplit {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {v : Val tv d n} {a1 a2 b : Ty tv d}
    {e : Expr tv d (n + 2)} {m1_out m2_out : Modality}
    (hdis2 : m2_out.discharged = true) (hdis1 : m1_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.prod a1 a2) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1))
      e b (Ctx.extend ⟨a2, m2_out, []⟩ (Ctx.extend ⟨a1, m1_out, []⟩ Γ2))) :
    ModMorphismGoal Δ Γ0 (.split v e) b Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', hv, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true (Fin.cases true fl))
      (Fin.cases .l0 (Fin.cases .l0 pref))
      (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ₁'))
      (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)) :=
    CtxModPrem.cons (CtxModPrem.cons inv1.outPrem ⟨a1, tyMod Δ a1, []⟩ rfl)
      ⟨a2, tyMod Δ a2, []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 (Fin.cases true (Fin.cases true fl))
    (Fin.cases .l0 (Fin.cases .l0 pref)) _ hp2
  cases Γ₂full with
  | extend b2 rest =>
    cases rest with
    | extend b2' Γ₂res =>
      have hty2 : b2.ty = a2 := (inv2.tyOut 0).symm
      have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
      have hmd2 : b2.mod = m2_out := (invAbs_true_eq (inv2.inv 0)).2
      have hty1 : b2'.ty = a1 := (inv2.tyOut (Fin.succ 0)).symm
      have hls1 : b2'.loans = [] := (inv2.loansOut (Fin.succ 0)).symm
      have hmd1 : b2'.mod = m1_out := (invAbs_true_eq (inv2.inv (Fin.succ 0))).2
      have hb2 : b2 = ⟨a2, m2_out, []⟩ := by
        obtain ⟨ty2, md2, ls2⟩ := b2
        simp only at hty2 hmd2 hls2
        rw [hty2, hmd2, hls2]
      have hb2' : b2' = ⟨a1, m1_out, []⟩ := by
        obtain ⟨ty1, md1, ls1⟩ := b2'
        simp only at hty1 hmd1 hls1
        rw [hty1, hmd1, hls1]
      subst hb2
      subst hb2'
      have invT1 : CtxInvAbs (Fin.cases true fl) (Fin.cases .l0 pref)
          (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ₁') (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)
          (Ctx.extend ⟨a1, m1_out, []⟩ Γ2) (Ctx.extend ⟨a1, m1_out, []⟩ Γ₂res) := inv2.tail
      have invT : CtxInvAbs fl pref Γ₁' Γ1 Γ2 Γ₂res := invT1.tail
      exact ⟨Γ₂res, Typing.tSplit hv h2 hdis2 hdis1, inv1.comp invT⟩

/-- `tCase` case of `typing_modMorphism_gen`. -/
theorem modMorph_tCase {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ_out : Ctx tv d n} {v : Val tv d n} {a1 a2 b : Ty tv d}
    {e1 e2 : Expr tv d (n + 1)} {m1_out m2_out : Modality}
    (hdis1 : m1_out.discharged = true) (hdis2 : m2_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.sum a1 a2) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1) e1 b (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out))
    (ih3 : ModMorphismGoal Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1) e2 b (Ctx.extend ⟨a2, m2_out, []⟩ Γ_out)) :
    ModMorphismGoal Δ Γ0 (.case v e1 e2) b Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', hv, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ₁') (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨a1, tyMod Δ a1, []⟩ rfl
  have hp3 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ₁') (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨a2, tyMod Δ a2, []⟩ rfl
  obtain ⟨Γ₂Afull, hA, invA⟩ := ih2 _ _ _ hp2
  obtain ⟨Γ₂Bfull, hB, invB⟩ := ih3 _ _ _ hp3
  cases Γ₂Afull with
  | extend bA Γ₂A =>
    cases Γ₂Bfull with
    | extend bB Γ₂B =>
      have htyA : bA.ty = a1 := (invA.tyOut 0).symm
      have hlsA : bA.loans = [] := (invA.loansOut 0).symm
      have hmdA : bA.mod = m1_out := (invAbs_true_eq (invA.inv 0)).2
      have htyB : bB.ty = a2 := (invB.tyOut 0).symm
      have hlsB : bB.loans = [] := (invB.loansOut 0).symm
      have hmdB : bB.mod = m2_out := (invAbs_true_eq (invB.inv 0)).2
      have hbA : bA = ⟨a1, m1_out, []⟩ := by
        obtain ⟨tyA, mdA, lsA⟩ := bA
        simp only at htyA hmdA hlsA
        rw [htyA, hmdA, hlsA]
      have hbB : bB = ⟨a2, m2_out, []⟩ := by
        obtain ⟨tyB, mdB, lsB⟩ := bB
        simp only at htyB hmdB hlsB
        rw [htyB, hmdB, hlsB]
      subst hbA
      subst hbB
      have invA' : CtxInvAbs fl pref Γ₁' Γ1 Γ_out Γ₂A := invA.tail
      have invB' : CtxInvAbs fl pref Γ₁' Γ1 Γ_out Γ₂B := invB.tail
      obtain ⟨invJ, hleA, hleB⟩ := CtxInvAbs.join invA' invB'
      refine ⟨Ctx.joinMod Γ₂A Γ₂B, Typing.tCase hv ?_ ?_ hdis1 hdis2, inv1.comp invJ⟩
      · exact Typing.tSub hA (ctxLe_extend_cons hleA ⟨a1, m1_out, []⟩)
      · exact Typing.tSub hB (ctxLe_extend_cons hleB ⟨a2, m2_out, []⟩)

/-- `tAbsurd` case of `typing_modMorphism_gen`. -/
theorem modMorph_tAbsurd {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hs : ∀ z : Fin n, (Γ_out.get z).ty = (Γ_mid.get z).ty)
    (hu : ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_mid.get z).mod.upper = true)
    (ih : ModMorphismGoal Δ Γ_in v .bot Γ_mid) :
    ModMorphismGoal Δ Γ_in (.absurd a v) a Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂mid, h1, inv1⟩ := ih fl pref Γ₁ hp
  obtain ⟨invOut, hty, hup⟩ := inv1.tAbsurd_step hs hu
  exact ⟨Ctx.absurdMod fl pref Γ_out Γ₂mid, Typing.tAbsurd h1 hty hup, invOut⟩

/-- `tBorrowLocal` case of `typing_modMorphism_gen`. -/
theorem modMorph_borrowLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in : Ctx tv d n} {Γ_mid : Ctx tv (d + 1) n}
    {x : Fin n} {bk : BorrowKind} {e : Expr tv (d + 1) (n + 1)}
    {bBody : Ty tv (d + 1)} {b : Ty tv d}
    {m_ref_out : Modality} {ls_ref_out : List (Loan (d + 1))}
    (hcan : canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true)
    (hdis : m_ref_out.discharged = true)
    (hls : ls_ref_out.filterMap Loan.strengthen = []) (hstr : bBody.strengthen = some b)
    (ih : ModMorphismGoal Δ
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in.shiftR x ⟨.local 0, bk⟩))
      e bBody
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, m_ref_out, ls_ref_out⟩ Γ_mid)) :
    ModMorphismGoal Δ Γ_in (.borrowLocal bk x e) b Γ_mid.popLocal := by
  intro fl pref Γ₁ hp
  have hcan₁ : canBorrow bk (Γ₁.get x).mod (Γ₁.get x).loans = true :=
    canBorrow_of_modWk (hp.wk x) (hp.loans x) hcan
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ₁.get x).ty.shiftR, bk.toRefMod, []⟩
        (Ctx.addLoan Γ₁.shiftR x ⟨.local 0, bk⟩))
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in.shiftR x ⟨.local 0, bk⟩)) :=
    CtxModPrem.cons_head (hp.shiftR.addLoan x ⟨.local 0, bk⟩)
      ⟨.ref (.local 0) bk.toRefMod (Γ₁.get x).ty.shiftR, bk.toRefMod, []⟩
      ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
      (by rw [hp.ty x]) rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = .ref (.local 0) bk.toRefMod (Γ₁.get x).ty.shiftR := by
      rw [hp.ty x]
      exact (inv2.tyOut 0).symm
    have hmd2 : b2.mod = m_ref_out := (invAbs_true_eq (inv2.inv 0)).2
    have hls2 : b2.loans.filterMap Loan.strengthen = [] := by
      have hbb : b2.loans = ls_ref_out := (inv2.loansOut 0).symm
      rw [hbb]
      exact hls
    have h2' : Typing Δ (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ₁.get x).ty.shiftR,
        bk.toRefMod, []⟩ (Ctx.addLoan Γ₁.shiftR x ⟨.local 0, bk⟩)) e bBody
        (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ₁.get x).ty.shiftR, m_ref_out, b2.loans⟩
          Γ₂res) := by
      cases b2
      simp only at hty2 hmd2
      subst hty2
      subst hmd2
      exact h2
    have invTail : CtxInvAbs fl pref (Ctx.addLoan Γ₁.shiftR x ⟨.local 0, bk⟩)
        (Ctx.addLoan Γ_in.shiftR x ⟨.local 0, bk⟩) Γ_mid Γ₂res := inv2.tail
    have invShift : CtxInvAbs fl pref Γ₁.shiftR Γ_in.shiftR Γ_mid Γ₂res :=
      invTail.addLoan_elim x ⟨.local 0, bk⟩
    have invPop := invShift.popLocal
    rw [ctx_shiftR_popLocal, ctx_shiftR_popLocal] at invPop
    exact ⟨Γ₂res.popLocal, Typing.tBorrowLocal hcan₁ h2' hdis hls2 hstr, invPop⟩

/-- `tBorrowOuter` case of `typing_modMorphism_gen`. -/
theorem modMorph_borrowOuter {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Fin d} {x : Fin n} {bk : BorrowKind}
    {e : Expr tv d (n + 1)} {b : Ty tv d} {m_ref_out : Modality}
    (hwf : (Γ_in.get x).ty.wfAt (.local r) = true)
    (hcan : canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true)
    (hdis : m_ref_out.discharged = true)
    (ih : ModMorphismGoal Δ
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in x ⟨.local r, bk⟩))
      e b
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, m_ref_out, []⟩ Γ_out)) :
    ModMorphismGoal Δ Γ_in (.borrowOuter r bk x e) b Γ_out := by
  intro fl pref Γ₁ hp
  have hcan₁ : canBorrow bk (Γ₁.get x).mod (Γ₁.get x).loans = true :=
    canBorrow_of_modWk (hp.wk x) (hp.loans x) hcan
  have hwf₁ : (Γ₁.get x).ty.wfAt (.local r) = true := by
    rw [hp.ty x]
    exact hwf
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ₁.get x).ty, bk.toRefMod, []⟩
        (Ctx.addLoan Γ₁ x ⟨.local r, bk⟩))
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in x ⟨.local r, bk⟩)) :=
    CtxModPrem.cons_head (hp.addLoan x ⟨.local r, bk⟩)
      ⟨.ref (.local r) bk.toRefMod (Γ₁.get x).ty, bk.toRefMod, []⟩
      ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
      (by rw [hp.ty x]) rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = .ref (.local r) bk.toRefMod (Γ₁.get x).ty := by
      rw [hp.ty x]
      exact (inv2.tyOut 0).symm
    have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
    have hmd2 : b2.mod = m_ref_out := (invAbs_true_eq (inv2.inv 0)).2
    have h2' : Typing Δ (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ₁.get x).ty, bk.toRefMod, []⟩
        (Ctx.addLoan Γ₁ x ⟨.local r, bk⟩)) e b
        (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ₁.get x).ty, m_ref_out, []⟩ Γ₂res) := by
      cases b2
      simp only at hty2 hls2 hmd2
      subst hty2
      subst hls2
      subst hmd2
      exact h2
    have invTail : CtxInvAbs fl pref (Ctx.addLoan Γ₁ x ⟨.local r, bk⟩)
        (Ctx.addLoan Γ_in x ⟨.local r, bk⟩) Γ_out Γ₂res := inv2.tail
    have invIn : CtxInvAbs fl pref Γ₁ Γ_in Γ_out Γ₂res :=
      invTail.addLoan_elim x ⟨.local r, bk⟩
    exact ⟨Γ₂res, Typing.tBorrowOuter hwf₁ hcan₁ h2' hdis, invIn⟩

theorem modMorph_tNew {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Reg d} {v : Val tv d n} {a : Ty tv d}
    (hlow : (tyMod Δ a).lower = .l0) (hk : Kinding Δ a .type) (hwa : a.wfAt r = true)
    (ih : ModMorphismGoal Δ Γ_in v a Γ_out) :
    ModMorphismGoal Δ Γ_in (.refNew r v) (.ref r Modality.aff a) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, h1, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tNew hlow hk hwa h1, inv1⟩

theorem modMorph_tGet {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Reg d} {mRef : Modality} {v : Val tv d n} {a : Ty tv d}
    (h1 : Upper.le .u1 mRef.upper = true) (h2 : Upper.le .uomega (tyMod Δ a).upper = true)
    (hk : Kinding Δ a .type) (ih : ModMorphismGoal Δ Γ_in v (.ref r mRef a) Γ_out) :
    ModMorphismGoal Δ Γ_in (.get v) a Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tGet h1 h2 hk hv, inv1⟩

theorem modMorph_tReplace {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {r : Reg d} {v1 v2 : Val tv d n} {a : Ty tv d}
    (hk : Kinding Δ a .type)
    (ih1 : ModMorphismGoal Δ Γ0 v1 (.ref r Modality.aff a) Γ1)
    (ih2 : ModMorphismGoal Δ Γ1 v2 a Γ2) :
    ModMorphismGoal Δ Γ0 (.replace v1 v2) a Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  obtain ⟨Γ₂', h2, inv2⟩ := ih2 fl pref Γ₁' inv1.outPrem
  exact ⟨Γ₂', Typing.tReplace hk h1 h2, inv1.comp inv2⟩

theorem modMorph_tReborrow {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r r' : Reg d} {m m' : Modality} {v : Val tv d n} {a : Ty tv d}
    (h1 : Reg.le r' r = true) (h2 : Modality.sat m m' = true)
    (h3 : Upper.le .u1 m.upper = true) (hk : Kinding Δ a .unsized)
    (ih : ModMorphismGoal Δ Γ_in v (.ref r m a) Γ_out) :
    ModMorphismGoal Δ Γ_in (.reborrow r' m' v) (.ref r' m' a) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tReborrow h1 h2 h3 hk hv, inv1⟩

theorem modMorph_tReborrowNested {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r1 r2 r' : Reg d} {m1 m2 m' : Modality}
    {v : Val tv d n} {a : Ty tv d}
    (h1 : Reg.le r' r1 = true) (h2 : Reg.le r' r2 = true)
    (h3 : Upper.le .u1 m1.upper = true) (h4 : Upper.le .u1 m2.upper = true)
    (hsat : Modality.sat ⟨.l0, Upper.join m1.upper m2.upper⟩ m' = true)
    (hk : Kinding Δ a .unsized)
    (ih : ModMorphismGoal Δ Γ_in v (.ref r1 m1 (.ref r2 m2 a)) Γ_out) :
    ModMorphismGoal Δ Γ_in (.reborrowNested r' m' v) (.ref r' m' a) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tReborrowNested h1 h2 h3 h4 hsat hk hv, inv1⟩

theorem modMorph_tToDyn {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId}
    {v : Val tv d n} {bRet : Ty tv d}
    (ih : ModMorphismGoal Δ Γ_in v (.ref r m (.algPass r m sig aid)) Γ_out) :
    ModMorphismGoal Δ Γ_in (.toDyn sig v) (.ref r m (.dyn sig bRet)) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tToDyn hv, inv1⟩

theorem modMorph_tProjRefFst {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 : Ty tv d}
    (ih : ModMorphismGoal Δ Γ_in v (.ref r m (.prod a1 a2)) Γ_out) :
    ModMorphismGoal Δ Γ_in (.projRef true v) (.ref r m a1) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tProjRefFst hv, inv1⟩

theorem modMorph_tProjRefSnd {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 : Ty tv d}
    (ih : ModMorphismGoal Δ Γ_in v (.ref r m (.prod a1 a2)) Γ_out) :
    ModMorphismGoal Δ Γ_in (.projRef false v) (.ref r m a2) Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂, hv, inv1⟩ := ih fl pref Γ₁ hp
  exact ⟨Γ₂, Typing.tProjRefSnd hv, inv1⟩

/-- `tSplitRef` case of `typing_modMorphism_gen`. -/
theorem modMorph_tSplitRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
    {a1 a2 b : Ty tv d} {e : Expr tv d (n + 2)} {m1_out m2_out : Modality}
    (hdis2 : m2_out.discharged = true) (hdis1 : m1_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.ref r m (.prod a1 a2)) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1))
      e b (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ2))) :
    ModMorphismGoal Δ Γ0 (.splitRef v e) b Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', hv, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true (Fin.cases true fl))
      (Fin.cases .l0 (Fin.cases .l0 pref))
      (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ₁'))
      (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)) :=
    CtxModPrem.cons (CtxModPrem.cons inv1.outPrem ⟨.ref r m a1, m, []⟩ rfl)
      ⟨.ref r m a2, m, []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 (Fin.cases true (Fin.cases true fl))
    (Fin.cases .l0 (Fin.cases .l0 pref)) _ hp2
  cases Γ₂full with
  | extend b2 rest =>
    cases rest with
    | extend b2' Γ₂res =>
      have hty2 : b2.ty = .ref r m a2 := (inv2.tyOut 0).symm
      have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
      have hmd2 : b2.mod = m2_out := (invAbs_true_eq (inv2.inv 0)).2
      have hty1 : b2'.ty = .ref r m a1 := (inv2.tyOut (Fin.succ 0)).symm
      have hls1 : b2'.loans = [] := (inv2.loansOut (Fin.succ 0)).symm
      have hmd1 : b2'.mod = m1_out := (invAbs_true_eq (inv2.inv (Fin.succ 0))).2
      have hb2 : b2 = ⟨.ref r m a2, m2_out, []⟩ := by
        obtain ⟨ty2, md2, ls2⟩ := b2
        simp only at hty2 hmd2 hls2
        rw [hty2, hmd2, hls2]
      have hb2' : b2' = ⟨.ref r m a1, m1_out, []⟩ := by
        obtain ⟨ty1, md1, ls1⟩ := b2'
        simp only at hty1 hmd1 hls1
        rw [hty1, hmd1, hls1]
      subst hb2
      subst hb2'
      have invT1 : CtxInvAbs (Fin.cases true fl) (Fin.cases .l0 pref)
          (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ₁') (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)
          (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ2)
          (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ₂res) := inv2.tail
      have invT : CtxInvAbs fl pref Γ₁' Γ1 Γ2 Γ₂res := invT1.tail
      exact ⟨Γ₂res, Typing.tSplitRef hv h2 hdis2 hdis1, inv1.comp invT⟩

/-- `tCaseRef` case of `typing_modMorphism_gen`. -/
theorem modMorph_tCaseRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ_out : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
    {a1 a2 b : Ty tv d} {e1 e2 : Expr tv d (n + 1)} {m1_out m2_out : Modality}
    (hdis1 : m1_out.discharged = true) (hdis2 : m2_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.ref r m (.sum a1 a2)) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1) e1 b
      (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ_out))
    (ih3 : ModMorphismGoal Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ1) e2 b
      (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ Γ_out)) :
    ModMorphismGoal Δ Γ0 (.caseRef v e1 e2) b Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', hv, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ₁') (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨.ref r m a1, m, []⟩ rfl
  have hp3 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ₁') (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨.ref r m a2, m, []⟩ rfl
  obtain ⟨Γ₂Afull, hA, invA⟩ := ih2 _ _ _ hp2
  obtain ⟨Γ₂Bfull, hB, invB⟩ := ih3 _ _ _ hp3
  cases Γ₂Afull with
  | extend bA Γ₂A =>
    cases Γ₂Bfull with
    | extend bB Γ₂B =>
      have htyA : bA.ty = .ref r m a1 := (invA.tyOut 0).symm
      have hlsA : bA.loans = [] := (invA.loansOut 0).symm
      have hmdA : bA.mod = m1_out := (invAbs_true_eq (invA.inv 0)).2
      have htyB : bB.ty = .ref r m a2 := (invB.tyOut 0).symm
      have hlsB : bB.loans = [] := (invB.loansOut 0).symm
      have hmdB : bB.mod = m2_out := (invAbs_true_eq (invB.inv 0)).2
      have hbA : bA = ⟨.ref r m a1, m1_out, []⟩ := by
        obtain ⟨tyA, mdA, lsA⟩ := bA
        simp only at htyA hmdA hlsA
        rw [htyA, hmdA, hlsA]
      have hbB : bB = ⟨.ref r m a2, m2_out, []⟩ := by
        obtain ⟨tyB, mdB, lsB⟩ := bB
        simp only at htyB hmdB hlsB
        rw [htyB, hmdB, hlsB]
      subst hbA
      subst hbB
      have invA' : CtxInvAbs fl pref Γ₁' Γ1 Γ_out Γ₂A := invA.tail
      have invB' : CtxInvAbs fl pref Γ₁' Γ1 Γ_out Γ₂B := invB.tail
      obtain ⟨invJ, hleA, hleB⟩ := CtxInvAbs.join invA' invB'
      refine ⟨Ctx.joinMod Γ₂A Γ₂B, Typing.tCaseRef hv ?_ ?_ hdis1 hdis2, inv1.comp invJ⟩
      · exact Typing.tSub hA (ctxLe_extend_cons hleA ⟨.ref r m a1, m1_out, []⟩)
      · exact Typing.tSub hB (ctxLe_extend_cons hleB ⟨.ref r m a2, m2_out, []⟩)

/-- `tWithAlgPass` case of `typing_modMorphism_gen`. -/
theorem modMorph_tWithAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality} {sig : SigId} {aid : AlgId}
    {vAlg : Val tv d n} {e : Expr tv d (n + 1)} {bRet : Ty tv d} {m0_out : Modality}
    (hle : Reg.le r rAlg = true) (hdis : m0_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 vAlg (.algPass rAlg m0 sig aid) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1) e bRet
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ Γ2)) :
    ModMorphismGoal Δ Γ0 (.withAlgPass r vAlg e) bRet Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ₁')
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨.algPass rAlg m0 sig aid, m0, []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = .algPass rAlg m0 sig aid := (inv2.tyOut 0).symm
    have hmd2 : b2.mod = m0_out := (invAbs_true_eq (inv2.inv 0)).2
    have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
    have hb2 : b2 = ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ := by
      obtain ⟨ty2, md2, ls2⟩ := b2
      simp only at hty2 hmd2 hls2
      rw [hty2, hmd2, hls2]
    subst hb2
    have invT : CtxInvAbs fl pref Γ₁' Γ1 Γ2 Γ₂res := inv2.tail
    exact ⟨Γ₂res, Typing.tWithAlgPass h1 hle h2 hdis, inv1.comp invT⟩

/-- `tWithAlgAct` case of `typing_modMorphism_gen`. -/
theorem modMorph_tWithAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 : Ctx tv d n} {Γ2 : Ctx tv (d + 1) n}
    {r rAlg : Reg d} {m0 : Modality} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)} {aid : AlgId}
    {vAlg : Val tv d n} {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d}
    {m0_out : Modality} {ls0_out : List (Loan (d + 1))}
    (hproto : Δ.protos g = some proto) (hle : Reg.le r rAlg = true) (hup : Upper.le .u1 m0.upper = true)
    (hdis : m0_out.discharged = true) (hls : ls0_out.filterMap Loan.strengthen = [])
    (hstr : bBody.strengthen = some bRet)
    (ih1 : ModMorphismGoal Δ Γ0 vAlg (.algAct rAlg m0 g bRet aid) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ1.shiftR) e bBody
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩ Γ2)) :
    ModMorphismGoal Δ Γ0 (.withAlgAct r vAlg e) bRet Γ2.popLocal := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ₁'.shiftR)
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ1.shiftR) :=
    CtxModPrem.cons inv1.outPrem.shiftR ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = .contP (.local 0) m0 g proto.q0.val := (inv2.tyOut 0).symm
    have hmd2 : b2.mod = m0_out := (invAbs_true_eq (inv2.inv 0)).2
    have hls2 : b2.loans.filterMap Loan.strengthen = [] := by
      have hbb : b2.loans = ls0_out := (inv2.loansOut 0).symm
      rw [hbb]
      exact hls
    have h2' : Typing Δ (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ₁'.shiftR)
        e bBody (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, b2.loans⟩ Γ₂res) := by
      cases b2
      simp only at hty2 hmd2
      subst hty2
      subst hmd2
      exact h2
    have invT : CtxInvAbs fl pref Γ₁'.shiftR Γ1.shiftR Γ2 Γ₂res := inv2.tail
    have invPop := invT.popLocal
    rw [ctx_shiftR_popLocal, ctx_shiftR_popLocal] at invPop
    exact ⟨Γ₂res.popLocal,
      Typing.tWithAlgAct hproto h1 hle hup h2' hdis hls2 hstr, inv1.comp invPop⟩

/-- `tUnroll` case of `typing_modMorphism_gen`. -/
theorem modMorph_tUnroll {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {v : Val tv d n} {body : Ty (tv + 1) d}
    {e : Expr tv d (n + 1)} {b : Ty tv d} {m_out : Modality}
    (hdis : m_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.mu body) Γ1)
    (ih2 : ModMorphismGoal Δ
      (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1)
      e b (Ctx.extend ⟨body.instTV (.mu body), m_out, []⟩ Γ2)) :
    ModMorphismGoal Δ Γ0 (.unroll v e) b Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  have hp2 : CtxModPrem (Fin.cases true fl) (Fin.cases .l0 pref)
      (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ₁')
      (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1) :=
    CtxModPrem.cons inv1.outPrem ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ rfl
  obtain ⟨Γ₂full, h2, inv2⟩ := ih2 _ _ _ hp2
  cases Γ₂full with
  | extend b2 Γ₂res =>
    have hty2 : b2.ty = body.instTV (.mu body) := (inv2.tyOut 0).symm
    have hmd2 : b2.mod = m_out := (invAbs_true_eq (inv2.inv 0)).2
    have hls2 : b2.loans = [] := (inv2.loansOut 0).symm
    have hb2 : b2 = ⟨body.instTV (.mu body), m_out, []⟩ := by
      obtain ⟨ty2, md2, ls2⟩ := b2
      simp only at hty2 hmd2 hls2
      rw [hty2, hmd2, hls2]
    subst hb2
    have invT : CtxInvAbs fl pref Γ₁' Γ1 Γ2 Γ₂res := inv2.tail
    exact ⟨Γ₂res, Typing.tUnroll h1 h2 hdis, inv1.comp invT⟩

theorem modMorph_tResume {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {r : Reg d} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)}
    {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)} {qP : Fin proto.nP}
    {mK : Modality} {vK v : Val tv d n} {bRet : Ty tv d}
    (hproto : Δ.protos g = some proto) (hres : proto.isResuming qD = true)
    (hdelta : proto.deltaD qD beta = .inl qP)
    (hobl : proto.obligD qD = .mustCleanup → mK.lower = .l1)
    (hup : Upper.le .u1 mK.upper = true)
    (ih1 : ModMorphismGoal Δ Γ0 vK (.contD r mK g qD.val bRet) Γ1)
    (ih2 : ModMorphismGoal Δ Γ1 v (Ty.liftClosed tv d (proto.payloadD qD beta)) Γ2) :
    ModMorphismGoal Δ Γ0 (.resume vK beta.val v) bRet Γ2 := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₁', h1, inv1⟩ := ih1 fl pref Γ₁ hp
  obtain ⟨Γ₂', h2, inv2⟩ := ih2 fl pref Γ₁' inv1.outPrem
  exact ⟨Γ₂', Typing.tResume hproto hres hdelta hobl hup h1 h2, inv1.comp inv2⟩

theorem modMorph_tSub {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hle : CtxLe Γ_mid Γ_out)
    (ih : ModMorphismGoal Δ Γ_in t a Γ_mid) :
    ModMorphismGoal Δ Γ_in t a Γ_out := by
  intro fl pref Γ₁ hp
  obtain ⟨Γ₂mid, h1, inv1⟩ := ih fl pref Γ₁ hp
  obtain ⟨invOut, hle2⟩ := inv1.tSub_step hle
  exact ⟨Ctx.subMod fl Γ_out Γ₂mid, Typing.tSub h1 hle2, invOut⟩

/-- Generalized modality-morphism transport over `CtxInvAbs`. -/
theorem typing_modMorphism_gen {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ModMorphismGoal Δ Γ_in t a Γ_out := by
  induction ht with
  | vVar hl hu => exact modMorph_vVar hl hu
  | vUnit => exact modMorph_vUnit
  | vPair _ _ ih1 ih2 => exact modMorph_vPair ih1 ih2
  | vInl _ hk ih => exact modMorph_vInl hk ih
  | vInr _ hk ih => exact modMorph_vInr hk ih
  | vLam hk hcl _ hdis hwa hwb ih => exact modMorph_vLam hk hcl hdis hwa hwb ih
  | tVal _ ih => exact modMorph_tVal ih
  | tApp _ _ hle ih1 ih2 => exact modMorph_tApp hle ih1 ih2
  | tLet _ hk _ hdis hls hstr ih1 ih2 => exact modMorph_tLet hk hdis hls hstr ih1 ih2
  | tSplit _ _ hdis2 hdis1 ih1 ih2 => exact modMorph_tSplit hdis2 hdis1 ih1 ih2
  | tCase _ _ _ hdis1 hdis2 ih1 ih2 ih3 => exact modMorph_tCase hdis1 hdis2 ih1 ih2 ih3
  | tFix _ ih => exact modMorph_tFix ih
  | tAbsurd _ hs hu ih => exact modMorph_tAbsurd hs hu ih
  | tBorrowLocal hcan _ hdis hls hstr ih => exact modMorph_borrowLocal hcan hdis hls hstr ih
  | tBorrowOuter hwf hcan _ hdis ih => exact modMorph_borrowOuter hwf hcan hdis ih
  | tNew hlow hk hwa _ ih => exact modMorph_tNew hlow hk hwa ih
  | tGet h1 h2 hk _ ih => exact modMorph_tGet h1 h2 hk ih
  | tReplace hk _ _ ih1 ih2 => exact modMorph_tReplace hk ih1 ih2
  | tReborrow h1 h2 h3 hk _ ih => exact modMorph_tReborrow h1 h2 h3 hk ih
  | tReborrowNested h1 h2 h3 h4 hsat hk _ ih => exact modMorph_tReborrowNested h1 h2 h3 h4 hsat hk ih
  | tToDyn _ ih => exact modMorph_tToDyn ih
  | tProjRefFst _ ih => exact modMorph_tProjRefFst ih
  | tProjRefSnd _ ih => exact modMorph_tProjRefSnd ih
  | tSplitRef _ _ hdis2 hdis1 ih1 ih2 => exact modMorph_tSplitRef hdis2 hdis1 ih1 ih2
  | tCaseRef _ _ _ hdis1 hdis2 ih1 ih2 ih3 => exact modMorph_tCaseRef hdis1 hdis2 ih1 ih2 ih3
  | tWithAlgPass _ hle _ hdis ih1 ih2 => exact modMorph_tWithAlgPass hle hdis ih1 ih2
  | tWithAlgAct hproto _ hle hup _ hdis hls hstr ih1 ih2 =>
      exact modMorph_tWithAlgAct hproto hle hup hdis hls hstr ih1 ih2
  | vRoll _ ih => exact modMorph_vRoll ih
  | tUnroll _ _ hdis ih1 ih2 => exact modMorph_tUnroll hdis ih1 ih2
  | vAlgAct hk => exact modMorph_vAlgAct hk
  | vAlgPass => exact modMorph_vAlgPass
  | tResume hproto hres hdelta hobl hup _ _ ih1 ih2 =>
      exact modMorph_tResume hproto hres hdelta hobl hup ih1 ih2
  | tSub _ hle ih => exact modMorph_tSub hle ih

/-- **Modality morphism transport (`typing_modMorphism`).**  Any typing derivation transports
    along `CtxWkMod Γ₁ Γ_in`, yielding a `CtxWkMod`-related output context `Γ₂`. -/
theorem typing_modMorphism {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) (Γ₁ : Ctx tv d n) (hwk : CtxWkMod Γ₁ Γ_in) :
    ∃ Γ₂ : Ctx tv d n, Typing Δ Γ₁ t a Γ₂ ∧ CtxWkMod Γ₂ Γ_out := by
  let fl : Fin n → Bool := fun z => ((Γ₁.get z).mod == (Γ_in.get z).mod)
  let pref : Fin n → Lower := fun z => (Γ₁.get z).mod.lower
  have hp : CtxModPrem fl pref Γ₁ Γ_in := by
    refine ⟨hwk.ty, hwk.loans, hwk.mod, ?_⟩
    intro z
    rcases modWk_dich (hwk.mod z) with heq | hP
    · have hfl : fl z = true := (modality_beq_iff _ _).mpr heq
      simp only [invAbsPre, hfl, ↓reduceIte]
      exact (modality_beq_iff _ _).mpr heq
    · cases hfl : fl z with
      | true =>
          have heq : (Γ₁.get z).mod = (Γ_in.get z).mod := (modality_beq_iff _ _).mp hfl
          simp only [invAbsPre, ↓reduceIte]
          exact (modality_beq_iff _ _).mpr heq
      | false =>
          have hne : (Γ₁.get z).mod ≠ (Γ_in.get z).mod := by
            intro hc
            have h1 : fl z = true := (modality_beq_iff _ _).mpr hc
            rw [h1] at hfl
            exact Bool.noConfusion hfl
          have hneB : ((Γ₁.get z).mod != (Γ_in.get z).mod) = true :=
            (modality_bne_iff _ _).mpr hne
          simp only [invAbsPre, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨hP, hwk.mod z⟩, Or.inl (Or.inl ?_)⟩, Or.inl hneB⟩
          show ((Γ₁.get z).mod.lower == (Γ₁.get z).mod.lower) = true
          cases (Γ₁.get z).mod.lower <;> rfl
  obtain ⟨Γ₂, ht', inv⟩ := typing_modMorphism_gen ht fl pref Γ₁ hp
  exact ⟨Γ₂, ht', inv.toCtxWkMod⟩



end Irinquia.Proofs
