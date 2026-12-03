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
  sorry -- TODO(pi): build Γ₁bodyIn via `closureBodyIn`, call `ih` with per-entry channel flag, lift via `closureEntry_exists` & `invAbs_arm`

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
  sorry -- TODO(pi): mirror `modMorph_tLet` with two `CtxModPrem.cons` and two `CtxInvAbs.tail`

/-- `tCase` case of `typing_modMorphism_gen`. -/
theorem modMorph_tCase {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ_out : Ctx tv d n} {v : Val tv d n} {a1 a2 b : Ty tv d}
    {e1 e2 : Expr tv d (n + 1)} {m1_out m2_out : Modality}
    (hdis1 : m1_out.discharged = true) (hdis2 : m2_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 v (.sum a1 a2) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1) e1 b (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out))
    (ih3 : ModMorphismGoal Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1) e2 b (Ctx.extend ⟨a2, m2_out, []⟩ Γ_out)) :
    ModMorphismGoal Δ Γ0 (.case v e1 e2) b Γ_out := by
  sorry -- TODO(pi): call `ih1`, `ih2`, `ih3`, join branch tails with `CtxInvAbs.join` + `Typing.tSub`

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
  sorry -- TODO(pi): transport `canBorrow` via `canBorrow_of_modWk`, apply `ih` + `popLocal` + `ctx_addLoan_shiftR_popLocal`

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
  sorry -- TODO(pi): transport `wfAt` & `canBorrow`, apply `ih` with `CtxModPrem.addLoan`, recover `Γ_in`-side `CtxInvAbs` from `addLoan`-invariant `.mod`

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
  sorry -- TODO(pi): mirror `modMorph_tSplit`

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
  sorry -- TODO(pi): mirror `modMorph_tCase`

/-- `tWithAlgPass` case of `typing_modMorphism_gen`. -/
theorem modMorph_tWithAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ0 Γ1 Γ2 : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality} {sig : SigId} {aid : AlgId}
    {vAlg : Val tv d n} {e : Expr tv d (n + 1)} {bRet : Ty tv d} {m0_out : Modality}
    (hle : Reg.le r rAlg = true) (hdis : m0_out.discharged = true)
    (ih1 : ModMorphismGoal Δ Γ0 vAlg (.algPass rAlg m0 sig aid) Γ1)
    (ih2 : ModMorphismGoal Δ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1) e bRet
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ Γ2)) :
    ModMorphismGoal Δ Γ0 (.withAlgPass r vAlg e) bRet Γ2 := by
  sorry -- TODO(pi): call `ih1`, `ih2` with `CtxModPrem.cons`, unwrap head via `inv2.tail`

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
  sorry -- TODO(pi): mirror `modMorph_tLet`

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
  sorry -- TODO(pi): mirror `modMorph_tWithAlgPass`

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


/-! ## Section 2 (Part B) — Context Gap & `SubstInvGen` Transport Lemmas -/

/-- `j`-fold value-variable shift of a value. -/
def shiftVn {tv d n : Nat} : (j : Nat) → Val tv d n → Val tv d (n + j)
  | 0, v => v
  | j + 1, v => shiftVTerm (shiftVn j v)

/-- Gap index `j` inside `Fin (n + 1 + j)`. -/
def gapPos (n j : Nat) : Fin (n + 1 + j) :=
  ⟨j, by omega⟩

theorem gapPos_zero (n : Nat) : gapPos n 0 = (0 : Fin (n + 1)) := rfl

theorem gapPos_succ (n j : Nat) : (gapPos n j).succ = gapPos n (j + 1) := rfl

/-- `SubstInvGen` relaxes `SubstInv.hzero` from `m.upper = .u0` to `m = Modality.zero` so that
    an intermediate `tSub` weakening `⟨.l1, .u1⟩ ↦ ⟨.l1, .u0⟩` stays valid until ruled out by
    `hdis : m_out.discharged = true` at the root. -/
structure SubstInvGen {tv : Nat} (Δ : TyEnv tv) {d n : Nat} (v : Val tv d n) (a : Ty tv d)
    (m : Modality) (Γ_in Γ_mid : Ctx tv d n) : Prop where
  hv : m ≠ Modality.zero → Typing Δ Γ_in v a Γ_mid
  hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower
  hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper
  hzero : m = Modality.zero → Γ_mid = Γ_in

/-- Convert `SubstInv` to `SubstInvGen`. -/
theorem SubstInvGen.ofSubstInv {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInv Δ v a m Γ_in Γ_mid) : SubstInvGen Δ v a m Γ_in Γ_mid where
  hv := fun _ => h.hv
  hlower := h.hlower
  hupper := h.hupper
  hzero := fun hm => h.hzero (by rw [hm]; rfl)

/-- `SubstInvGen` survives consing a loan-free binder entry at the head. -/
theorem SubstInvGen.extend {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (e : CtxEntry tv d) (he : e.loans = []) :
    SubstInvGen Δ (shiftVTerm v) a m (Ctx.extend e Γ_in) (Ctx.extend e Γ_mid) where
  hv := fun hnz => typing_val_cons_weakening (h.hv hnz) e he
  hlower := by
    intro hl z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => exact h.hlower hl j
  hupper := by
    intro hu z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => exact h.hupper hu j
  hzero := fun hm => by rw [h.hzero hm]

/-- `SubstInvGen` survives a lexical region shift. -/
theorem SubstInvGen.shiftR {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) :
    SubstInvGen Δ (shiftRTerm v) a.shiftR m (Ctx.shiftR Γ_in) (Ctx.shiftR Γ_mid) where
  hv := fun hnz => typing_shiftReg (h.hv hnz)
  hlower := by
    intro hl z
    rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR_lower, entryShiftR_lower]
    exact h.hlower hl z
  hupper := by
    intro hu z
    rw [ctx_shiftR_get, ctx_shiftR_get]
    exact h.hupper hu z
  hzero := fun hm => by rw [h.hzero hm]

/-- `Val` typing is preserved when adding a loan to a variable that does not occur free. -/
theorem typing_val_addLoan_unused {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ_in t a Γ_out → ∀ (x : Fin n) (l : Loan d),
      hasFreeVar x t = false →
      Typing Δ (Γ_in.addLoan x l) t a (Γ_out.addLoan x l) := by
  sorry -- TODO(pi): structural induction on `Typing` (`s = .val`); `vVar` uses `hasFreeVar x (.var y) = false → y ≠ x`; `vLam` adds loan on body contexts via `ClosureEntry`

/-- `SubstInvGen` survives recording a loan on an unused variable. -/
theorem SubstInvGen.addLoan_unused {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (x : Fin n) (l : Loan d)
    (hfree : hasFreeVar x v = false) :
    SubstInvGen Δ v a m (Γ_in.addLoan x l) (Γ_mid.addLoan x l) where
  hv := fun hnz => typing_val_addLoan_unused rfl (h.hv hnz) x l hfree
  hlower := by
    intro hl z
    by_cases hxz : x = z
    · subst hxz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.hlower hl x
    · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz]; exact h.hlower hl z
  hupper := by
    intro hu z
    by_cases hxz : x = z
    · subst hxz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.hupper hu x
    · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz]; exact h.hupper hu z
  hzero := fun hm => by rw [h.hzero hm]

/-- Strengthening a shifted value typing by dropping an unused head binder (`0`). -/
theorem typing_val_unextend {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {bIn bMid : CtxEntry tv d} {Γ_in Γ_mid : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ (Ctx.extend bIn Γ_in) (shiftVTerm v) a (Ctx.extend bMid Γ_mid)) :
    Typing Δ Γ_in v a Γ_mid := by
  sorry -- TODO(pi): generalize over `skipVar` renaming `Fin n → Fin (n+1)` on `Term` or `Val` + `vLam` body

/-- Dropping an unused head entry from `SubstInvGen` (`tail`). -/
theorem SubstInvGen.tail {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {bIn bMid : CtxEntry tv d} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ (shiftVTerm v) a m (Ctx.extend bIn Γ_in) (Ctx.extend bMid Γ_mid)) :
    SubstInvGen Δ v a m Γ_in Γ_mid where
  hv := fun hnz => typing_val_unextend (h.hv hnz)
  hlower := fun hl z => h.hlower hl z.succ
  hupper := fun hu z => h.hupper hu z.succ
  hzero := fun hm => by
    have heq := h.hzero hm
    apply Ctx.ext
    intro z
    have hz := congrArg (fun Γ => Γ.get z.succ) heq
    exact hz

/-- Strengthening a region-shifted value typing along `popLocal`. -/
theorem typing_val_popLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_mid : Ctx tv (d + 1) n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ Γ_in (shiftRTerm v) a.shiftR Γ_mid)
    (hty : ∀ z : Fin n, ∃ ty' : Ty tv d, (Γ_in.get z).ty = ty'.shiftR) :
    Typing Δ Γ_in.popLocal v a Γ_mid.popLocal := by
  sorry -- TODO(pi): prove via `typing_strengthenAt` along `skipReg k : Fin (d+k) → Fin (d+1+k)`

/-- `SubstInvGen` survives region-`0` exit (`popLocal`). -/
theorem SubstInvGen.popLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv (d + 1) n}
    (h : SubstInvGen Δ (shiftRTerm v) a.shiftR m Γ_in Γ_mid)
    (hty : ∀ z : Fin n, ∃ ty' : Ty tv d, (Γ_in.get z).ty = ty'.shiftR) :
    SubstInvGen Δ v a m Γ_in.popLocal Γ_mid.popLocal where
  hv := fun hnz => typing_val_popLocal (h.hv hnz) hty
  hlower := fun hl z => by
    rw [ctx_popLocal_get, ctx_popLocal_get]
    exact h.hlower hl z
  hupper := fun hu z => by
    rw [ctx_popLocal_get, ctx_popLocal_get]
    exact h.hupper hu z
  hzero := fun hm => by rw [h.hzero hm]

/-- `SubstInvGen` preserves `loans` and `ty` between `Γ_in` and `Γ_mid`. -/
theorem SubstInvGen.sameShape {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (z : Fin n) :
    (Γ_mid.get z).ty = (Γ_in.get z).ty ∧ (Γ_mid.get z).loans = (Γ_in.get z).loans := by
  by_cases hm : m = Modality.zero
  · have heq := h.hzero hm
    rw [heq]
    exact ⟨rfl, rfl⟩
  · exact ⟨typing_out_ty (h.hv hm) z, typing_val_loans rfl (h.hv hm) z⟩

/-- Transporting `SubstInvGen`'s `Γ_in` along `typing_modMorphism` when `m.upper = .uomega`. -/
theorem SubstInvGen.modMorphism_uomega {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {v : Val tv d n} {a : Ty tv d} {m : Modality} {Γ_in Γ_mid Γ₁ : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (hu : m.upper = .uomega)
    (hwk : CtxWkMod Γ₁ Γ_in)
    (hup : ∀ z : Fin n, (Γ₁.get z).mod.upper = (Γ_in.get z).mod.upper) :
    ∃ Γ₂, SubstInvGen Δ v a m Γ₁ Γ₂ ∧ CtxWkMod Γ₂ Γ_mid := by
  sorry -- TODO(pi): apply `typing_modMorphism h.hv Γ₁ hwk`; note `m.lower = .l0 → Γ₁ = Γ₂` or `modWk`


/-! ## Section 3 (Part C) — Generalized Substitution (`typing_subst_gen`) & Wrapper -/

/-- Decidable check: `t` contains no `Term.absurd` subterms. -/
def noAbsurdTerm {s : TermSort} {tv d n : Nat} : Term s tv d n → Bool
  | .var _                  => true
  | .unit                   => true
  | .loc _ _                => true
  | .lam _ _ _ e            => noAbsurdTerm e
  | .pair v1 v2             => noAbsurdTerm v1 && noAbsurdTerm v2
  | .inl v _                => noAbsurdTerm v
  | .inr _ v                => noAbsurdTerm v
  | .roll _ v               => noAbsurdTerm v
  | .algPass _ _ _ _        => true
  | .algAct _ _ _ _ _       => true
  | .val v                  => noAbsurdTerm v
  | .app v1 v2              => noAbsurdTerm v1 && noAbsurdTerm v2
  | .letIn e1 e2            => noAbsurdTerm e1 && noAbsurdTerm e2
  | .split v e              => noAbsurdTerm v && noAbsurdTerm e
  | .case v e1 e2           => noAbsurdTerm v && noAbsurdTerm e1 && noAbsurdTerm e2
  | .unroll v e             => noAbsurdTerm v && noAbsurdTerm e
  | .fix v                  => noAbsurdTerm v
  | .absurd _ _             => false
  | .borrowLocal _ _ e      => noAbsurdTerm e
  | .borrowOuter _ _ _ e    => noAbsurdTerm e
  | .refNew _ v             => noAbsurdTerm v
  | .get v                  => noAbsurdTerm v
  | .replace v1 v2          => noAbsurdTerm v1 && noAbsurdTerm v2
  | .reborrow _ _ v         => noAbsurdTerm v
  | .reborrowNested _ _ v   => noAbsurdTerm v
  | .toDyn _ v              => noAbsurdTerm v
  | .projRef _ v            => noAbsurdTerm v
  | .splitRef v e           => noAbsurdTerm v && noAbsurdTerm e
  | .caseRef v e1 e2        => noAbsurdTerm v && noAbsurdTerm e1 && noAbsurdTerm e2
  | .withAlgPass _ vAlg e   => noAbsurdTerm vAlg && noAbsurdTerm e
  | .withAlgAct _ vAlg e    => noAbsurdTerm vAlg && noAbsurdTerm e
  | .resume vK _ v          => noAbsurdTerm vK && noAbsurdTerm v

/-- `noAbsurdTerm` is invariant under value-variable renaming. -/
theorem noAbsurdTerm_renTerm : ∀ {s : TermSort} {tv d n m : Nat}
    (ρ : Fin n → Fin m) (t : Term s tv d n),
    noAbsurdTerm (renTerm ρ t) = noAbsurdTerm t
  | _, _, _, _, _, _, .var _ | _, _, _, _, _, _, .unit | _, _, _, _, _, _, .loc _ _
  | _, _, _, _, _, _, .algPass _ _ _ _ | _, _, _, _, _, _, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, ρ, .lam _ _ _ e => noAbsurdTerm_renTerm (liftRen ρ) e
  | _, _, _, _, _, ρ, .pair v1 v2 => by
      simp only [renTerm, noAbsurdTerm]; rw [noAbsurdTerm_renTerm ρ v1, noAbsurdTerm_renTerm ρ v2]
  | _, _, _, _, _, ρ, .inl v _ | _, _, _, _, _, ρ, .inr _ v | _, _, _, _, _, ρ, .roll _ v
  | _, _, _, _, _, ρ, .val v | _, _, _, _, _, ρ, .fix v | _, _, _, _, _, ρ, .refNew _ v
  | _, _, _, _, _, ρ, .get v | _, _, _, _, _, ρ, .reborrow _ _ v
  | _, _, _, _, _, ρ, .reborrowNested _ _ v | _, _, _, _, _, ρ, .toDyn _ v
  | _, _, _, _, _, ρ, .projRef _ v => noAbsurdTerm_renTerm ρ v
  | _, _, _, _, _, _, .absurd _ _ => rfl
  | _, _, _, _, _, ρ, .app v1 v2 | _, _, _, _, _, ρ, .replace v1 v2
  | _, _, _, _, _, ρ, .resume v1 _ v2 => by
      simp only [renTerm, noAbsurdTerm]; rw [noAbsurdTerm_renTerm ρ v1, noAbsurdTerm_renTerm ρ v2]
  | _, _, _, _, _, ρ, .letIn e1 e2 | _, _, _, _, _, ρ, .unroll e1 e2
  | _, _, _, _, _, ρ, .withAlgPass _ e1 e2 | _, _, _, _, _, ρ, .withAlgAct _ e1 e2 => by
      simp only [renTerm, noAbsurdTerm]
      rw [noAbsurdTerm_renTerm ρ e1, noAbsurdTerm_renTerm (liftRen ρ) e2]
  | _, _, _, _, _, ρ, .split v e | _, _, _, _, _, ρ, .splitRef v e => by
      simp only [renTerm, noAbsurdTerm]
      rw [noAbsurdTerm_renTerm ρ v, noAbsurdTerm_renTerm (liftRen (liftRen ρ)) e]
  | _, _, _, _, _, ρ, .case v e1 e2 | _, _, _, _, _, ρ, .caseRef v e1 e2 => by
      simp only [renTerm, noAbsurdTerm]
      rw [noAbsurdTerm_renTerm ρ v, noAbsurdTerm_renTerm (liftRen ρ) e1,
        noAbsurdTerm_renTerm (liftRen ρ) e2]
  | _, _, _, _, _, ρ, .borrowLocal _ _ e | _, _, _, _, _, ρ, .borrowOuter _ _ _ e =>
      noAbsurdTerm_renTerm (liftRen ρ) e

/-- `tAbsurd`-free typings never raise an entry's permission upper bound. -/
theorem typing_noAbsurd_upper_mono {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hna : noAbsurdTerm t = true) (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_in.get z).mod.upper = true := by
  sorry -- TODO(pi): structural induction on `ht` (`tAbsurd` excluded by `hna`)

/-- In a `tAbsurd`-free typing, an erased (`u0`) input variable cannot occur free in `t`. -/
theorem typing_noAbsurd_u0_not_free {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hna : noAbsurdTerm t = true) (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ z : Fin n, (Γ_in.get z).mod.upper = .u0 → hasFreeVar z t = false := by
  sorry -- TODO(pi): structural induction on `ht` using `typing_noAbsurd_upper_mono` at sequential boundaries

/-- Side conditions on the free variables of `v` lifted to `(i, j)`. -/
def SubstSafe {tv : Nat} {d n : Nat} (i j : Nat) (v : Val tv d n)
    (Γ_in : Ctx tv (d + i) (n + j)) {s : TermSort} (t : Term s tv (d + i) (n + 1 + j)) : Prop :=
  ∀ z : Fin n, hasFreeVar z v = true →
    (Γ_in.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
    (Γ_in.get ⟨j + z.val, by omega⟩).loans = [] ∧
    notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ t = true

/-- Insert `b` at position `j` (`n` outer entries above, `j` inner entries below). -/
def ctxInsGap {tv d : Nat} (n : Nat) : (j : Nat) → Ctx tv d (n + j) → CtxEntry tv d →
    Ctx tv d (n + 1 + j)
  | 0, Γ, b => Ctx.extend b Γ
  | j + 1, .extend e Γ, b => Ctx.extend e (ctxInsGap n j Γ b)

/-- Delete the gap entry at position `j`. -/
def ctxDelGap {tv d : Nat} (n : Nat) : (j : Nat) → Ctx tv d (n + 1 + j) → Ctx tv d (n + j)
  | 0, .extend _ Γ => Γ
  | j + 1, .extend e Γ => Ctx.extend e (ctxDelGap n j Γ)

theorem ctxDelGap_insGap {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d),
      ctxDelGap n j (ctxInsGap n j Γ b) = Γ
  | 0, _, _ => rfl
  | j + 1, .extend e Γ, b => congrArg (Ctx.extend e) (ctxDelGap_insGap n j Γ b)

theorem ctxInsGap_delGap {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)),
      ctxInsGap n j (ctxDelGap n j Γ) (Γ.get (gapPos n j)) = Γ
  | 0, .extend _ _ => rfl
  | j + 1, .extend e Γ => congrArg (Ctx.extend e) (ctxInsGap_delGap n j Γ)

theorem ctxInsGap_get_self {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d),
      (ctxInsGap n j Γ b).get (gapPos n j) = b
  | 0, _, _ => rfl
  | j + 1, .extend _ Γ, b => ctxInsGap_get_self n j Γ b

/-- Inductive conclusion for generalized substitution over `gapσ n i j v` and `ctxInsGap`. -/
def SubstGenGoal {tv : Nat} (Δ : TyEnv tv) {s : TermSort} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    (Γ_in_full Γ_out_full : Ctx tv (d + i) (n + 1 + j))
    (t : Term s tv (d + i) (n + 1 + j)) (b : Ty tv (d + i)) : Prop :=
  ∀ (Γ_in_base Γ_mid_base : Ctx tv (d + i) (n + j))
    (m_gap : Modality) (ls_gap : List (Loan (d + i))),
    noAbsurdTerm t = true →
    notBorrowedTerm (gapPos n j) t = true →
    Γ_in_full = ctxInsGap n j Γ_mid_base ⟨a_gap, m_gap, ls_gap⟩ →
    SubstInvGen Δ (shiftVn j (shiftRn i v)) a_gap m_gap Γ_in_base Γ_mid_base →
    SubstSafe i j v Γ_in_base t →
    ∃ Γ_in_out : Ctx tv (d + i) (n + j),
      Typing Δ Γ_in_base (subTerm (gapσ n i j v) t) b Γ_in_out ∧
      SubstInvGen Δ (shiftVn j (shiftRn i v)) a_gap
        (Γ_out_full.get (gapPos n j)).mod Γ_in_out (ctxDelGap n j Γ_out_full) ∧
      (Γ_out_full.get (gapPos n j)).ty = a_gap

/-! ### Per-family helpers for `typing_subst_gen` -/

theorem substGen_vVar {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ : Ctx tv (d + i) (n + 1 + j)} {x : Fin (n + 1 + j)} {m' : Modality}
    (hl : (Γ.get x).loans = []) (hu : Modality.use (Γ.get x).mod = some m') :
    SubstGenGoal Δ i j v a_gap Γ (Γ.setMod x m') (.var x) (Γ.get x).ty := by
  sorry -- BLOCKED (unprovable as stated): at `x = gapPos n j` the goal's `SubstInvGen` is at
    -- mod `m' = Modality.use m_gap` (`ctx_setMod_get_self`), not `m_gap` as `hinv` has it.
    -- Counterexample: `m_gap = ⟨l1, u1⟩` ⇒ `m' = ⟨l0, u0⟩ = Modality.zero`, so `hzero`
    -- forces `Γ_in_out = ctxDelGap n j (Γ.setMod x m') = Γ_mid_base`, but `hv` then demands
    -- the identity typing `Typing Δ Γ_mid_base v' a_gap Γ_mid_base`, impossible for rigid
    -- `v` (e.g. `v = var y`: `hinv.hv` via `vVar`+`tSub` pins `(Γ_mid_base y).mod = ⟨l0,u0⟩`,
    -- so `Modality.use` is `none` and no `var` rule applies). `x ≠ gapPos` additionally
    -- needs the `m_gap`-indexed invariant re-established at the `setMod`-ed output.

theorem substGen_values_simple {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ Γ : Ctx tv (d + i) (n + 1 + j), SubstGenGoal Δ i j v a_gap Γ Γ .unit .unit) ∧
    (∀ (Γ : Ctx tv (d + i) (n + 1 + j)) r m g ret aid,
      Kinding Δ ret .type → SubstGenGoal Δ i j v a_gap Γ Γ (.algAct r m g ret aid) (.algAct r m g ret aid)) ∧
    (∀ (Γ : Ctx tv (d + i) (n + 1 + j)) r m sig aid,
      SubstGenGoal Δ i j v a_gap Γ Γ (.algPass r m sig aid) (.algPass r m sig aid)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ Γ_in Γ_mid m_gap ls_gap _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in, Typing.vUnit, hinv, rfl⟩
  · intro Γ r m g ret aid hk Γ_in Γ_mid m_gap ls_gap _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in, Typing.vAlgAct hk, hinv, rfl⟩
  · intro Γ r m sig aid Γ_in Γ_mid m_gap ls_gap _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in, Typing.vAlgPass, hinv, rfl⟩

theorem substGen_vPair {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v1 v2 : Val tv (d + i) (n + 1 + j)} {a b : Ty tv (d + i)}
    (ih1 : SubstGenGoal Δ i j v a_gap Γ0 Γ1 v1 a)
    (ih2 : SubstGenGoal Δ i j v a_gap Γ1 Γ2 v2 b) :
    SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.pair v1 v2) (.prod a b) := by
  intro Γ_in_base Γ_mid_base m_gap ls_gap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hna1 : noAbsurdTerm v1 = true := hna'.1
  have hna2 : noAbsurdTerm v2 = true := hna'.2
  have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hnb1 : notBorrowedTerm (gapPos n j) v1 = true := hnb'.1
  have hnb2 : notBorrowedTerm (gapPos n j) v2 = true := hnb'.2
  have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
        notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
    simp only [Bool.and_eq_true] at hn'
    exact ⟨hwf, hlo, hn'.1⟩
  obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ_in_base Γ_mid_base m_gap ls_gap hna1 hnb1 hΓ hinv hsafe1
  have hsafe2 : SubstSafe i j v Γ_mid' v2 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
        notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
    simp only [Bool.and_eq_true] at hn'
    refine ⟨?_, ?_, hn'.2⟩
    · rw [typing_out_ty h1]; exact hwf
    · rw [typing_val_loans rfl h1]; exact hlo
  have hgap : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]
    exact (ctxInsGap_delGap n j Γ1).symm
  obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ_mid' (ctxDelGap n j Γ1)
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hna2 hnb2 hgap hinv1 hsafe2
  exact ⟨Γ_out', Typing.vPair h1 h2, hinv2, hty2⟩

theorem substGen_vInl_vInr_vRoll {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)} {a b : Ty tv (d + i)},
      Kinding Δ b .type → SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 a →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.inl v0 b) (.sum a b)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)} {a b : Ty tv (d + i)},
      Kinding Δ a .type → SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 b →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.inr a v0) (.sum a b)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)} {body : Ty (tv + 1) (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (body.instTV (.mu body)) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.roll body v0) (.mu body)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ hk ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vInl h1 hk, hinv', hty'⟩
  · intro _ _ _ _ _ hk ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vInr h1 hk, hinv', hty'⟩
  · intro _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vRoll h1, hinv', hty'⟩

theorem substGen_vLam {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv (d + i) (n + 1 + j)}
    {r : Reg (d + i)} {m : Modality} {a b : Ty tv (d + i)}
    {e : Expr tv (d + i) (n + 1 + (j + 1))} {m_arg_out : Modality}
    (hk : Kinding Δ a .type) (hcl : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out)
    (hdis : m_arg_out.discharged = true) (hwa : a.wfAt r = true) (hwb : b.wfAt r = true)
    (ih : SubstGenGoal Δ i (j + 1) v a_gap
      (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_bodyIn)
      (Ctx.extend ⟨a, m_arg_out, []⟩ Γ_bodyOut) e b) :
    SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.lam r m a e) (.arrow r m a b) := by
  sorry -- TODO(pi): split uncaptured (`typing_noAbsurd_u0_not_free` + `subTerm_congr` + `typing_modMorphism`) vs captured (`hsafe` + `ty_wfAt_topReg_any` + `ih` + `tSub`)

theorem substGen_tVal_tApp_tFix {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 a →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.val v0) a) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v1 v2 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {m : Modality} {a b : Ty tv (d + i)},
      Upper.le .u1 m.upper = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v1 (.arrow r m a b) →
      SubstGenGoal Δ i j v a_gap Γ1 Γ2 v2 a →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.app v1 v2) b) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {a : Ty tv (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.arrow r Modality.any a a) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.fix v0) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tVal h1, hinv', hty'⟩
  · intro Γ0 Γ1 Γ2 v1 v2 r m a b hle ih1 ih2 Γ_in_base Γ_mid_base m_gap ls_gap
      hna hnb hΓ hinv hsafe
    have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
    simp only [Bool.and_eq_true] at hna'
    have hna1 : noAbsurdTerm v1 = true := hna'.1
    have hna2 : noAbsurdTerm v2 = true := hna'.2
    have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
    simp only [Bool.and_eq_true] at hnb'
    have hnb1 : notBorrowedTerm (gapPos n j) v1 = true := hnb'.1
    have hnb2 : notBorrowedTerm (gapPos n j) v2 = true := hnb'.2
    have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      exact ⟨hwf, hlo, hn'.1⟩
    obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ_in_base Γ_mid_base m_gap ls_gap hna1 hnb1 hΓ hinv hsafe1
    have hsafe2 : SubstSafe i j v Γ_mid' v2 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      refine ⟨?_, ?_, hn'.2⟩
      · rw [typing_out_ty h1]; exact hwf
      · rw [typing_val_loans rfl h1]; exact hlo
    have hgap : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
      rw [← hty1]
      exact (ctxInsGap_delGap n j Γ1).symm
    obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ_mid' (ctxDelGap n j Γ1)
      (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hna2 hnb2 hgap hinv1 hsafe2
    exact ⟨Γ_out', Typing.tApp h1 h2 hle, hinv2, hty2⟩
  · intro _ _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tFix h1, hinv', hty'⟩

theorem substGen_tLet {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 : Ctx tv (d + i) (n + 1 + j)} {Γ2 : Ctx tv (d + i + 1) (n + 1 + j)}
    {e1 : Expr tv (d + i) (n + 1 + j)} {e2 : Expr tv (d + i + 1) (n + 1 + (j + 1))}
    {a : Ty tv (d + i)} {bBody : Ty tv (d + i + 1)} {b : Ty tv (d + i)}
    {m_x_out : Modality} {ls_x_out : List (Loan (d + i + 1))}
    (hk : Kinding Δ a .type) (hdis : m_x_out.discharged = true)
    (hls : ls_x_out.filterMap Loan.strengthen = []) (hstr : bBody.strengthen = some b)
    (ih1 : SubstGenGoal Δ i j v a_gap Γ0 Γ1 e1 a)
    (ih2 : SubstGenGoal Δ (i + 1) (j + 1) v a_gap.shiftR
      (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ1.shiftR)
      (Ctx.extend ⟨a.shiftR, m_x_out, ls_x_out⟩ Γ2) e2 bBody) :
    SubstGenGoal Δ i j v a_gap Γ0 Γ2.popLocal (.letIn e1 e2) b := by
  sorry -- TODO(pi): `ih1` → `SubstInvGen.shiftR` + `SubstInvGen.extend` → `ih2` → `SubstInvGen.tail` → `SubstInvGen.popLocal`

theorem substGen_tSplit_tCase {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {a1 a2 b : Ty tv (d + i)} {e : Expr tv (d + i) (n + 1 + (j + 2))} {m1_out m2_out : Modality},
      m2_out.discharged = true → m1_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v0 (.prod a1 a2) →
      SubstGenGoal Δ i (j + 2) v a_gap
        (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1))
        (Ctx.extend ⟨a2, m2_out, []⟩ (Ctx.extend ⟨a1, m1_out, []⟩ Γ2)) e b →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.split v0 e) b) ∧
    (∀ {Γ0 Γ1 Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {a1 a2 b : Ty tv (d + i)} {e1 e2 : Expr tv (d + i) (n + 1 + (j + 1))} {m1_out m2_out : Modality},
      m1_out.discharged = true → m2_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v0 (.sum a1 a2) →
      SubstGenGoal Δ i (j + 1) v a_gap (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)
        (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out) e1 b →
      SubstGenGoal Δ i (j + 1) v a_gap (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1)
        (Ctx.extend ⟨a2, m2_out, []⟩ Γ_out) e2 b →
      SubstGenGoal Δ i j v a_gap Γ0 Γ_out (.case v0 e1 e2) b) := by
  sorry -- TODO(pi): `tSplit` via two `SubstInvGen.extend` + `tail`; `tCase` via branch join + `Typing.tSub`

theorem substGen_borrowLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ_in : Ctx tv (d + i) (n + 1 + j)} {Γ_mid : Ctx tv (d + i + 1) (n + 1 + j)}
    {x : Fin (n + 1 + j)} {bk : BorrowKind} {e : Expr tv (d + i + 1) (n + 1 + (j + 1))}
    {bBody : Ty tv (d + i + 1)} {b : Ty tv (d + i)}
    {m_ref_out : Modality} {ls_ref_out : List (Loan (d + i + 1))}
    (hcan : canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true)
    (hdis : m_ref_out.discharged = true)
    (hls : ls_ref_out.filterMap Loan.strengthen = []) (hstr : bBody.strengthen = some b)
    (ih : SubstGenGoal Δ (i + 1) (j + 1) v a_gap.shiftR
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in.shiftR x ⟨.local 0, bk⟩))
      (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, m_ref_out, ls_ref_out⟩ Γ_mid)
      e bBody) :
    SubstGenGoal Δ i j v a_gap Γ_in Γ_mid.popLocal (.borrowLocal bk x e) b := by
  sorry -- TODO(pi): `hnb` excludes `x = gapPos n j`; `hsafe` + `canBorrow_of_val` + `SubstInvGen.addLoan_unused` + `SubstInvGen.popLocal`

theorem substGen_borrowOuter {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)}
    {r : Fin (d + i)} {x : Fin (n + 1 + j)} {bk : BorrowKind}
    {e : Expr tv (d + i) (n + 1 + (j + 1))} {b : Ty tv (d + i)} {m_ref_out : Modality}
    (hwf : (Γ_in.get x).ty.wfAt (.local r) = true)
    (hcan : canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true)
    (hdis : m_ref_out.discharged = true)
    (ih : SubstGenGoal Δ i (j + 1) v a_gap
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
        (Ctx.addLoan Γ_in x ⟨.local r, bk⟩))
      (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, m_ref_out, []⟩ Γ_out)
      e b) :
    SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.borrowOuter r bk x e) b := by
  sorry -- TODO(pi): `hnb` forces `gapσ ... x = .var y'`; `hsafe` + `canBorrow_of_val` + `SubstInvGen.addLoan_unused` + `ih`

theorem substGen_refs {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      (tyMod Δ a).lower = .l0 → Kinding Δ a .type → a.wfAt r = true →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 a →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.refNew r v0) (.ref r Modality.aff a)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {mRef : Modality} {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Upper.le .u1 mRef.upper = true → Upper.le .uomega (tyMod Δ a).upper = true → Kinding Δ a .type →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r mRef a) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.get v0) a) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {v1 v2 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Kinding Δ a .type →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v1 (.ref r Modality.aff a) →
      SubstGenGoal Δ i j v a_gap Γ1 Γ2 v2 a →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.replace v1 v2) a) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r r' : Reg (d + i)} {m m' : Modality} {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Reg.le r' r = true → Modality.sat m m' = true → Upper.le .u1 m.upper = true → Kinding Δ a .unsized →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r m a) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.reborrow r' m' v0) (.ref r' m' a)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r1 r2 r' : Reg (d + i)} {m1 m2 m' : Modality} {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Reg.le r' r1 = true → Reg.le r' r2 = true → Upper.le .u1 m1.upper = true → Upper.le .u1 m2.upper = true →
      Modality.sat ⟨.l0, Upper.join m1.upper m2.upper⟩ m' = true → Kinding Δ a .unsized →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r1 m1 (.ref r2 m2 a)) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.reborrowNested r' m' v0) (.ref r' m' a)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality} {sig : SigId} {aid : AlgId} {v0 : Val tv (d + i) (n + 1 + j)} {bRet : Ty tv (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r m (.algPass r m sig aid)) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.toDyn sig v0) (.ref r m (.dyn sig bRet))) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality} {v0 : Val tv (d + i) (n + 1 + j)} {a1 a2 : Ty tv (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r m (.prod a1 a2)) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.projRef true v0) (.ref r m a1)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality} {v0 : Val tv (d + i) (n + 1 + j)} {a1 a2 : Ty tv (d + i)},
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out v0 (.ref r m (.prod a1 a2)) →
      SubstGenGoal Δ i j v a_gap Γ_in Γ_out (.projRef false v0) (.ref r m a2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ hlow hk hwa ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tNew hlow hk hwa h1, hinv', hty'⟩
  · intro _ _ _ _ _ _ h1 h2 hk ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tGet h1 h2 hk hv, hinv', hty'⟩
  · intro Γ0 Γ1 Γ2 r v1 v2 a hk ih1 ih2 Γ_in_base Γ_mid_base m_gap ls_gap
      hna hnb hΓ hinv hsafe
    have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
    simp only [Bool.and_eq_true] at hna'
    have hna1 : noAbsurdTerm v1 = true := hna'.1
    have hna2 : noAbsurdTerm v2 = true := hna'.2
    have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
    simp only [Bool.and_eq_true] at hnb'
    have hnb1 : notBorrowedTerm (gapPos n j) v1 = true := hnb'.1
    have hnb2 : notBorrowedTerm (gapPos n j) v2 = true := hnb'.2
    have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      exact ⟨hwf, hlo, hn'.1⟩
    obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ_in_base Γ_mid_base m_gap ls_gap hna1 hnb1 hΓ hinv hsafe1
    have hsafe2 : SubstSafe i j v Γ_mid' v2 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      refine ⟨?_, ?_, hn'.2⟩
      · rw [typing_out_ty h1]; exact hwf
      · rw [typing_val_loans rfl h1]; exact hlo
    have hgap : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
      rw [← hty1]
      exact (ctxInsGap_delGap n j Γ1).symm
    obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ_mid' (ctxDelGap n j Γ1)
      (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hna2 hnb2 hgap hinv1 hsafe2
    exact ⟨Γ_out', Typing.tReplace hk h1 h2, hinv2, hty2⟩
  · intro _ _ _ _ _ _ _ _ h1 h2 h3 hk ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tReborrow h1 h2 h3 hk hv, hinv', hty'⟩
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 hsat hk ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tReborrowNested h1 h2 h3 h4 hsat hk hv, hinv', hty'⟩
  · intro _ _ _ _ _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tToDyn hv, hinv', hty'⟩
  · intro _ _ _ _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tProjRefFst hv, hinv', hty'⟩
  · intro _ _ _ _ _ _ _ ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ_in Γ_mid m_gap ls_gap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tProjRefSnd hv, hinv', hty'⟩

theorem substGen_refBinders {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality}
      {v0 : Val tv (d + i) (n + 1 + j)} {a1 a2 b : Ty tv (d + i)}
      {e : Expr tv (d + i) (n + 1 + (j + 2))} {m1_out m2_out : Modality},
      m2_out.discharged = true → m1_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v0 (.ref r m (.prod a1 a2)) →
      SubstGenGoal Δ i (j + 2) v a_gap
        (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1))
        (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ2)) e b →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.splitRef v0 e) b) ∧
    (∀ {Γ0 Γ1 Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality}
      {v0 : Val tv (d + i) (n + 1 + j)} {a1 a2 b : Ty tv (d + i)}
      {e1 e2 : Expr tv (d + i) (n + 1 + (j + 1))} {m1_out m2_out : Modality},
      m1_out.discharged = true → m2_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v0 (.ref r m (.sum a1 a2)) →
      SubstGenGoal Δ i (j + 1) v a_gap (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)
        (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ_out) e1 b →
      SubstGenGoal Δ i (j + 1) v a_gap (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ1)
        (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ Γ_out) e2 b →
      SubstGenGoal Δ i j v a_gap Γ0 Γ_out (.caseRef v0 e1 e2) b) := by
  sorry -- TODO(pi): mirror `substGen_tSplit_tCase`

theorem substGen_algProto {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i)) :
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r rAlg : Reg (d + i)} {m0 : Modality}
      {sig : SigId} {aid : AlgId} {vAlg : Val tv (d + i) (n + 1 + j)}
      {e : Expr tv (d + i) (n + 1 + (j + 1))} {bRet : Ty tv (d + i)} {m0_out : Modality},
      Reg.le r rAlg = true → m0_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 vAlg (.algPass rAlg m0 sig aid) →
      SubstGenGoal Δ i (j + 1) v a_gap (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1)
        (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ Γ2) e bRet →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.withAlgPass r vAlg e) bRet) ∧
    (∀ {Γ0 Γ1 : Ctx tv (d + i) (n + 1 + j)} {Γ2 : Ctx tv (d + i + 1) (n + 1 + j)}
      {r rAlg : Reg (d + i)} {m0 : Modality} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)} {aid : AlgId}
      {vAlg : Val tv (d + i) (n + 1 + j)} {e : Expr tv (d + i + 1) (n + 1 + (j + 1))}
      {bBody : Ty tv (d + i + 1)} {bRet : Ty tv (d + i)} {m0_out : Modality} {ls0_out : List (Loan (d + i + 1))},
      Δ.protos g = some proto → Reg.le r rAlg = true → Upper.le .u1 m0.upper = true →
      m0_out.discharged = true → ls0_out.filterMap Loan.strengthen = [] → bBody.strengthen = some bRet →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 vAlg (.algAct rAlg m0 g bRet aid) →
      SubstGenGoal Δ (i + 1) (j + 1) v a_gap.shiftR
        (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ1.shiftR)
        (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩ Γ2) e bBody →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2.popLocal (.withAlgAct r vAlg e) bRet) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {body : Ty (tv + 1) (d + i)} {e : Expr tv (d + i) (n + 1 + (j + 1))}
      {b : Ty tv (d + i)} {m_out : Modality},
      m_out.discharged = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 v0 (.mu body) →
      SubstGenGoal Δ i (j + 1) v a_gap
        (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1)
        (Ctx.extend ⟨body.instTV (.mu body), m_out, []⟩ Γ2) e b →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.unroll v0 e) b) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {g : ProtoId}
      {proto : ProtoSchema (Ty 0 0)} {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)}
      {qP : Fin proto.nP} {mK : Modality} {vK v0 : Val tv (d + i) (n + 1 + j)} {bRet : Ty tv (d + i)},
      Δ.protos g = some proto → proto.isResuming qD = true → proto.deltaD qD beta = .inl qP →
      (proto.obligD qD = .mustCleanup → mK.lower = .l1) → Upper.le .u1 mK.upper = true →
      SubstGenGoal Δ i j v a_gap Γ0 Γ1 vK (.contD r mK g qD.val bRet) →
      SubstGenGoal Δ i j v a_gap Γ1 Γ2 v0 (Ty.liftClosed tv (d + i) (proto.payloadD qD beta)) →
      SubstGenGoal Δ i j v a_gap Γ0 Γ2 (.resume vK beta.val v0) bRet) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- tWithAlgPass: BLOCKED — `Typing.tWithAlgPass` requires the body typing's output
    -- head to be exactly `⟨algPass, m0_out, []⟩`, but `SubstGenGoal`'s existential output
    -- head is only pinned in its *type* (`typing_out_ty`); `mod`/`loans` are free.
    -- Counterexample shape: `m0 = ⟨l1, uω⟩`, `m0_out = ⟨l0, uω⟩` (discharged), unit body —
    -- `ih2` holds (its `SubstInvGen.hv` is a `vVar` at the head, `use ⟨l1,uω⟩ = ⟨l0,uω⟩`),
    -- but no `CtxLe` reshape `⟨l1,uω⟩ ⊑ ⟨l0,uω⟩` exists (`Lower.le l1 l0 = false`).
    sorry
  · -- tWithAlgAct: deferred to next turn.
    sorry
  · -- tUnroll: BLOCKED — same head-shape gap as `tWithAlgPass`
    -- (`tyMod Δ (body.instTV (.mu body))` vs `m_out` are independent in `SubstGenGoal`).
    sorry
  · intro Γ0 Γ1 Γ2 r g proto qD beta qP mK vK v0 bRet hproto hisum hdelta hoblig hle ih1 ih2
      Γ_in_base Γ_mid_base m_gap ls_gap hna hnb hΓ hinv hsafe
    have hna' : noAbsurdTerm vK && noAbsurdTerm v0 = true := hna
    simp only [Bool.and_eq_true] at hna'
    have hnb' : notBorrowedTerm (gapPos n j) vK && notBorrowedTerm (gapPos n j) v0 = true := hnb
    simp only [Bool.and_eq_true] at hnb'
    have hsafe1 : SubstSafe i j v Γ_in_base vK := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ vK &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v0 = true := hn
      simp only [Bool.and_eq_true] at hn'
      exact ⟨hwf, hlo, hn'.1⟩
    obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ_in_base Γ_mid_base m_gap ls_gap hna'.1 hnb'.1 hΓ hinv hsafe1
    have hsafe2 : SubstSafe i j v Γ_mid' v0 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ vK &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v0 = true := hn
      simp only [Bool.and_eq_true] at hn'
      refine ⟨?_, ?_, hn'.2⟩
      · rw [typing_out_ty h1]; exact hwf
      · rw [typing_val_loans rfl h1]; exact hlo
    have hgap : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
      rw [← hty1]
      exact (ctxInsGap_delGap n j Γ1).symm
    obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ_mid' (ctxDelGap n j Γ1)
      (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hna'.2 hnb'.2 hgap hinv1 hsafe2
    exact ⟨Γ_out', Typing.tResume hproto hisum hdelta hoblig hle h1 h2, hinv2, hty2⟩

theorem substGen_tSub {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
    {Γ_in Γ_mid Γ_out : Ctx tv (d + i) (n + 1 + j)} {t : Term s tv (d + i) (n + 1 + j)} {b : Ty tv (d + i)}
    (hle : CtxLe Γ_mid Γ_out)
    (ih : SubstGenGoal Δ i j v a_gap Γ_in Γ_mid t b) :
    SubstGenGoal Δ i j v a_gap Γ_in Γ_out t b := by
  sorry -- TODO(pi): apply `ih`, then `Typing.tSub` when `(Γ_out.get (gapPos n j)).mod = Modality.zero` or `Modality.le` holds on outer entries

/-- **Generalized substitution (`typing_subst_gen`)** for `noAbsurdTerm` source terms over
    `gapσ` / `ctxInsGap`. -/
theorem typing_subst_gen {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat} :
    ∀ {d' m' : Nat} {Γ_in Γ_out : Ctx tv d' m'} {t : Term s tv d' m'} {b : Ty tv d'},
      Typing Δ Γ_in t b Γ_out →
      ∀ (i j : Nat) (v : Val tv d n) (a_gap : Ty tv (d + i))
        (hd : d' = d + i) (hm : m' = n + 1 + j),
        SubstGenGoal Δ i j v a_gap
          (hd ▸ hm ▸ Γ_in) (hd ▸ hm ▸ Γ_out) (hd ▸ hm ▸ t) (hd ▸ b) := by
  sorry -- TODO(pi): dispatch all 32 non-`tAbsurd` cases (`noAbsurdTerm t = true` excludes `tAbsurd`) to the `substGen_*` helpers above

/-- **Single-variable substitution for `tAbsurd`-free terms (`typing_subst_noAbsurd`).** -/
theorem typing_subst_noAbsurd {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {v : Val tv d n} {t : Term s tv d (n + 1)}
    {a b : Ty tv d} {m m_out : Modality}
    (hv : Typing Δ Γ_in v a Γ_mid)
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_mid) t b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hna : noAbsurdTerm t = true)
    (hdis : m_out.discharged = true)
    (hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower)
    (hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper)
    (hzero : m.upper = .u0 → Γ_mid = Γ_in)
    (hnb0 : notBorrowedTerm 0 t = true)
    (hsafe : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ_in.get z).ty.wfAt .topReg = true ∧ (Γ_in.get z).loans = [] ∧
      notBorrowedTerm z.succ t = true) :
    Typing Δ Γ_in (subTerm0 v t) b Γ_out := by
  have hgen := typing_subst_gen (d := d) (n := n) ht 0 0 v a rfl rfl
  have hinv0 : SubstInvGen Δ (shiftVn 0 (shiftRn 0 v)) a m Γ_in Γ_mid :=
    SubstInvGen.ofSubstInv ⟨hv, hlower, hupper, hzero⟩
  have hsafe0 : SubstSafe 0 0 v Γ_in t := by
    intro z hz
    obtain ⟨hwf, hlo, hnbz⟩ := hsafe z hz
    have hz0 : (⟨0 + z.val, by omega⟩ : Fin n) = z := Fin.ext (Nat.zero_add z.val)
    have hz1 : (⟨0 + 1 + z.val, by omega⟩ : Fin (n + 1)) = z.succ :=
      Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hz0, hz1]
    exact ⟨hwf, hlo, hnbz⟩
  obtain ⟨Γ_in_out, hsub, hinv_out, _⟩ :=
    hgen Γ_in Γ_mid m [] hna hnb0 rfl hinv0 hsafe0
  rw [subTerm_gapσ_zero] at hsub
  change SubstInvGen Δ v a m_out Γ_in_out Γ_out at hinv_out
  have hdis' : m_out.lower = .l0 := by
    cases hm : m_out.lower
    · rfl
    · simp only [Modality.discharged, hm] at hdis
      exact Bool.noConfusion hdis
  have hle : CtxLe Γ_in_out Γ_out := by
    intro z
    obtain ⟨hty, hlo⟩ := hinv_out.sameShape z
    have hlow := hinv_out.hlower hdis' z
    have hup : Upper.le (Γ_out.get z).mod.upper (Γ_in_out.get z).mod.upper = true := by
      by_cases hm : m_out = Modality.zero
      · have heq := hinv_out.hzero hm
        rw [heq]
        cases (Γ_in_out.get z).mod.upper <;> rfl
      · exact typing_val_upper_mono rfl (hinv_out.hv hm) z
    refine ⟨hty, hlo, ?_⟩
    simp only [Modality.le, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨Or.inl ?_, hup⟩
    rw [hlow]
    cases (Γ_out.get z).mod.lower <;> rfl
  exact Typing.tSub hsub hle

/-- **Wrapper matching `Theorems.typing_subst`** (`prf/Theorems.lean:183-196`).
    NOTE: Blocked on the `tAbsurd` soundness gap documented in the module header (`tAbsurd`
    relaxes `loans` and `lower` on unreachable leftovers, admitting a counterexample when `t`
    contains `tAbsurd`).  For `noAbsurdTerm t = true`, use `typing_subst_noAbsurd`. -/
theorem typing_subst {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {v : Val tv d n} {t : Term s tv d (n + 1)}
    {a b : Ty tv d} {m m_out : Modality}
    (hv : Typing Δ Γ_in v a Γ_mid)
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_mid) t b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hdis : m_out.discharged = true)
    (hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower)
    (hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper)
    (hzero : m.upper = .u0 → Γ_mid = Γ_in)
    (hnb0 : notBorrowedTerm 0 t = true)
    (hsafe : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ_in.get z).ty.wfAt .topReg = true ∧ (Γ_in.get z).loans = [] ∧
      notBorrowedTerm z.succ t = true) :
    Typing Δ Γ_in (subTerm0 v t) b Γ_out := by
  sorry -- Blocked on `tAbsurd` gap; `noAbsurdTerm t = true` case is proved in `typing_subst_noAbsurd`

end Irinquia.Proofs
