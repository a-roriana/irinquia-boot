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

theorem closureOut_arm {tv d : Nat} {mC : Modality} {bIn₁ bBodyIn : CtxEntry tv d}
    (h : bBodyIn.mod.upper ≠ .u0) :
    closureOut mC bIn₁ bBodyIn = ⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩ := by
  obtain ⟨ty₁, md₁, ls₁⟩ := bIn₁
  obtain ⟨tyB, mdB, lsB⟩ := bBodyIn
  obtain ⟨li, ui⟩ := mdB
  revert h
  cases ui
  · intro h; exact absurd rfl h
  · intro _; rfl
  · intro _; rfl

/-- A dead body entry keeps the earlier input modality (`vLam`). -/
theorem modWk_closureBodyIn_dead (mC m₁ : Modality) :
    modWk (closureBodyIn mC m₁ Modality.zero) Modality.zero = true := by
  rw [closureBodyIn_mod_zero (mC := mC) (mIn := m₁)]
  exact mod_wk_refl _

/-- A captured body entry lands on the earlier arm normal form (`vLam`). -/
theorem modWk_closureBodyIn_arm {mC m₁ mIn mBodyIn : Modality}
    (hm : modWk m₁ mIn = true) (hbody : mBodyIn = closureArmIn mC mIn)
    (hlive : mBodyIn.upper ≠ .u0) (hmu : mC.upper ≠ .u0)
    (harm : closureArmIn mC mIn ≠ Modality.zero) :
    modWk (closureBodyIn mC m₁ mBodyIn) mBodyIn = true := by
  subst hbody
  rw [closureBodyIn_live hlive]
  exact (closureArm_transport hmu hm harm).1

/-- The preserved precondition of a dead body entry (`vLam`). -/
theorem invAbsPre_closureBodyIn_dead (d : Bool) (pref : Lower) (mC m₁ : Modality) :
    invAbsPre d pref (closureBodyIn mC m₁ Modality.zero) Modality.zero = true := by
  rw [closureBodyIn_mod_zero (mC := mC) (mIn := m₁)]
  cases d <;> cases pref <;> decide

set_option maxHeartbeats 8000000 in
/-- The preserved precondition of a captured body entry (`vLam`). -/
theorem invAbsPre_closureBodyIn_arm {d : Bool} {pref : Lower} {mC m₁ mIn mBodyIn : Modality}
    (hpre : invAbsPre d pref m₁ mIn = true) (hm : modWk m₁ mIn = true)
    (hbody : mBodyIn = closureArmIn mC mIn) (hlive : mBodyIn.upper ≠ .u0)
    (hmu : mC.upper ≠ .u0) (harm : closureArmIn mC mIn ≠ Modality.zero) :
    invAbsPre d pref (closureBodyIn mC m₁ mBodyIn) mBodyIn = true := by
  subst hbody
  rw [closureBodyIn_live hlive]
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
  · obtain ⟨hwf, hmu, hlive, hbodyEq, houtEq⟩ := closureEntry_captured h hdead
    have harm : closureArmIn mC bIn.mod ≠ Modality.zero := by
      intro hc
      exact hdead (by rw [hbodyEq, hc]; rfl)
    obtain ⟨-, hwkOut, -⟩ := closureArm_transport hmu hm harm
    have hout₁ : closureOut mC bIn₁ bBodyIn = ⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩ :=
      closureOut_arm hdead
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hout₁, closureBodyIn_live hdead]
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
      · obtain ⟨-, hmu, -, hbodyEq, -⟩ := closureEntry_captured (hcl z) hdead
        have harm : closureArmIn m (Γ_in.get z).mod ≠ Modality.zero := by
          intro hc
          exact hdead (by rw [hbodyEq, hc]; rfl)
        exact modWk_closureBodyIn_arm (hp.wk z) hbodyEq hdead hmu harm
    · intro z
      show invAbsPre (fl z) (pref z) (Γ₁bodyIn.get z).mod (Γ_bodyIn.get z).mod = true
      rw [hΓ₁bodyIn z]
      by_cases hdead : (Γ_bodyIn.get z).mod.upper = .u0
      · obtain ⟨hzero, -⟩ := closureEntry_dead (hcl z) hdead
        rw [hzero]
        exact invAbsPre_closureBodyIn_dead (fl z) (pref z) m (Γ₁.get z).mod
      · obtain ⟨-, hmu, -, hbodyEq, -⟩ := closureEntry_captured (hcl z) hdead
        have harm : closureArmIn m (Γ_in.get z).mod ≠ Modality.zero := by
          intro hc
          exact hdead (by rw [hbodyEq, hc]; rfl)
        exact invAbsPre_closureBodyIn_arm (hp.pre z) (hp.wk z) hbodyEq hdead hmu harm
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

/-- `Lower.le` is reflexive. -/
theorem lower_le_self (l : Lower) : Lower.le l l = true := by
  cases l <;> rfl

/-- `SubstInvGen` relaxes `SubstInv.hzero` from `m.upper = .u0` to `m = Modality.zero` so that
    an intermediate `tSub` weakening `⟨.l1, .u1⟩ ↦ ⟨.l1, .u0⟩` stays valid until ruled out by
    `hdis : m_out.discharged = true` at the root.

    `hv` is guarded by `m.upper ≠ .u0` (rather than `m ≠ Modality.zero`): an erased target
    modality `⟨_, .u0⟩` means "no residual obligation at all", and demanding a typing of a rigid
    value there is unsatisfiable (see `substGen_vVar`). -/
structure SubstInvGen {tv : Nat} (Δ : TyEnv tv) {d n : Nat} (v : Val tv d n) (a : Ty tv d)
    (m : Modality) (Γ_in Γ_mid : Ctx tv d n) : Prop where
  hv : m.upper ≠ .u0 → Typing Δ Γ_in v a Γ_mid
  /-- Monotone replacement for the old (refutable) lower *equality*: a value typing never
      *raises* an entry's lower obligation (`Lower.le` is `l0 < l1`), i.e. `Γ_mid` keeps at most
      the obligations of `Γ_in`.  The `l0`-guard keeps it derivable from `typing_subst_noAbsurd`'s
      `hlower` hypothesis (which is an equality in that case, hence both directions). -/
  hlowerMono : m.lower = .l0 → ∀ z : Fin n, Lower.le (Γ_mid.get z).mod.lower (Γ_in.get z).mod.lower = true
  /-- Lower *equality* at a discharged gap.  This is the form in which the root step
      (`typing_subst_noAbsurd`) consumes the invariant to build its `CtxLe`, and it is exactly the
      `hlower` hypothesis available at the entry point.  It is not preserved by an unrestricted
      `CtxWkMod`-transport (a value typing may still *consume* an `uomega` entry, dropping its
      lower obligation), which is why `SubstInvGen.modMorphism_uomega` below is stated for the
      linear (`m.lower = .l1`) gap modality, where the field is vacuous. -/
  hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower
  hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper
  hzero : m = Modality.zero → Γ_mid = Γ_in

/-- Convert `SubstInv` to `SubstInvGen`. -/
theorem SubstInvGen.ofSubstInv {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInv Δ v a m Γ_in Γ_mid) : SubstInvGen Δ v a m Γ_in Γ_mid where
  hv := fun _ => h.hv
  hlowerMono := fun hl z => by rw [h.hlower hl z]; exact lower_le_self _
  hlower := h.hlower
  hupper := h.hupper
  hzero := fun hm => h.hzero (by rw [hm]; rfl)

/-- `SubstInvGen` survives consing a loan-free binder entry at the head. -/
theorem SubstInvGen.extend {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (e : CtxEntry tv d) (he : e.loans = []) :
    SubstInvGen Δ (shiftVTerm v) a m (Ctx.extend e Γ_in) (Ctx.extend e Γ_mid) where
  hv := fun hnz => typing_val_cons_weakening (h.hv hnz) e he
  hlowerMono := by
    intro hl z
    cases z using Fin.cases with
    | zero => exact lower_le_self _
    | succ j => exact h.hlowerMono hl j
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
  hlowerMono := by
    intro hl z
    rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR_lower, entryShiftR_lower]
    exact h.hlowerMono hl z
  hlower := by
    intro hl z
    rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR_lower, entryShiftR_lower]
    exact h.hlower hl z
  hupper := by
    intro hu z
    rw [ctx_shiftR_get, ctx_shiftR_get]
    exact h.hupper hu z
  hzero := fun hm => by rw [h.hzero hm]

/-- Recording a loan leaves every entry's modality untouched. -/
theorem addLoan_mod {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (l : Loan d) (z : Fin n) :
    ((Ctx.addLoan Γ x l).get z).mod = (Γ.get z).mod := by
  by_cases hxz : x = z
  · subst hxz; rw [ctx_addLoan_get_self]
  · rw [ctx_addLoan_get_ne _ _ hxz]

theorem ctx_addLoan_addLoan_swap {tv d n : Nat} (Γ : Ctx tv d n) {x y : Fin n} (hxy : x ≠ y)
    (l1 l2 : Loan d) :
    Ctx.addLoan (Ctx.addLoan Γ x l1) y l2 = Ctx.addLoan (Ctx.addLoan Γ y l2) x l1 := by
  apply Ctx.ext
  intro z
  show (Ctx.addLoan (Ctx.addLoan Γ x l1) y l2).get z
      = (Ctx.addLoan (Ctx.addLoan Γ y l2) x l1).get z
  have hyx : y ≠ x := Ne.symm hxy
  by_cases hzx : x = z
  · subst hzx
    calc (Ctx.addLoan (Ctx.addLoan Γ x l1) y l2).get x
        = (Ctx.addLoan Γ x l1).get x := ctx_addLoan_get_ne n (Ctx.addLoan Γ x l1) hyx l2
      _ = ⟨(Γ.get x).ty, (Γ.get x).mod, l1 :: (Γ.get x).loans⟩ := ctx_addLoan_get_self _ _ _
      _ = ⟨((Ctx.addLoan Γ y l2).get x).ty, ((Ctx.addLoan Γ y l2).get x).mod,
            l1 :: ((Ctx.addLoan Γ y l2).get x).loans⟩ := by
              rw [ctx_addLoan_get_ne n Γ hyx l2]
      _ = (Ctx.addLoan (Ctx.addLoan Γ y l2) x l1).get x := (ctx_addLoan_get_self _ _ _).symm
  · by_cases hzy : y = z
    · subst hzy
      calc (Ctx.addLoan (Ctx.addLoan Γ x l1) y l2).get y
          = ⟨((Ctx.addLoan Γ x l1).get y).ty, ((Ctx.addLoan Γ x l1).get y).mod,
              l2 :: ((Ctx.addLoan Γ x l1).get y).loans⟩ := ctx_addLoan_get_self _ _ _
        _ = ⟨(Γ.get y).ty, (Γ.get y).mod, l2 :: (Γ.get y).loans⟩ := by
              rw [ctx_addLoan_get_ne n Γ hxy l1]
        _ = (Ctx.addLoan Γ y l2).get y := (ctx_addLoan_get_self _ _ _).symm
        _ = (Ctx.addLoan (Ctx.addLoan Γ y l2) x l1).get y :=
              (ctx_addLoan_get_ne n (Ctx.addLoan Γ y l2) hxy l1).symm
    · calc (Ctx.addLoan (Ctx.addLoan Γ x l1) y l2).get z
          = (Ctx.addLoan Γ x l1).get z := ctx_addLoan_get_ne n (Ctx.addLoan Γ x l1) hzy l2
        _ = Γ.get z := ctx_addLoan_get_ne n Γ hzx l1
        _ = (Ctx.addLoan Γ y l2).get z := (ctx_addLoan_get_ne n Γ hzy l2).symm
        _ = (Ctx.addLoan (Ctx.addLoan Γ y l2) x l1).get z :=
              (ctx_addLoan_get_ne n (Ctx.addLoan Γ y l2) hzx l1).symm

theorem ctx_addLoan_extend_succ {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n)
    (x : Fin n) (l : Loan d) :
    Ctx.addLoan (Ctx.extend b Γ) x.succ l = Ctx.extend b (Ctx.addLoan Γ x l) := rfl

theorem ctx_shiftR_addLoan {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (l : Loan d) :
    (Ctx.addLoan Γ x l).shiftR = Ctx.addLoan (Ctx.shiftR Γ) x l.shiftR := by
  apply Ctx.ext
  intro z
  show ((Ctx.addLoan Γ x l).shiftR).get z = ((Ctx.addLoan (Ctx.shiftR Γ) x l.shiftR)).get z
  by_cases hxz : x = z
  · subst hxz
    rw [ctx_shiftR_get, ctx_addLoan_get_self, ctx_addLoan_get_self, ctx_shiftR_get]
    rfl
  · rw [ctx_shiftR_get, ctx_addLoan_get_ne n Γ hxz l, ctx_addLoan_get_ne n (Ctx.shiftR Γ) hxz l.shiftR,
      ctx_shiftR_get]

theorem ctx_popLocal_addLoan {tv d n : Nat} (Γ : Ctx tv (d+1) n) (x : Fin n) (l : Loan d) :
    (Ctx.addLoan Γ x l.shiftR).popLocal = Ctx.addLoan (Ctx.popLocal Γ) x l := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b tl ih =>
      cases x using Fin.cases with
      | zero =>
          show Ctx.extend ⟨b.ty.strengthen.getD .unit, b.mod,
              (l.shiftR :: b.loans).filterMap Loan.strengthen⟩ (Ctx.popLocal tl)
            = Ctx.addLoan (Ctx.extend ⟨b.ty.strengthen.getD .unit, b.mod,
                b.loans.filterMap Loan.strengthen⟩ (Ctx.popLocal tl)) 0 l
          rw [List.filterMap_cons, loan_strengthen_shiftR]
          rfl
      | succ k =>
          show Ctx.extend ⟨b.ty.strengthen.getD .unit, b.mod,
              b.loans.filterMap Loan.strengthen⟩ (Ctx.popLocal (Ctx.addLoan tl k l.shiftR))
            = Ctx.addLoan (Ctx.extend ⟨b.ty.strengthen.getD .unit, b.mod,
                b.loans.filterMap Loan.strengthen⟩ (Ctx.popLocal tl)) k.succ l
          rw [ih k]
          rfl

theorem closureEntry_addLoan {tv d : Nat} {r : Reg d} {m : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r m bIn bBodyIn bBodyOut bOut) (l : Loan d) :
    ClosureEntry r m ⟨bIn.ty, bIn.mod, l :: bIn.loans⟩ ⟨bBodyIn.ty, bBodyIn.mod, l :: bBodyIn.loans⟩
      ⟨bBodyOut.ty, bBodyOut.mod, l :: bBodyOut.loans⟩ ⟨bOut.ty, bOut.mod, l :: bOut.loans⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, by rw [h4], by rw [h5], by rw [h6], h7, h8⟩

theorem closureCtx_addLoan {tv d n : Nat} {r : Reg d} {m : Modality}
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n}
    (h : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out) (x : Fin n) (l : Loan d) :
    ClosureCtx r m (Γ_in.addLoan x l) (Γ_bodyIn.addLoan x l) (Γ_bodyOut.addLoan x l)
      (Γ_out.addLoan x l) := by
  intro z
  by_cases hxz : x = z
  · rw [← hxz]
    rw [ctx_addLoan_get_self, ctx_addLoan_get_self, ctx_addLoan_get_self, ctx_addLoan_get_self]
    exact closureEntry_addLoan (h x) l
  · rw [ctx_addLoan_get_ne n Γ_in hxz l, ctx_addLoan_get_ne n Γ_bodyIn hxz l,
      ctx_addLoan_get_ne n Γ_bodyOut hxz l, ctx_addLoan_get_ne n Γ_out hxz l]
    exact h z

theorem ctx_setMod_addLoan {tv d n : Nat} (Γ : Ctx tv d n) {x y : Fin n} (hxy : x ≠ y)
    (m : Modality) (l : Loan d) :
    Ctx.addLoan (Ctx.setMod Γ y m) x l = Ctx.setMod (Ctx.addLoan Γ x l) y m := by
  apply Ctx.ext
  intro z
  show (Ctx.addLoan (Ctx.setMod Γ y m) x l).get z = (Ctx.setMod (Ctx.addLoan Γ x l) y m).get z
  have hyx : y ≠ x := Ne.symm hxy
  by_cases hzx : x = z
  · subst hzx
    rw [ctx_addLoan_get_self, ctx_setMod_get_ne n Γ hyx m, ctx_setMod_get_ne n (Ctx.addLoan Γ x l) hyx m,
      ctx_addLoan_get_self]
  · by_cases hzy : y = z
    · subst hzy
      calc (Ctx.addLoan (Ctx.setMod Γ y m) x l).get y
          = (Ctx.setMod Γ y m).get y := ctx_addLoan_get_ne n (Ctx.setMod Γ y m) hxy l
        _ = ⟨(Γ.get y).ty, m, (Γ.get y).loans⟩ := ctx_setMod_get_self _ _ _
        _ = ⟨((Ctx.addLoan Γ x l).get y).ty, m, ((Ctx.addLoan Γ x l).get y).loans⟩ := by
              rw [ctx_addLoan_get_ne n Γ hxy l]
        _ = (Ctx.setMod (Ctx.addLoan Γ x l) y m).get y := (ctx_setMod_get_self _ _ _).symm
    · calc (Ctx.addLoan (Ctx.setMod Γ y m) x l).get z
          = (Ctx.setMod Γ y m).get z := ctx_addLoan_get_ne n (Ctx.setMod Γ y m) hzx l
        _ = Γ.get z := ctx_setMod_get_ne n Γ hzy m
        _ = (Ctx.addLoan Γ x l).get z := (ctx_addLoan_get_ne n Γ hzx l).symm
        _ = (Ctx.setMod (Ctx.addLoan Γ x l) y m).get z :=
              (ctx_setMod_get_ne n (Ctx.addLoan Γ x l) hzy m).symm

theorem fin_ne_of_beq_false {n : Nat} {x y : Fin n} (h : (y.val == x.val) = false) : y ≠ x :=
  fun hc => (of_decide_eq_false h) (by rw [hc])

theorem ctx_addLoan_get_of_beq_false {tv d n : Nat} (Γ : Ctx tv d n) {x y : Fin n}
    (l : Loan d) (h : (y.val == x.val) = false) :
    (Ctx.addLoan Γ x l).get y = Γ.get y :=
  ctx_addLoan_get_ne n Γ (Ne.symm (fin_ne_of_beq_false h)) l

theorem canBorrow_addLoan_beq_false {tv d n : Nat} {Γ : Ctx tv d n} {x y : Fin n}
    {bk : BorrowKind} (l : Loan d) (h : (y.val == x.val) = false) :
    canBorrow bk ((Ctx.addLoan Γ x l).get y).mod ((Ctx.addLoan Γ x l).get y).loans
      = canBorrow bk (Γ.get y).mod (Γ.get y).loans := by
  rw [ctx_addLoan_get_of_beq_false Γ l h]

theorem ctx_addLoan_addLoan_swap_beq_false {tv d n : Nat} (Γ : Ctx tv d n) {x y : Fin n}
    (l1 l2 : Loan d) (h : (y.val == x.val) = false) :
    Ctx.addLoan (Ctx.addLoan Γ x l1) y l2 = Ctx.addLoan (Ctx.addLoan Γ y l2) x l1 :=
  ctx_addLoan_addLoan_swap Γ (x := x) (y := y) (Ne.symm (fin_ne_of_beq_false h)) l1 l2

theorem typing_addLoan_unused_gen {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out → ∀ (x : Fin n) (l : Loan d), hasFreeVar x t = false →
      Typing Δ (Γ_in.addLoan x l) t a (Γ_out.addLoan x l) := by
  intro s d n Γ_in Γ_out t a hv
  induction hv with
  | vVar hl hu =>
      rename_i d' n' Γ₀ y m'
      intro x l hfree
      have hxy : y ≠ x := by
        simp only [hasFreeVar] at hfree
        exact fin_ne_of_beq_false hfree
      have h1 : (Ctx.addLoan Γ₀ x l).get y = Γ₀.get y :=
        ctx_addLoan_get_ne n' Γ₀ (x := x) (y := y) (Ne.symm hxy) l
      have hty : ((Ctx.addLoan Γ₀ x l).get y).ty = (Γ₀.get y).ty := addLoan_ty n' Γ₀ x l y
      rw [ctx_setMod_addLoan Γ₀ (Ne.symm hxy) m' l, ← hty]
      refine Typing.vVar ?_ ?_
      · rw [h1]; exact hl
      · rw [h1]; exact hu
  | vUnit => intro x l _; exact Typing.vUnit
  | vPair h1 h2 ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.vPair (ih1 x l hfree.1) (ih2 x l hfree.2)
  | vInl h1 hk ih =>
      intro x l hfree
      exact Typing.vInl (ih x l hfree) hk
  | vInr h1 hk ih =>
      intro x l hfree
      exact Typing.vInr (ih x l hfree) hk
  | vRoll h1 ih =>
      intro x l hfree
      exact Typing.vRoll (ih x l hfree)
  | vAlgAct hk => intro x l _; exact Typing.vAlgAct hk
  | vAlgPass => intro x l _; exact Typing.vAlgPass
  | tSub h1 h2 ih =>
      intro x l hfree
      exact Typing.tSub (ih x l hfree) (ctxLe_addLoan h2 x l)
  | tVal h1 ih =>
      intro x l hfree
      exact Typing.tVal (ih x l hfree)
  | tApp h1 h2 hu ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tApp (ih1 x l hfree.1) (ih2 x l hfree.2) hu
  | tFix h1 ih =>
      intro x l hfree
      exact Typing.tFix (ih x l hfree)
  | tGet hu1 hu2 hk h1 ih =>
      intro x l hfree
      exact Typing.tGet hu1 hu2 hk (ih x l hfree)
  | tReplace hk h1 h2 ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tReplace hk (ih1 x l hfree.1) (ih2 x l hfree.2)
  | tReborrow hle hsat hu hk h1 ih =>
      intro x l hfree
      exact Typing.tReborrow hle hsat hu hk (ih x l hfree)
  | tReborrowNested hle1 hle2 hu1 hu2 hsat hk h1 ih =>
      intro x l hfree
      exact Typing.tReborrowNested hle1 hle2 hu1 hu2 hsat hk (ih x l hfree)
  | tToDyn h1 ih =>
      intro x l hfree
      exact Typing.tToDyn (ih x l hfree)
  | tProjRefFst h1 ih =>
      intro x l hfree
      exact Typing.tProjRefFst (ih x l hfree)
  | tProjRefSnd h1 ih =>
      intro x l hfree
      exact Typing.tProjRefSnd (ih x l hfree)
  | tNew hlo hk hwf h1 ih =>
      intro x l hfree
      exact Typing.tNew hlo hk hwf (ih x l hfree)
  | tResume hproto hres hdelta hcl hul h1 h2 ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tResume hproto hres hdelta hcl hul (ih1 x l hfree.1) (ih2 x l hfree.2)
  | tAbsurd h1 hty hle ih =>
      intro x l hfree
      refine Typing.tAbsurd (ih x l hfree) ?_ ?_
      · intro z; simp only [addLoan_ty]; exact hty z
      · intro z; simp only [addLoan_mod]; exact hle z
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tCase (ih1 x l hfree.1.1) (ih2 x.succ l hfree.1.2) (ih3 x.succ l hfree.2)
        hdis1 hdis2
  | tSplit h1 h2 hdis1 hdis2 ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tSplit (ih1 x l hfree.1) (ih2 x.succ.succ l hfree.2) hdis1 hdis2
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tUnroll (ih1 x l hfree.1) (ih2 x.succ l hfree.2) hdis
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tWithAlgPass (ih1 x l hfree.1) hle (ih2 x.succ l hfree.2) hdis
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tCaseRef (ih1 x l hfree.1.1) (ih2 x.succ l hfree.1.2) (ih3 x.succ l hfree.2)
        hdis1 hdis2
  | tSplitRef h1 h2 hdis1 hdis2 ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      exact Typing.tSplitRef (ih1 x l hfree.1) (ih2 x.succ.succ l hfree.2) hdis1 hdis2
  | vLam HK HCL hbody HDIS HWA HWB ih =>
      intro x l hfree
      refine Typing.vLam HK (closureCtx_addLoan HCL x l) ?_ HDIS HWA HWB
      have hb := ih x.succ l hfree
      rw [ctx_addLoan_extend_succ, ctx_addLoan_extend_succ] at hb
      exact hb
  | tLet h1 hk h2 hdis hfilter hstrengthen ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      rw [← ctx_popLocal_addLoan]
      refine Typing.tLet (ih1 x l hfree.1) hk ?_ hdis hfilter hstrengthen
      have hb := ih2 x.succ (Loan.shiftR l) hfree.2
      rw [ctx_addLoan_extend_succ, ctx_addLoan_extend_succ, ← ctx_shiftR_addLoan] at hb
      exact hb
  | tWithAlgAct hproto h1 hle hu h2 hdis hfilter hstrengthen ih1 ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      rw [← ctx_popLocal_addLoan]
      refine Typing.tWithAlgAct hproto (ih1 x l hfree.1) hle hu ?_ hdis hfilter hstrengthen
      have hb := ih2 x.succ (Loan.shiftR l) hfree.2
      rw [ctx_addLoan_extend_succ, ctx_addLoan_extend_succ, ← ctx_shiftR_addLoan] at hb
      exact hb
  | tBorrowLocal hcb hbody hdis hfilter hstrengthen ih2 =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      rw [← ctx_popLocal_addLoan]
      refine Typing.tBorrowLocal ?_ ?_ hdis hfilter hstrengthen
      · rw [canBorrow_addLoan_beq_false l hfree.1]; exact hcb
      · have hb := ih2 x.succ (Loan.shiftR l) hfree.2
        rw [ctx_addLoan_extend_succ, ctx_addLoan_extend_succ] at hb
        rw [← ctx_addLoan_addLoan_swap_beq_false _ _ _ hfree.1, ← ctx_shiftR_addLoan,
          ← ctx_addLoan_get_of_beq_false _ l hfree.1] at hb
        exact hb
  | tBorrowOuter hwf hcb hbody hdis ih =>
      intro x l hfree
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      refine Typing.tBorrowOuter ?_ ?_ ?_ hdis
      · rw [addLoan_ty]; exact hwf
      · rw [canBorrow_addLoan_beq_false l hfree.1]; exact hcb
      · have hb := ih x.succ l hfree.2
        rw [ctx_addLoan_extend_succ, ctx_addLoan_extend_succ] at hb
        rw [← ctx_addLoan_addLoan_swap_beq_false _ _ _ hfree.1,
          ← ctx_addLoan_get_of_beq_false _ l hfree.1] at hb
        exact hb

/-- `Val` typing is preserved when adding a loan to a variable that does not occur free. -/
theorem typing_val_addLoan_unused {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ_in t a Γ_out → ∀ (x : Fin n) (l : Loan d),
      hasFreeVar x t = false →
      Typing Δ (Γ_in.addLoan x l) t a (Γ_out.addLoan x l) := by
  intro s d n Γ₁ Γ₂ t a _ hv x l hfree
  exact typing_addLoan_unused_gen hv x l hfree

/-- `SubstInvGen` survives recording a loan on an unused variable. -/
theorem SubstInvGen.addLoan_unused {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (x : Fin n) (l : Loan d)
    (hfree : hasFreeVar x v = false) :
    SubstInvGen Δ v a m (Γ_in.addLoan x l) (Γ_mid.addLoan x l) where
  hv := fun hnz => typing_val_addLoan_unused rfl (h.hv hnz) x l hfree
  hlowerMono := by
    intro hl z
    by_cases hxz : x = z
    · subst hxz; rw [ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.hlowerMono hl x
    · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz]; exact h.hlowerMono hl z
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

def ctxPull {tv d : Nat} {n m : Nat} (ρ : Fin n → Fin m) (Γ : Ctx tv d m) : Ctx tv d n :=
  Ctx.ofFn n (fun x => Γ.get (ρ x))

theorem ctxPull_get {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ : Ctx tv d m) (x : Fin n) :
    (ctxPull ρ Γ).get x = Γ.get (ρ x) := Ctx.ofFn_get n _ x

theorem ctxPull_liftRen_extend {tv d n m : Nat} (ρ : Fin n → Fin m) (e : CtxEntry tv d)
    (Γ : Ctx tv d m) :
    ctxPull (liftRen ρ) (Ctx.extend e Γ) = Ctx.extend e (ctxPull ρ Γ) := by
  apply Ctx.ext
  intro x
  cases x using Fin.cases with
  | zero => rw [ctxPull_get, liftRen_zero, ctx_get_zero, ctx_get_zero]
  | succ j => rw [ctxPull_get, liftRen_succ, ctx_get_succ, ctx_get_succ, ctxPull_get]

theorem ctxPull_setMod {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (Γ : Ctx tv d m) (x : Fin n)
    (mo : Modality) :
    ctxPull ρ (Ctx.setMod Γ (ρ x) mo) = Ctx.setMod (ctxPull ρ Γ) x mo := by
  apply Ctx.ext
  intro z
  by_cases hzx : z = x
  · subst hzx
    rw [ctxPull_get, ctx_setMod_get_self, ctx_setMod_get_self, ctxPull_get]
  · rw [ctxPull_get,
      ctx_setMod_get_ne _ Γ (x := ρ x) (y := ρ z) (fun hc => hzx (hinj z x hc.symm)) mo,
      ctx_setMod_get_ne _ (ctxPull ρ Γ) (x := x) (y := z) (fun hc => hzx hc.symm) mo,
      ctxPull_get]

theorem ctxPull_addLoan {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (Γ : Ctx tv d m) (x : Fin n) (l : Loan d) :
    ctxPull ρ (Ctx.addLoan Γ (ρ x) l) = Ctx.addLoan (ctxPull ρ Γ) x l := by
  apply Ctx.ext
  intro z
  by_cases hzx : z = x
  · subst hzx
    rw [ctxPull_get, ctx_addLoan_get_self, ctx_addLoan_get_self, ctxPull_get]
  · rw [ctxPull_get,
      ctx_addLoan_get_ne _ Γ (x := ρ x) (y := ρ z) (fun hc => hzx (hinj z x hc.symm)) l,
      ctx_addLoan_get_ne _ (ctxPull ρ Γ) (x := x) (y := z) (fun hc => hzx hc.symm) l,
      ctxPull_get]

theorem ctxPull_shiftR {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ : Ctx tv d m) :
    ctxPull ρ (Ctx.shiftR Γ) = Ctx.shiftR (ctxPull ρ Γ) := by
  apply Ctx.ext
  intro z
  rw [ctxPull_get, ctx_shiftR_get, ctx_shiftR_get, ctxPull_get]

theorem ctxPull_popLocal {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ : Ctx tv (d+1) m) :
    ctxPull ρ (Ctx.popLocal Γ) = Ctx.popLocal (ctxPull ρ Γ) := by
  apply Ctx.ext
  intro z
  rw [ctxPull_get, ctx_popLocal_get, ctx_popLocal_get, ctxPull_get]

theorem ctxLe_pull {tv d n m : Nat} (ρ : Fin n → Fin m) {Γ₁ Γ₂ : Ctx tv d m}
    (h : CtxLe Γ₁ Γ₂) : CtxLe (ctxPull ρ Γ₁) (ctxPull ρ Γ₂) := by
  intro z
  obtain ⟨h1, h2, h3⟩ := h (ρ z)
  rw [ctxPull_get, ctxPull_get]
  exact ⟨h1, h2, h3⟩

theorem closureCtx_pull {tv d n m : Nat} {ρ : Fin n → Fin m} {r : Reg d} {mo : Modality}
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d m}
    (h : ClosureCtx r mo Γ_in Γ_bodyIn Γ_bodyOut Γ_out) :
    ClosureCtx r mo (ctxPull ρ Γ_in) (ctxPull ρ Γ_bodyIn) (ctxPull ρ Γ_bodyOut)
      (ctxPull ρ Γ_out) := by
  intro z
  rw [ctxPull_get, ctxPull_get, ctxPull_get, ctxPull_get]
  exact h (ρ z)

theorem typing_ren_inv {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d m : Nat} {Γ : Ctx tv d m} {a : Ty tv d} {Γout : Ctx tv d m}
      (t₀ : Term s tv d m), Typing Δ Γ t₀ a Γout →
      ∀ {n : Nat} {t : Term s tv d n} (ρ : Fin n → Fin m),
        (∀ x y : Fin n, ρ x = ρ y → x = y) → t₀ = renTerm ρ t →
        Typing Δ (ctxPull ρ Γ) t a (ctxPull ρ Γout) := by
  intro s d m Γ a Γout t₀ hv
  induction hv with
  | vVar hl hu =>
      intro n t ρ hinj h
      cases t with
      | var y =>
          simp only [renTerm, Term.var.injEq] at h
          subst h
          rw [← ctxPull_get ρ _ y, ctxPull_setMod hinj _ y _]
          exact Typing.vVar (by rw [ctxPull_get]; exact hl) (by rw [ctxPull_get]; exact hu)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vUnit =>
      intro n t ρ hinj h
      cases t with
      | unit => exact Typing.vUnit
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vPair h1 h2 ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | pair w1 w2 =>
          simp only [renTerm, Term.pair.injEq] at h
          exact Typing.vPair (ih1 ρ hinj h.1) (ih2 ρ hinj h.2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vInl h1 hk ih =>
      intro n t ρ hinj h
      cases t with
      | inl w b' =>
          simp only [renTerm, Term.inl.injEq] at h
          obtain ⟨h1, rfl⟩ := h
          exact Typing.vInl (ih ρ hinj h1) hk
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vInr h1 hk ih =>
      intro n t ρ hinj h
      cases t with
      | inr a' w =>
          simp only [renTerm, Term.inr.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.vInr (ih ρ hinj h2) hk
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vRoll h1 ih =>
      intro n t ρ hinj h
      cases t with
      | roll body w =>
          simp only [renTerm, Term.roll.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.vRoll (ih ρ hinj h2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vAlgAct hk =>
      intro n t ρ hinj h
      cases t with
      | algAct r' mo' g' ret' aid' =>
          simp only [renTerm, Term.algAct.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact Typing.vAlgAct hk
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | vAlgPass =>
      intro n t ρ hinj h
      cases t with
      | algPass r' mo' sig' aid' =>
          simp only [renTerm, Term.algPass.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact Typing.vAlgPass
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tSub h1 h2 ih =>
      intro n t ρ hinj h
      exact Typing.tSub (ih ρ hinj h) (ctxLe_pull ρ h2)
  | vLam HK HCL hbody HDIS HWA HWB ihbody =>
      intro n t ρ hinj h
      cases t with
      | lam r' mo' ty' e' =>
          simp only [renTerm, Term.lam.injEq] at h
          obtain ⟨rfl, rfl, rfl, hbe⟩ := h
          refine Typing.vLam HK (closureCtx_pull HCL) ?_ HDIS HWA HWB
          have hb := ihbody (liftRen ρ) (liftRen_inj hinj) hbe
          rw [ctxPull_liftRen_extend, ctxPull_liftRen_extend] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tVal h1 ih =>
      intro n t ρ hinj h
      cases t with
      | val w =>
          simp only [renTerm, Term.val.injEq] at h
          exact Typing.tVal (ih ρ hinj h)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tApp h1 h2 hu ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | app w1 w2 =>
          simp only [renTerm, Term.app.injEq] at h
          exact Typing.tApp (ih1 ρ hinj h.1) (ih2 ρ hinj h.2) hu
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tFix h1 ih =>
      intro n t ρ hinj h
      cases t with
      | fix w =>
          simp only [renTerm, Term.fix.injEq] at h
          exact Typing.tFix (ih ρ hinj h)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tAbsurd h1 hty hle ih =>
      intro n t ρ hinj h
      cases t with
      | absurd A w =>
          simp only [renTerm, Term.absurd.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          refine Typing.tAbsurd (ih ρ hinj h2) ?_ ?_
          · intro z; rw [ctxPull_get, ctxPull_get]; exact hty (ρ z)
          · intro z; rw [ctxPull_get, ctxPull_get]; exact hle (ρ z)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tNew hlo hk hwf h1 ih =>
      intro n t ρ hinj h
      cases t with
      | refNew r' w =>
          simp only [renTerm, Term.refNew.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.tNew hlo hk hwf (ih ρ hinj h2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tGet hu1 hu2 hk h1 ih =>
      intro n t ρ hinj h
      cases t with
      | get w =>
          simp only [renTerm, Term.get.injEq] at h
          exact Typing.tGet hu1 hu2 hk (ih ρ hinj h)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tReplace hk h1 h2 ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | replace w1 w2 =>
          simp only [renTerm, Term.replace.injEq] at h
          exact Typing.tReplace hk (ih1 ρ hinj h.1) (ih2 ρ hinj h.2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tReborrow hle hsat hu hk h1 ih =>
      intro n t ρ hinj h
      cases t with
      | reborrow r' mo' w =>
          simp only [renTerm, Term.reborrow.injEq] at h
          obtain ⟨rfl, rfl, h3⟩ := h
          exact Typing.tReborrow hle hsat hu hk (ih ρ hinj h3)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tReborrowNested hle1 hle2 hu1 hu2 hsat hk h1 ih =>
      intro n t ρ hinj h
      cases t with
      | reborrowNested r' mo' w =>
          simp only [renTerm, Term.reborrowNested.injEq] at h
          obtain ⟨rfl, rfl, h3⟩ := h
          exact Typing.tReborrowNested hle1 hle2 hu1 hu2 hsat hk (ih ρ hinj h3)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tToDyn h1 ih =>
      intro n t ρ hinj h
      cases t with
      | toDyn sig w =>
          simp only [renTerm, Term.toDyn.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.tToDyn (ih ρ hinj h2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tProjRefFst h1 ih =>
      intro n t ρ hinj h
      cases t with
      | projRef fst w =>
          simp only [renTerm, Term.projRef.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.tProjRefFst (ih ρ hinj h2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tProjRefSnd h1 ih =>
      intro n t ρ hinj h
      cases t with
      | projRef fst w =>
          simp only [renTerm, Term.projRef.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Typing.tProjRefSnd (ih ρ hinj h2)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tResume hproto hres hdelta hcl hul h1 h2 ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | resume wK beta w =>
          simp only [renTerm, Term.resume.injEq] at h
          obtain ⟨h1e, rfl, h3e⟩ := h
          exact Typing.tResume hproto hres hdelta hcl hul (ih1 ρ hinj h1e) (ih2 ρ hinj h3e)
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | unroll w f =>
          simp only [renTerm, Term.unroll.injEq] at h
          obtain ⟨h1e, h2e⟩ := h
          refine Typing.tUnroll (ih1 ρ hinj h1e) ?_ hdis
          have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
          simp only [ctxPull_liftRen_extend] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | withAlgPass r' w f =>
          simp only [renTerm, Term.withAlgPass.injEq] at h
          obtain ⟨rfl, h1e, h2e⟩ := h
          refine Typing.tWithAlgPass (ih1 ρ hinj h1e) hle ?_ hdis
          have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
          simp only [ctxPull_liftRen_extend] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tSplit h1 h2 hdis1 hdis2 ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | split w f =>
          simp only [renTerm, Term.split.injEq] at h
          obtain ⟨h1e, h2e⟩ := h
          refine Typing.tSplit (ih1 ρ hinj h1e) ?_ hdis1 hdis2
          have hb := ih2 (liftRen (liftRen ρ)) (liftRen_inj (liftRen_inj hinj)) h2e
          simp only [ctxPull_liftRen_extend] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro n t ρ hinj h
      cases t with
      | case w f1 f2 =>
          simp only [renTerm, Term.case.injEq] at h
          obtain ⟨h1e, h2e, h3e⟩ := h
          refine Typing.tCase (ih1 ρ hinj h1e) ?_ ?_ hdis1 hdis2
          · have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
            simp only [ctxPull_liftRen_extend] at hb
            exact hb
          · have hb := ih3 (liftRen ρ) (liftRen_inj hinj) h3e
            simp only [ctxPull_liftRen_extend] at hb
            exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tSplitRef h1 h2 hdis1 hdis2 ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | splitRef w f =>
          simp only [renTerm, Term.splitRef.injEq] at h
          obtain ⟨h1e, h2e⟩ := h
          refine Typing.tSplitRef (ih1 ρ hinj h1e) ?_ hdis1 hdis2
          have hb := ih2 (liftRen (liftRen ρ)) (liftRen_inj (liftRen_inj hinj)) h2e
          simp only [ctxPull_liftRen_extend] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro n t ρ hinj h
      cases t with
      | caseRef w f1 f2 =>
          simp only [renTerm, Term.caseRef.injEq] at h
          obtain ⟨h1e, h2e, h3e⟩ := h
          refine Typing.tCaseRef (ih1 ρ hinj h1e) ?_ ?_ hdis1 hdis2
          · have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
            simp only [ctxPull_liftRen_extend] at hb
            exact hb
          · have hb := ih3 (liftRen ρ) (liftRen_inj hinj) h3e
            simp only [ctxPull_liftRen_extend] at hb
            exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tLet h1 hk h2 hdis hfilter hstrengthen ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | letIn f1 f2 =>
          simp only [renTerm, Term.letIn.injEq] at h
          obtain ⟨h1e, h2e⟩ := h
          rw [ctxPull_popLocal]
          refine Typing.tLet (ih1 ρ hinj h1e) hk ?_ hdis hfilter hstrengthen
          have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
          simp only [ctxPull_liftRen_extend, ctxPull_shiftR] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tWithAlgAct hproto h1 hle hu h2 hdis hfilter hstrengthen ih1 ih2 =>
      intro n t ρ hinj h
      cases t with
      | withAlgAct r' w f =>
          simp only [renTerm, Term.withAlgAct.injEq] at h
          obtain ⟨rfl, h1e, h2e⟩ := h
          rw [ctxPull_popLocal]
          refine Typing.tWithAlgAct hproto (ih1 ρ hinj h1e) hle hu ?_ hdis hfilter hstrengthen
          have hb := ih2 (liftRen ρ) (liftRen_inj hinj) h2e
          simp only [ctxPull_liftRen_extend, ctxPull_shiftR] at hb
          exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tBorrowLocal hcb hbody hdis hfilter hstrengthen ih =>
      intro n t ρ hinj h
      cases t with
      | borrowLocal bk x' f =>
          simp only [renTerm, Term.borrowLocal.injEq] at h
          obtain ⟨rfl, hx, h3⟩ := h
          rw [ctxPull_popLocal]
          refine Typing.tBorrowLocal ?_ ?_ hdis hfilter hstrengthen
          · rw [ctxPull_get, ← hx]; exact hcb
          · have hb := ih (liftRen ρ) (liftRen_inj hinj) h3
            simp only [ctxPull_liftRen_extend] at hb
            rw [hx] at hb
            simp only [ctxPull_addLoan hinj, ctxPull_shiftR] at hb
            rw [← ctxPull_get ρ _ x'] at hb
            exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)
  | tBorrowOuter hwf hcb hbody hdis ih =>
      intro n t ρ hinj h
      cases t with
      | borrowOuter r' bk x' f =>
          simp only [renTerm, Term.borrowOuter.injEq] at h
          obtain ⟨rfl, rfl, hx, h3⟩ := h
          refine Typing.tBorrowOuter ?_ ?_ ?_ hdis
          · rw [ctxPull_get, ← hx]; exact hwf
          · rw [ctxPull_get, ← hx]; exact hcb
          · have hb := ih (liftRen ρ) (liftRen_inj hinj) h3
            simp only [ctxPull_liftRen_extend] at hb
            rw [hx] at hb
            simp only [ctxPull_addLoan hinj] at hb
            rw [← ctxPull_get ρ _ x'] at hb
            exact hb
      | _ => simp only [renTerm] at h; exact absurd h (by simp)


theorem ctxPull_succ_extend {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) :
    ctxPull (Fin.succ : Fin n → Fin (n+1)) (Ctx.extend b Γ) = Γ := by
  apply Ctx.ext
  intro z
  rw [ctxPull_get, ctx_get_succ]

/-- Strengthening a shifted value typing by dropping an unused head binder (`0`). -/
theorem typing_val_unextend {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {bIn bMid : CtxEntry tv d} {Γ_in Γ_mid : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ (Ctx.extend bIn Γ_in) (shiftVTerm v) a (Ctx.extend bMid Γ_mid)) :
    Typing Δ Γ_in v a Γ_mid := by
  have h := typing_ren_inv (t₀ := shiftVTerm v) hv (ρ := Fin.succ)
    (fun x y hxy => Fin.succ_inj.mp hxy) rfl
  rw [ctxPull_succ_extend, ctxPull_succ_extend] at h
  exact h

/-- Dropping an unused head entry from `SubstInvGen` (`tail`). -/
theorem SubstInvGen.tail {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {bIn bMid : CtxEntry tv d} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInvGen Δ (shiftVTerm v) a m (Ctx.extend bIn Γ_in) (Ctx.extend bMid Γ_mid)) :
    SubstInvGen Δ v a m Γ_in Γ_mid where
  hv := fun hnz => typing_val_unextend (h.hv hnz)
  hlowerMono := fun hl z => h.hlowerMono hl z.succ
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
  -- **Not provable as stated** (hence the `sorry`): `tToDyn`'s return type `.ref r m (.dyn sig bRet)`
  -- has a *free* `bRet` which does not occur in the term, so a source typing of a
  -- `renTermR (skipAt sv)`-image value can carry a non-image *type* into an intermediate context.
  -- Concretely (see `tToDyn` in `Typing.lean`), `.toDyn sig (.algPass topReg m sig aid)` inhabits
  -- `.ref topReg m (.dyn sig bRet)` for *every* `bRet`; taking `bRet := .ref (.local sv) lin .unit`
  -- gives an intermediate context entry `a1 := .ref topReg m (.dyn sig (.ref (.local sv) lin .unit))`
  -- (e.g. under a `.split` inside a `vLam` body).  The conclusion then has to be built by `tSplit`,
  -- whose body context forces `a1 = a1'.renR (skipAt sv)`, impossible because
  --   `reg_ren_ne_skipped : (r : Reg d) → Reg.ren (skipAt sv) r ≠ Reg.local sv`
  -- (immediate from `skipAt_ne_val`).  Same obstruction for `tResume`'s free `bRet`.
  -- A provable replacement is the *image form*
  --   `Typing Δ (Ctx.renR ρ Λ_in) (renTermR ρ t) (a.renR ρ) (Ctx.renR ρ Λ_out) → Typing Δ Λ_in t a Λ_out`
  -- (`ρ` a variable renaming, contexts literal `Ctx.renR` images), where `Ctx.renR`-shape inversion
  -- supplies every preimage; that changes the `SubstInvGen.popLocal`/Section 3 interface.
  sorry

/-- `SubstInvGen` survives region-`0` exit (`popLocal`). -/
theorem SubstInvGen.popLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv (d + 1) n}
    (h : SubstInvGen Δ (shiftRTerm v) a.shiftR m Γ_in Γ_mid)
    (hty : ∀ z : Fin n, ∃ ty' : Ty tv d, (Γ_in.get z).ty = ty'.shiftR) :
    SubstInvGen Δ v a m Γ_in.popLocal Γ_mid.popLocal where
  hv := fun hnz => typing_val_popLocal (h.hv hnz) hty
  hlowerMono := fun hl z => by
    rw [ctx_popLocal_get, ctx_popLocal_get]
    exact h.hlowerMono hl z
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
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (z : Fin n)
    (hm : m = Modality.zero ∨ m.upper ≠ .u0) :
    (Γ_mid.get z).ty = (Γ_in.get z).ty ∧ (Γ_mid.get z).loans = (Γ_in.get z).loans := by
  rcases hm with hm | hu
  · have heq := h.hzero hm
    rw [heq]
    exact ⟨rfl, rfl⟩
  · exact ⟨typing_out_ty (h.hv hu) z, typing_val_loans rfl (h.hv hu) z⟩

/-- `modWk` never raises an entry's `Lower` obligation (`Lower.le` is `l0 < l1`). -/
theorem modWk_lower_le {m₁ m : Modality} (h : modWk m₁ m = true) :
    Lower.le m₁.lower m.lower = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert h
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> decide

/-- **`upper`-preservation table for `SubstInvGen.modMorphism_uomega`.**  A `CtxWkMod` morphism
    followed by a single `modStep` step keeps an entry's permission bound exactly, provided the two
    `CtxWkMod` endpoints agree on `upper` with `Γ_in`/`Γ_mid` and those agree with each other.
    Exhaustive over the 6 × 6 × 6 × 6 modality lattice: no exception. -/
theorem modWk_step_upper_eq {m₁ m_in m_mid m₂ : Modality}
    (h1 : modWk m₁ m_in = true) (h2 : modWk m₂ m_mid = true) (h3 : modStep m₁ m₂ = true)
    (h4 : m_mid.upper = m_in.upper) (h5 : m₁.upper = m_in.upper) :
    m₂.upper = m₁.upper := by
  obtain ⟨a, b⟩ := m₁
  obtain ⟨c, d⟩ := m_in
  obtain ⟨e, f⟩ := m_mid
  obtain ⟨g, h⟩ := m₂
  revert h1 h2 h3 h4 h5
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> decide

/-- **`SubstInvGen` transport along `typing_modMorphism` (`rel` gap modality).**

    For the linear/live gap modality `⟨.l1, .uomega⟩` the two lower-bound fields of the invariant are
    vacuous (`m.lower = .l1 ≠ .l0`), so a full `CtxWkMod Γ₁ Γ_in` transport can rebuild every field:

    * `hv` — `typing_modMorphism` (the guard is on `m.upper`, untouched by the transport);
    * `hlowerMono` — vacuous (`m.lower = .l1`);
    * `hlower` — vacuous (same reason);
    * `hupper` — the exhaustive table `modWk_step_upper_eq`, fed with `typing_val_mod_step` of the
      transported typing plus `hup` and `h.hupper hu`;
    * `hzero` — vacuous (`m.upper = .uomega` contradicts `m = Modality.zero`).

    The restriction `hl : m.lower = .l1` is *not* cosmetic: with the lower-equality field present the
    unrestricted statement (`hu` only) is refutable — `m = ⟨.l0, .uomega⟩`,
    `Γ_in = Γ_mid = [⟨.unit, ⟨.l1, .uomega⟩, []⟩]`, `v = .var 0`, `Γ₁ = Γ_in` and the transported
    output `Γ₂ = [⟨.unit, ⟨.l0, .uomega⟩, []⟩]` (the entry is *consumed*) satisfies every hypothesis
    but violates `hlower`.  An exhaustive `decide` over the 6⁴ modality quadruples confirms that
    `Lower.le`-monotonicity (not equality) is what survives an unrestricted transport, and the
    monotone field `hlowerMono` records precisely that. -/
theorem SubstInvGen.modMorphism_uomega {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {v : Val tv d n} {a : Ty tv d} {m : Modality} {Γ_in Γ_mid Γ₁ : Ctx tv d n}
    (h : SubstInvGen Δ v a m Γ_in Γ_mid) (hu : m.upper = .uomega) (hl : m.lower = .l1)
    (hwk : CtxWkMod Γ₁ Γ_in)
    (hup : ∀ z : Fin n, (Γ₁.get z).mod.upper = (Γ_in.get z).mod.upper) :
    ∃ Γ₂, SubstInvGen Δ v a m Γ₁ Γ₂ ∧ CtxWkMod Γ₂ Γ_mid := by
  obtain ⟨Γ₂, ht₂, hwk₂⟩ := typing_modMorphism (h.hv (by rw [hu]; decide)) Γ₁ hwk
  have hne : m.lower ≠ .l0 := by rw [hl]; decide
  refine ⟨Γ₂, ⟨fun _ => ht₂, ?_, ?_, ?_, ?_⟩, hwk₂⟩
  · intro h0 z
    exact absurd h0 hne
  · intro h0 z
    exact absurd h0 hne
  · intro _ z
    exact modWk_step_upper_eq (hwk.mod z) (hwk₂.mod z) (typing_val_mod_step rfl ht₂ z)
      (h.hupper hu z) (hup z)
  · intro hm
    rw [hm] at hu
    exact absurd hu (by decide)



/-! ### Region-slot strengthening layer (`typing_strengthenAt` scaffolding)

`skipAt s : Fin d → Fin (d+1)` is the region injection omitting slot `s`; `regPopAt` / `tyPopAt` /
`loanPopAt` are its (partial) inverses on regions, types and loans, "dropping slot `s` and lowering
higher slots".  The key facts are the round-trip `*PopAt_ren` lemmas (`pop (ren ρ a) = some a`) and
the `s = 0` bridges `*PopAt_zero`, which identify `tyPopAt 0` with `Ty.strengthen` and
`loanPopAt 0` with `Loan.strengthen` (needed to instantiate the eventual `k = 0` case as
`typing_val_popLocal`).  These are the bottom layer for `typing_strengthenAt`. -/

def skipAt {d : Nat} (s : Fin (d + 1)) (i : Fin d) : Fin (d + 1) :=
  ⟨if i.val < s.val then i.val else i.val + 1, by split <;> omega⟩
theorem skipAt_val {d : Nat} (s : Fin (d + 1)) (i : Fin d) :
    (skipAt s i).val = if i.val < s.val then i.val else i.val + 1 := rfl
theorem skipAt_val_lt {d : Nat} {s : Fin (d + 1)} {i : Fin d} (h : i.val < s.val) :
    (skipAt s i).val = i.val := by
  show (if i.val < s.val then i.val else i.val + 1) = i.val
  split
  · rfl
  · omega
theorem skipAt_val_ge {d : Nat} {s : Fin (d + 1)} {i : Fin d} (h : ¬ i.val < s.val) :
    (skipAt s i).val = i.val + 1 := by
  show (if i.val < s.val then i.val else i.val + 1) = i.val + 1
  split
  · omega
  · rfl
theorem skipAt_ne_val {d : Nat} (s : Fin (d + 1)) (i : Fin d) : (skipAt s i).val ≠ s.val := by
  by_cases h : i.val < s.val
  · rw [skipAt_val_lt h]; omega
  · rw [skipAt_val_ge h]; omega

theorem skipAt_inj {d : Nat} {s : Fin (d + 1)} {i j : Fin d} (h : skipAt s i = skipAt s j) :
    i = j := by
  have hv := congrArg Fin.val h
  by_cases hi : i.val < s.val <;> by_cases hj : j.val < s.val
  · rw [skipAt_val_lt hi, skipAt_val_lt hj] at hv; exact Fin.ext hv
  · rw [skipAt_val_lt hi, skipAt_val_ge hj] at hv; omega
  · rw [skipAt_val_ge hi, skipAt_val_lt hj] at hv; omega
  · rw [skipAt_val_ge hi, skipAt_val_ge hj] at hv; exact Fin.ext (by omega)

theorem skipAt_zero_eq {d : Nat} :
    skipAt (0 : Fin (d + 1)) = (Fin.succ : Fin d → Fin (d + 1)) := by
  funext i
  refine Fin.ext ?_
  show (if i.val < 0 then i.val else i.val + 1) = i.succ.val
  simp

theorem liftRen_skipAt {d : Nat} (s : Fin (d + 1)) :
    Reg.liftRen (skipAt s) = skipAt (Fin.succ s) := by
  funext i
  refine Fin.ext ?_
  cases i using Fin.cases with
  | zero =>
      show (Reg.liftRen (skipAt s) 0).val = (skipAt (Fin.succ s) 0).val
      have h1 : Reg.liftRen (skipAt s) 0 = (0 : Fin (d + 2)) := rfl
      rw [h1]
      show (0 : Nat) = (skipAt (Fin.succ s) (0 : Fin (d + 1))).val
      rw [skipAt_val]
      split <;> simp_all
  | succ k =>
      show (Reg.liftRen (skipAt s) k.succ).val = (skipAt (Fin.succ s) k.succ).val
      have h2 : Reg.liftRen (skipAt s) k.succ = (skipAt s k).succ := rfl
      rw [h2]
      show (skipAt s k).val + 1 = (skipAt (Fin.succ s) k.succ).val
      rw [skipAt_val, skipAt_val]
      simp only [Fin.val_succ]
      split <;> split <;> omega

def regPopAt {d : Nat} (s : Fin (d + 1)) (r : Reg (d + 1)) : Option (Reg d) :=
  match r with
  | Reg.topReg => some Reg.topReg
  | Reg.local i =>
      if h1 : i.val < s.val then some (Reg.local ⟨i.val, by omega⟩)
      else if h2 : i.val = s.val then none
      else some (Reg.local ⟨i.val - 1, by omega⟩)

theorem regPopAt_local_lt {d : Nat} {s : Fin (d + 1)} {i : Fin (d + 1)}
    (h : i.val < s.val) :
    regPopAt s (Reg.local i) = some (Reg.local ⟨i.val, by omega⟩) := by
  simp only [regPopAt]
  rw [dite_eq_left h]

theorem regPopAt_local_eq {d : Nat} {s : Fin (d + 1)} {i : Fin (d + 1)} (h : i.val = s.val) :
    regPopAt s (Reg.local i) = none := by
  simp only [regPopAt]
  rw [dite_eq_right (by omega : ¬ i.val < s.val), dite_eq_left h]

theorem regPopAt_local_gt {d : Nat} {s : Fin (d + 1)} {i : Fin (d + 1)}
    (h1 : ¬ i.val < s.val) (h2 : ¬ i.val = s.val) :
    regPopAt s (Reg.local i) = some (Reg.local ⟨i.val - 1, by omega⟩) := by
  simp only [regPopAt]
  rw [dite_eq_right h1, dite_eq_right h2]

theorem regPopAt_ren {d : Nat} (s : Fin (d + 1)) (r : Reg d) :
    regPopAt s (Reg.ren (skipAt s) r) = some r := by
  cases r with
  | topReg => rfl
  | «local» j =>
      have hne : (skipAt s j).val ≠ s.val := skipAt_ne_val s j
      show regPopAt s (Reg.local (skipAt s j)) = some (Reg.local j)
      by_cases hj : j.val < s.val
      · have hv : (skipAt s j).val = j.val := skipAt_val_lt hj
        have hlt : (skipAt s j).val < s.val := by rw [hv]; exact hj
        refine (regPopAt_local_lt (s := s) (i := skipAt s j) hlt).trans ?_
        simp only [Option.some.injEq, Reg.local.injEq]
        exact Fin.ext hv
      · have hv : (skipAt s j).val = j.val + 1 := skipAt_val_ge hj
        have hlt : ¬ (skipAt s j).val < s.val := by rw [hv]; omega
        have hv' : (skipAt s j).val - 1 = j.val := by rw [hv]; omega
        refine (regPopAt_local_gt (s := s) (i := skipAt s j) hlt hne).trans ?_
        simp only [Option.some.injEq, Reg.local.injEq]
        exact Fin.ext hv'

theorem regPopAt_zero {d : Nat} (r : Reg (d + 1)) :
    regPopAt (0 : Fin (d + 1)) r = Reg.strengthen r := by
  cases r with
  | topReg => rfl
  | «local» i =>
      cases i using Fin.cases with
      | zero => exact regPopAt_local_eq (s := 0) rfl
      | succ j =>
          show regPopAt (0 : Fin (d + 1)) (Reg.local (Fin.succ j)) = some (Reg.local j)
          refine (regPopAt_local_gt (s := 0) (i := Fin.succ j) (by simp) (by simp)).trans ?_
          simp only [Option.some.injEq, Reg.local.injEq]
          exact Fin.ext (by simp)


def tyPopAt {tv d : Nat} (s : Fin (d + 1)) : Ty tv (d + 1) → Option (Ty tv d)
  | .var i => some (.var i)
  | .unit => some .unit
  | .bot => some .bot
  | .prod a b => do return .prod (← tyPopAt s a) (← tyPopAt s b)
  | .sum a b => do return .sum (← tyPopAt s a) (← tyPopAt s b)
  | .mu body => do return .mu (← tyPopAt s body)
  | .arrow r m a b => do return .arrow (← regPopAt s r) m (← tyPopAt s a) (← tyPopAt s b)
  | .forallTy k body => do return .forallTy k (← tyPopAt s body)
  | .forallReg r m bd body => do return .forallReg (← regPopAt s r) m (← regPopAt s bd) (← tyPopAt s body)
  | .forallMod m1 m2 a => do return .forallMod m1 m2 (← tyPopAt s a)
  | .forallSig sg a => do return .forallSig sg (← tyPopAt s a)
  | .algPass r m sg aid => do return .algPass (← regPopAt s r) m sg aid
  | .algAct r m g b aid => do return .algAct (← regPopAt s r) m g (← tyPopAt s b) aid
  | .dyn sg b => do return .dyn sg (← tyPopAt s b)
  | .ref r m a => do return .ref (← regPopAt s r) m (← tyPopAt s a)
  | .contP r m g q => do return .contP (← regPopAt s r) m g q
  | .contD r m g q b => do return .contD (← regPopAt s r) m g q (← tyPopAt s b)

theorem tyPopAt_ren : ∀ {tv d : Nat} (s : Fin (d + 1)) (a : Ty tv d),
    tyPopAt s (a.renR (skipAt s)) = some a
  | _, _, s, .var i => by simp only [Ty.renR, tyPopAt]
  | _, _, s, .unit => by simp only [Ty.renR, tyPopAt]
  | _, _, s, .bot => by simp only [Ty.renR, tyPopAt]
  | _, _, s, .prod a b => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s a, tyPopAt_ren s b] <;> rfl
  | _, _, s, .sum a b => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s a, tyPopAt_ren s b] <;> rfl
  | _, _, s, .mu body => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s body] <;> rfl
  | _, _, s, .arrow r m a b => by
      simp only [Ty.renR, tyPopAt, tyPopAt_ren s a, tyPopAt_ren s b, regPopAt_ren] <;> rfl
  | _, _, s, .forallTy k body => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s body] <;> rfl
  | _, _, s, .forallReg r m bd body => by
      simp only [Ty.renR, tyPopAt, tyPopAt_ren s body, regPopAt_ren] <;> rfl
  | _, _, s, .forallMod m1 m2 a => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s a] <;> rfl
  | _, _, s, .forallSig sg a => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s a] <;> rfl
  | _, _, s, .algPass r m sg aid => by simp only [Ty.renR, tyPopAt, regPopAt_ren] <;> rfl
  | _, _, s, .algAct r m g b aid => by
      simp only [Ty.renR, tyPopAt, tyPopAt_ren s b, regPopAt_ren] <;> rfl
  | _, _, s, .dyn sg b => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s b] <;> rfl
  | _, _, s, .ref r m a => by simp only [Ty.renR, tyPopAt, tyPopAt_ren s a, regPopAt_ren] <;> rfl
  | _, _, s, .contP r m g q => by simp only [Ty.renR, tyPopAt, regPopAt_ren] <;> rfl
  | _, _, s, .contD r m g q b => by
      simp only [Ty.renR, tyPopAt, tyPopAt_ren s b, regPopAt_ren] <;> rfl

theorem tyPopAt_zero : ∀ {tv d : Nat} (a : Ty tv (d + 1)),
    tyPopAt (0 : Fin (d + 1)) a = Ty.strengthen a
  | _, _, .var i => by simp only [tyPopAt, Ty.strengthen]
  | _, _, .unit => by simp only [tyPopAt, Ty.strengthen]
  | _, _, .bot => by simp only [tyPopAt, Ty.strengthen]
  | _, _, .prod a b => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a, tyPopAt_zero b]
  | _, _, .sum a b => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a, tyPopAt_zero b]
  | _, _, .mu body => by simp only [tyPopAt, Ty.strengthen, tyPopAt_zero body]
  | _, _, .arrow r m a b => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a, tyPopAt_zero b, regPopAt_zero]
  | _, _, .forallTy k body => by simp only [tyPopAt, Ty.strengthen, tyPopAt_zero body]
  | _, _, .forallReg r m bd body => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero body, regPopAt_zero]
  | _, _, .forallMod m1 m2 a => by simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a]
  | _, _, .forallSig sg a => by simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a]
  | _, _, .algPass r m sg aid => by simp only [tyPopAt, Ty.strengthen, regPopAt_zero]
  | _, _, .algAct r m g b aid => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero b, regPopAt_zero]
  | _, _, .dyn sg b => by simp only [tyPopAt, Ty.strengthen, tyPopAt_zero b]
  | _, _, .ref r m a => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero a, regPopAt_zero]
  | _, _, .contP r m g q => by simp only [tyPopAt, Ty.strengthen, regPopAt_zero]
  | _, _, .contD r m g q b => by
      simp only [tyPopAt, Ty.strengthen, tyPopAt_zero b, regPopAt_zero]

def loanPopAt {d : Nat} (s : Fin (d + 1)) (l : Loan (d + 1)) : Option (Loan d) :=
  (regPopAt s l.reg).map (fun r => ⟨r, l.kind⟩)

theorem loanPopAt_ren {d : Nat} (s : Fin (d + 1)) (l : Loan d) :
    loanPopAt s (l.renR (skipAt s)) = some l := by
  obtain ⟨r, k⟩ := l
  show (regPopAt s (Reg.ren (skipAt s) r)).map (fun r' => (⟨r', k⟩ : Loan d)) = some ⟨r, k⟩
  rw [regPopAt_ren]
  rfl

theorem loanPopAt_zero {d : Nat} (l : Loan (d + 1)) :
    loanPopAt (0 : Fin (d + 1)) l = Loan.strengthen l := by
  obtain ⟨r, k⟩ := l
  show (regPopAt (0 : Fin (d + 1)) r).map (fun r' => (⟨r', k⟩ : Loan d)) =
    (Reg.strengthen r).map (fun r' => (⟨r', k⟩ : Loan d))
  rw [regPopAt_zero]

def entryPopAt {tv d : Nat} (s : Fin (d + 1)) (b : CtxEntry tv (d + 1)) : CtxEntry tv d :=
  ⟨(tyPopAt s b.ty).getD .unit, b.mod, b.loans.filterMap (loanPopAt s)⟩

def Ctx.popAt {tv d : Nat} (s : Fin (d + 1)) : Ctx tv (d + 1) n → Ctx tv d n
  | .empty => .empty
  | .extend b Γ => .extend (entryPopAt s b) (Ctx.popAt s Γ)

theorem ctxPopAt_get {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 1) n) (x : Fin n) :
    (Ctx.popAt s Γ).get x = entryPopAt s (Γ.get x) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ j => exact ih j

theorem ctxPopAt_extend {tv d n : Nat} (s : Fin (d + 1)) (b : CtxEntry tv (d + 1))
    (Γ : Ctx tv (d + 1) n) :
    Ctx.popAt s (Ctx.extend b Γ) = Ctx.extend (entryPopAt s b) (Ctx.popAt s Γ) := rfl

theorem entryPopAt_zero {tv d : Nat} (b : CtxEntry tv (d + 1)) :
    entryPopAt (0 : Fin (d + 1)) b = entryPop b := by
  have h1 : (tyPopAt (0 : Fin (d + 1)) b.ty).getD .unit = b.ty.strengthen.getD .unit := by
    rw [tyPopAt_zero]
  have h2 : b.loans.filterMap (loanPopAt (0 : Fin (d + 1))) =
      b.loans.filterMap Loan.strengthen := by
    congr 1
    funext l
    exact loanPopAt_zero l
  simp only [entryPopAt, entryPop, h1, h2]

theorem ctxPopAt_zero {tv d n : Nat} (Γ : Ctx tv (d + 1) n) :
    Ctx.popAt (0 : Fin (d + 1)) Γ = Ctx.popLocal Γ := by
  apply Ctx.ext
  intro x
  rw [ctxPopAt_get, ctx_popLocal_get, entryPopAt_zero]

theorem popAt_setMod {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 1) n) (x : Fin n)
    (m : Modality) :
    Ctx.popAt s (Ctx.setMod Γ x m) = Ctx.setMod (Ctx.popAt s Γ) x m := by
  apply Ctx.ext
  intro z
  by_cases hzx : z = x
  · subst hzx
    rw [ctxPopAt_get, ctx_setMod_get_self, ctx_setMod_get_self, ctxPopAt_get]
    simp only [entryPopAt]
  · rw [ctxPopAt_get, ctx_setMod_get_ne _ Γ (x := x) (y := z) (fun hc => hzx hc.symm) m,
      ctx_setMod_get_ne _ (Ctx.popAt s Γ) (x := x) (y := z) (fun hc => hzx hc.symm) m,
      ctxPopAt_get]

theorem popAt_addLoan_some {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 1) n)
    (x : Fin n) (l : Loan (d + 1)) (l' : Loan d) (h : loanPopAt s l = some l') :
    Ctx.popAt s (Ctx.addLoan Γ x l) = Ctx.addLoan (Ctx.popAt s Γ) x l' := by
  apply Ctx.ext
  intro z
  by_cases hzx : z = x
  · subst hzx
    rw [ctxPopAt_get, ctx_addLoan_get_self, ctx_addLoan_get_self, ctxPopAt_get]
    simp only [entryPopAt, List.filterMap_cons, h]
  · rw [ctxPopAt_get, ctx_addLoan_get_ne _ Γ (x := x) (y := z) (fun hc => hzx hc.symm) l,
      ctx_addLoan_get_ne _ (Ctx.popAt s Γ) (x := x) (y := z) (fun hc => hzx hc.symm) l',
      ctxPopAt_get]

theorem popAt_addLoan_none {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 1) n)
    (x : Fin n) (l : Loan (d + 1)) (h : loanPopAt s l = none) :
    Ctx.popAt s (Ctx.addLoan Γ x l) = Ctx.popAt s Γ := by
  apply Ctx.ext
  intro z
  by_cases hzx : z = x
  · subst hzx
    rw [ctxPopAt_get, ctx_addLoan_get_self, ctxPopAt_get]
    simp only [entryPopAt, List.filterMap_cons, h]
  · rw [ctxPopAt_get, ctx_addLoan_get_ne _ Γ (x := x) (y := z) (fun hc => hzx hc.symm) l,
      ctxPopAt_get]

/-- `regPopAt s.succ` commutes with the lexical region shift (`Reg.shift`). -/
theorem regPopAt_shift {d : Nat} (s : Fin (d + 1)) (r : Reg (d + 1)) :
    regPopAt (Fin.succ s) (Reg.shift r) = (regPopAt s r).map Reg.shift := by
  cases r with
  | topReg => rfl
  | «local» j =>
      show regPopAt (Fin.succ s) (Reg.local (Fin.succ j)) =
        (regPopAt s (Reg.local j)).map Reg.shift
      by_cases hj : j.val < s.val
      · have hlt : (Fin.succ j).val < (Fin.succ s).val := by
          simp only [Fin.val_succ]; omega
        rw [regPopAt_local_lt (s := Fin.succ s) (i := Fin.succ j) hlt,
          regPopAt_local_lt (s := s) (i := j) hj]
        refine congrArg some (congrArg Reg.local (Fin.ext ?_)) 
        simp only [Fin.val_succ]
      · by_cases hje : j.val = s.val
        · have hne : (Fin.succ j).val = (Fin.succ s).val := by
            simp only [Fin.val_succ]; omega
          rw [regPopAt_local_eq (s := Fin.succ s) (i := Fin.succ j) hne,
            regPopAt_local_eq (s := s) (i := j) hje]
          rfl
        · have hge : ¬ (Fin.succ j).val < (Fin.succ s).val := by
            simp only [Fin.val_succ]; omega
          have hne : ¬ (Fin.succ j).val = (Fin.succ s).val := by
            simp only [Fin.val_succ]; omega
          rw [regPopAt_local_gt (s := Fin.succ s) (i := Fin.succ j) hge hne,
            regPopAt_local_gt (s := s) (i := j) hj hje]
          refine congrArg some (congrArg Reg.local (Fin.ext ?_))
          simp only [Fin.val_succ]
          omega

theorem loanPopAt_shiftR {d : Nat} (s : Fin (d + 1)) (l : Loan (d + 1)) :
    loanPopAt (Fin.succ s) (Loan.shiftR l) = (loanPopAt s l).map Loan.shiftR := by
  obtain ⟨r, k⟩ := l
  show (regPopAt (Fin.succ s) (Reg.shift r)).map (fun r' => (⟨r', k⟩ : Loan (d + 1))) =
    ((regPopAt s r).map (fun r' => (⟨r', k⟩ : Loan d))).map Loan.shiftR
  rw [regPopAt_shift]
  cases regPopAt s r with
  | none => rfl
  | some r' => rfl


theorem loanPopAt_kind {d : Nat} (s : Fin (d + 1)) (l : Loan (d + 1)) {l' : Loan d}
    (h : loanPopAt s l = some l') : l'.kind = l.kind := by
  obtain ⟨r, k⟩ := l
  obtain ⟨r', k'⟩ := l'
  change (regPopAt s r).map (fun r0 => (⟨r0, k⟩ : Loan d)) = some ⟨r', k'⟩ at h
  cases hreg : regPopAt s r with
  | none => rw [hreg] at h; exact absurd h (by simp)
  | some r0 =>
      rw [hreg] at h
      injection h with h1
      injection h1 with _ hk
      exact hk.symm

theorem canBorrow_loanPopAt {d : Nat} (s : Fin (d + 1)) (bk : BorrowKind) (m : Modality)
    {ls : List (Loan (d + 1))} (h : canBorrow bk m ls = true) :
    canBorrow bk m (ls.filterMap (loanPopAt s)) = true := by
  unfold canBorrow at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases bk with
  | excl =>
      cases ls with
      | nil => rfl
      | cons a as => simp at h2
  | shared =>
      induction ls with
      | nil => rfl
      | cons a as ih =>
          rw [List.all_cons] at h2
          simp only [Bool.and_eq_true] at h2
          obtain ⟨ha, has⟩ := h2
          cases hp : loanPopAt s a with
          | none =>
              simp only [List.filterMap_cons, hp]
              exact ih has
          | some b =>
              rw [List.filterMap_cons, hp]
              simp only [List.all_cons, Bool.and_eq_true]
              refine ⟨?_, ih has⟩
              rw [loanPopAt_kind s a hp]
              exact ha

/-! ### Strengthening base layer (`typing_val_popLocal` groundwork)

`kinding_skipAt` reflects kinding backwards along `skipAt`; `regPopAt` / `tyPopAt` reflect
`Reg.le` and `Ty.wfAt`; the two-slot pop laws (`*PopAt_succ_comm`) show that popping the
`skipAt`-slot commutes with exiting region `0`; hence `Ctx.popAt s` commutes with `Ctx.popLocal`
and `ClosureCtx` is stable under `Ctx.popAt`. -/

/-- A `.var` type is `.type`-kinded only if its `Δ`-entry is. -/
theorem kinding_var_type {tv d : Nat} {Δ : TyEnv tv} {i : Fin tv} {k : Kind}
    (hk : Kind.type = k) (h : Kinding Δ (Ty.var i : Ty tv d) k) : Δ.tyKinds i = .type := by
  cases h with
  | «var» => exact hk.symm
  | sub h2 => cases hk

/-- `Kinding` of a type variable is insensitive to the lexical region depth. -/
theorem kinding_var_irrel {tv d d' : Nat} {Δ : TyEnv tv} {i : Fin tv} {κ : Kind}
    (h : Kinding Δ (Ty.var i : Ty tv d) κ) : Kinding Δ (Ty.var i : Ty tv d') κ := by
  cases h with
  | «var» => exact Kinding.var
  | sub h1 =>
      have hv := kinding_var_type rfl h1
      refine Kinding.sub ?_
      rw [← hv]
      exact Kinding.var

/-- Kinding reflects backwards along the region injection `skipAt`. -/
theorem kinding_skipAt : ∀ {tv d : Nat} (a : Ty tv d) (s : Fin (d + 1)) {Δ : TyEnv tv}
    {κ : Kind}, Kinding Δ (a.renR (skipAt s)) κ → Kinding Δ a κ := by
  intro tv d a
  induction a with
  | «var» i => intro s Δ κ h; exact kinding_var_irrel h
  | unit =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with | unit => exact Kinding.sub Kinding.unit
      | unit => exact Kinding.unit
  | bot =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with | bot => exact Kinding.sub Kinding.bot
      | bot => exact Kinding.bot
  | prod a b iha ihb =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | prod h1 h2 => exact Kinding.sub (Kinding.prod (iha s h1) (ihb s h2))
      | prod h1 h2 => exact Kinding.prod (iha s h1) (ihb s h2)
  | sum a b iha ihb =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | sum h1 h2 => exact Kinding.sub (Kinding.sum (iha s h1) (ihb s h2))
      | sum h1 h2 => exact Kinding.sum (iha s h1) (ihb s h2)
  | mu body ih =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with | mu h1 => exact Kinding.sub (Kinding.mu (ih s h1))
      | mu h1 => exact Kinding.mu (ih s h1)
  | arrow r m a b iha ihb =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | arrow h1 h2 => exact Kinding.sub (Kinding.arrow (iha s h1) (ihb s h2))
      | arrow h1 h2 => exact Kinding.arrow (iha s h1) (ihb s h2)
  | forallTy k body ih =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | forallTy h1 => exact Kinding.sub (Kinding.forallTy (ih s h1))
      | forallTy h1 => exact Kinding.forallTy (ih s h1)
  | forallReg r m bd a iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | forallReg h1 => exact Kinding.sub (Kinding.forallReg (iha s h1))
      | forallReg h1 => exact Kinding.forallReg (iha s h1)
  | forallMod m1 m2 a iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | forallMod h1 => exact Kinding.sub (Kinding.forallMod (iha s h1))
      | forallMod h1 => exact Kinding.forallMod (iha s h1)
  | forallSig sg a iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | forallSig h1 => exact Kinding.sub (Kinding.forallSig (iha s h1))
      | forallSig h1 => exact Kinding.forallSig (iha s h1)
  | algPass r m sg aid =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with | algPass => exact Kinding.sub Kinding.algPass
      | algPass => exact Kinding.algPass
  | algAct r m g b aid iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | algAct h1 => exact Kinding.sub (Kinding.algAct (iha s h1))
      | algAct h1 => exact Kinding.algAct (iha s h1)
  | dyn sg b iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1
      | dyn h1 => exact Kinding.dyn (iha s h1)
  | ref r m a iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | ref h1 => exact Kinding.sub (Kinding.ref (iha s h1))
      | ref h1 => exact Kinding.ref (iha s h1)
  | contP r m g q =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with | contP => exact Kinding.sub Kinding.contP
      | contP => exact Kinding.contP
  | contD r m g q b iha =>
      intro s Δ κ h
      cases h with
      | sub h1 => cases h1 with
        | contD h1 => exact Kinding.sub (Kinding.contD (iha s h1))
      | contD h1 => exact Kinding.contD (iha s h1)

/-- `regPopAt` reflects `Reg.le` (`r ≤_F r0` pulls back from `renR r`). -/
theorem regPopAt_le {d : Nat} {s : Fin (d + 1)} {r0 : Reg (d + 1)} {r0' : Reg d}
    (hp : regPopAt s r0 = some r0') {r : Reg d}
    (h : Reg.le (Reg.ren (skipAt s) r) r0 = true) : Reg.le r r0' = true := by
  cases r with
  | topReg =>
      cases r0 with
      | topReg =>
          have hp0 : regPopAt s Reg.topReg = some Reg.topReg := rfl
          rw [hp0] at hp
          have hr : r0' = Reg.topReg := (Option.some.inj hp).symm
          rw [hr]
          rfl
      | «local» j =>
          simp only [Reg.ren, Reg.le] at h
          exact Bool.noConfusion h
  | «local» i =>
      cases r0 with
      | topReg =>
          have hp0 : regPopAt s Reg.topReg = some Reg.topReg := rfl
          rw [hp0] at hp
          have hr : r0' = Reg.topReg := (Option.some.inj hp).symm
          rw [hr]
          rfl
      | «local» j =>
          have hle : (skipAt s i).val ≤ j.val := by
            simp only [Reg.ren, Reg.le] at h
            exact of_decide_eq_true h
          by_cases hj : j.val < s.val
          · have hp1 : regPopAt s (Reg.local j) = some (Reg.local ⟨j.val, by omega⟩) :=
              regPopAt_local_lt hj
            rw [hp1] at hp
            have hr : r0' = Reg.local ⟨j.val, by omega⟩ := (Option.some.inj hp).symm
            rw [hr]
            simp only [Reg.le]
            rw [skipAt_val] at hle
            exact decide_eq_true (by split at hle <;> omega)
          · by_cases hje : j.val = s.val
            · rw [regPopAt_local_eq (s := s) (i := j) hje] at hp
              exact absurd hp (by simp)
            · have hp1 : regPopAt s (Reg.local j) = some (Reg.local ⟨j.val - 1, by omega⟩) :=
                regPopAt_local_gt (s := s) (i := j) hj hje
              rw [hp1] at hp
              have hr : r0' = Reg.local ⟨j.val - 1, by omega⟩ := (Option.some.inj hp).symm
              rw [hr]
              simp only [Reg.le]
              rw [skipAt_val] at hle
              exact decide_eq_true (by split at hle <;> omega)

/-- `tyPopAt` reflects `Ty.wfAt` (the junk branch `.unit` is `wfAt`-true). -/
theorem tyPopAt_wfAt : ∀ {tv d : Nat} (s : Fin (d + 1)) (T : Ty tv (d + 1)) (r : Reg d),
    T.wfAt (Reg.ren (skipAt s) r) = true → ((tyPopAt s T).getD .unit).wfAt r = true
  | _, _, s, .var i, r, _ => by simp only [tyPopAt, Option.getD_some, Ty.wfAt]
  | _, _, s, .unit, r, _ => by simp only [tyPopAt, Option.getD_some, Ty.wfAt]
  | _, _, s, .bot, r, _ => by simp only [tyPopAt, Option.getD_some, Ty.wfAt]
  | _, _, s, .prod a b, r, h => by
      have iha := tyPopAt_wfAt s a r
      have ihb := tyPopAt_wfAt s b r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      simp only [tyPopAt]
      cases hpa : tyPopAt s a with
      | none => rfl
      | some a' =>
          cases hpb : tyPopAt s b with
          | none => rfl
          | some b' =>
              rw [hpa] at iha
              rw [hpb] at ihb
              show (Ty.prod a' b').wfAt r = true
              simp only [Ty.wfAt, Bool.and_eq_true]
              exact ⟨iha ha, ihb hb⟩
  | _, _, s, .sum a b, r, h => by
      have iha := tyPopAt_wfAt s a r
      have ihb := tyPopAt_wfAt s b r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      simp only [tyPopAt]
      cases hpa : tyPopAt s a with
      | none => rfl
      | some a' =>
          cases hpb : tyPopAt s b with
          | none => rfl
          | some b' =>
              rw [hpa] at iha
              rw [hpb] at ihb
              show (Ty.sum a' b').wfAt r = true
              simp only [Ty.wfAt, Bool.and_eq_true]
              exact ⟨iha ha, ihb hb⟩
  | _, _, s, .mu body, r, h => by
      have ih := tyPopAt_wfAt s body r
      simp only [tyPopAt]
      cases hp : tyPopAt s body with
      | none => rfl
      | some b' =>
          rw [hp] at ih
          show (Ty.mu b').wfAt r = true
          exact ih h
  | _, _, s, .arrow r0 m a b, r, h => by
      have iha := tyPopAt_wfAt s a r
      have ihb := tyPopAt_wfAt s b r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨⟨hr, ha⟩, hb⟩ := h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          cases hpa : tyPopAt s a with
          | none => rfl
          | some a' =>
              cases hpb : tyPopAt s b with
              | none => rfl
              | some b' =>
                  rw [hpa] at iha
                  rw [hpb] at ihb
                  show (Ty.arrow r0' m a' b').wfAt r = true
                  simp only [Ty.wfAt, Bool.and_eq_true]
                  exact ⟨⟨regPopAt_le hpr hr, iha ha⟩, ihb hb⟩
  | _, _, s, .forallTy k body, r, h => by
      have ih := tyPopAt_wfAt s body r
      simp only [tyPopAt]
      cases hp : tyPopAt s body with
      | none => rfl
      | some b' =>
          rw [hp] at ih
          show (Ty.forallTy k b').wfAt r = true
          exact ih h
  | _, _, s, .forallReg r0 m bd a, r, h => by
      have iha := tyPopAt_wfAt s a r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨⟨hr, hbd⟩, ha⟩ := h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          cases hpb : regPopAt s bd with
          | none => rfl
          | some bd' =>
              cases hpa : tyPopAt s a with
              | none => rfl
              | some a' =>
                  rw [hpa] at iha
                  show (Ty.forallReg r0' m bd' a').wfAt r = true
                  simp only [Ty.wfAt, Bool.and_eq_true]
                  exact ⟨⟨regPopAt_le hpr hr, regPopAt_le hpb hbd⟩, iha ha⟩
  | _, _, s, .forallMod m1 m2 a, r, h => by
      have iha := tyPopAt_wfAt s a r
      simp only [tyPopAt]
      cases hpa : tyPopAt s a with
      | none => rfl
      | some a' =>
          rw [hpa] at iha
          show (Ty.forallMod m1 m2 a').wfAt r = true
          exact iha h
  | _, _, s, .forallSig sg a, r, h => by
      have iha := tyPopAt_wfAt s a r
      simp only [tyPopAt]
      cases hpa : tyPopAt s a with
      | none => rfl
      | some a' =>
          rw [hpa] at iha
          show (Ty.forallSig sg a').wfAt r = true
          exact iha h
  | _, _, s, .algPass r0 m sg aid, r, h => by
      simp only [Ty.wfAt] at h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          show (Ty.algPass r0' m sg aid).wfAt r = true
          exact regPopAt_le hpr h
  | _, _, s, .algAct r0 m g b aid, r, h => by
      have ihb := tyPopAt_wfAt s b r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨hr, hb⟩ := h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          cases hpb : tyPopAt s b with
          | none => rfl
          | some b' =>
              rw [hpb] at ihb
              show (Ty.algAct r0' m g b' aid).wfAt r = true
              simp only [Ty.wfAt, Bool.and_eq_true]
              exact ⟨regPopAt_le hpr hr, ihb hb⟩
  | _, _, s, .dyn sg b, r, h => by
      have ihb := tyPopAt_wfAt s b r
      simp only [tyPopAt]
      cases hpb : tyPopAt s b with
      | none => rfl
      | some b' =>
          rw [hpb] at ihb
          show (Ty.dyn sg b').wfAt r = true
          exact ihb h
  | _, _, s, .ref r0 m a, r, h => by
      have iha := tyPopAt_wfAt s a r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨hr, ha⟩ := h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          cases hpa : tyPopAt s a with
          | none => rfl
          | some a' =>
              rw [hpa] at iha
              show (Ty.ref r0' m a').wfAt r = true
              simp only [Ty.wfAt, Bool.and_eq_true]
              exact ⟨regPopAt_le hpr hr, iha ha⟩
  | _, _, s, .contP r0 m g q, r, h => by
      simp only [Ty.wfAt] at h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          show (Ty.contP r0' m g q).wfAt r = true
          exact regPopAt_le hpr h
  | _, _, s, .contD r0 m g q b, r, h => by
      have ihb := tyPopAt_wfAt s b r
      simp only [Ty.wfAt, Bool.and_eq_true] at h
      obtain ⟨hr, hb⟩ := h
      simp only [tyPopAt]
      cases hpr : regPopAt s r0 with
      | none => rfl
      | some r0' =>
          cases hpb : tyPopAt s b with
          | none => rfl
          | some b' =>
              rw [hpb] at ihb
              show (Ty.contD r0' m g q b').wfAt r = true
              simp only [Ty.wfAt, Bool.and_eq_true]
              exact ⟨regPopAt_le hpr hr, ihb hb⟩

/-- `List.filterMap` composition law (`Option.bind` fusion). -/
theorem filterMap_filterMap {al be ga : Type} (f : al → Option be) (g : be → Option ga)
    (ls : List al) :
    (ls.filterMap f).filterMap g = ls.filterMap (fun l => (f l).bind g) := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
      cases hf : f a with
      | none =>
          simp only [List.filterMap_cons, hf, Option.bind_none]
          exact ih
      | some b =>
          cases hg : g b with
          | none =>
              simp only [List.filterMap_cons, hf, hg, Option.bind_some]
              exact ih
          | some c =>
              simp only [List.filterMap_cons, hf, hg, Option.bind_some]
              rw [ih]

/-- `getD` junk fallback commutes with `bind` when `f` fixes the junk value. -/
theorem Option.getD_bind {al be : Type} (o : Option al) (f : al → Option be) (u : al) (v : be)
    (hu : f u = some v) : (f (o.getD u)).getD v = (o.bind f).getD v := by
  cases o with
  | none => simp only [Option.getD_none, hu, Option.bind_none, Option.getD_some]
  | some a => rfl

/-- `Option.map` then `bind` is `bind` of the composite. -/
theorem Option.map_bind {al be ga : Type} (o : Option al) (g : al → be) (F : be → Option ga) :
    (o.map g).bind F = o.bind (fun x => F (g x)) := by
  cases o with
  | none => rfl
  | some a => rfl

/-- `regPopAt` is a section of `Reg.ren (skipAt s)`. -/
theorem regPopAt_ren_cancel {d : Nat} {s : Fin (d + 1)} {r : Reg (d + 1)} {r' : Reg d}
    (h : regPopAt s r = some r') : Reg.ren (skipAt s) r' = r := by
  cases r with
  | topReg =>
      have hp : regPopAt s Reg.topReg = some Reg.topReg := rfl
      rw [hp] at h
      have hr : r' = Reg.topReg := (Option.some.inj h).symm
      rw [hr]
      rfl
  | «local» i =>
      by_cases hi : i.val < s.val
      · have hp : regPopAt s (Reg.local i) = some (Reg.local ⟨i.val, by omega⟩) :=
          regPopAt_local_lt hi
        rw [hp] at h
        have hr : r' = Reg.local ⟨i.val, by omega⟩ := (Option.some.inj h).symm
        rw [hr]
        refine congrArg Reg.local (Fin.ext ?_)
        show (skipAt s ⟨i.val, by omega⟩).val = i.val
        rw [skipAt_val_lt (by simpa using hi)]
      · by_cases hie : i.val = s.val
        · rw [regPopAt_local_eq (s := s) (i := i) hie] at h
          exact absurd h (by simp)
        · have hp : regPopAt s (Reg.local i) = some (Reg.local ⟨i.val - 1, by omega⟩) :=
            regPopAt_local_gt (s := s) (i := i) hi hie
          rw [hp] at h
          have hr : r' = Reg.local ⟨i.val - 1, by omega⟩ := (Option.some.inj h).symm
          rw [hr]
          refine congrArg Reg.local (Fin.ext ?_)
          show (skipAt s ⟨i.val - 1, by omega⟩).val = i.val
          have hk : (⟨i.val - 1, by omega⟩ : Fin d).val = i.val - 1 := rfl
          rw [skipAt_val_ge (by rw [hk]; omega)]
          show (⟨i.val - 1, by omega⟩ : Fin d).val + 1 = i.val
          rw [hk]; omega

/-- Do-notation `bind` is `Option.bind`. -/
theorem bind_to {al be : Type} (o : Option al) (f : al → Option be) :
    (do let x ← o; f x) = o.bind f := rfl

/-- `bind` then `map` pushes the `map` inside. -/
theorem Option.bind_map' {al be ga : Type} (o : Option al) (f : al → Option be) (g : be → ga) :
    (o.bind f).map g = o.bind (fun x => (f x).map g) := by
  cases o with
  | none => rfl
  | some a => rfl

/-- Interchange for two independent `Option` effects. -/
theorem Option.bind2_comm {a1 a2 b1 b2 g : Type} (o1 : Option a1) (o2 : Option a2)
    (A : a1 → Option b1) (B : a2 → Option b2) (G : b1 → b2 → Option g) :
    (o1.bind fun a => o2.bind fun b => (A a).bind fun a' => (B b).bind fun b' => G a' b') =
      (o1.bind A).bind fun a' => (o2.bind B).bind fun b' => G a' b' := by
  cases o1 with
  | none => rfl
  | some a =>
      simp only [Option.bind_some]
      cases hA : A a with
      | none =>
          cases o2 with
          | none => rfl
          | some b => simp only [Option.bind_some]
      | some a' =>
          cases o2 with
          | none => rfl
          | some b => simp only [Option.bind_some]

/-- Interchange for three independent `Option` effects. -/
theorem Option.bind3_comm {a1 a2 a3 b1 b2 b3 g : Type} (o1 : Option a1) (o2 : Option a2)
    (o3 : Option a3) (A : a1 → Option b1) (B : a2 → Option b2) (C : a3 → Option b3)
    (G : b1 → b2 → b3 → Option g) :
    (o1.bind fun a => o2.bind fun b => o3.bind fun c =>
        (A a).bind fun a' => (B b).bind fun b' => (C c).bind fun c' => G a' b' c') =
      (o1.bind A).bind fun a' => (o2.bind B).bind fun b' => (o3.bind C).bind fun c' =>
        G a' b' c' := by
  cases o1 with
  | none => rfl
  | some a =>
      simp only [Option.bind_some]
      cases hA : A a with
      | none =>
          cases o2 with
          | none => rfl
          | some b =>
              cases o3 with
              | none => rfl
              | some c => simp only [Option.bind_some]
      | some a' =>
          cases o2 with
          | none => rfl
          | some b =>
              simp only [Option.bind_some]
              cases hB : B b with
              | none =>
                  cases o3 with
                  | none => rfl
                  | some c => simp only [Option.bind_some]
              | some b' =>
                  cases o3 with
                  | none => rfl
                  | some c => simp only [Option.bind_some]

/-- Popping slot `s.succ` then slot `0` = popping slot `0` then slot `s` (regions). -/
theorem regPopAt_succ_comm {d : Nat} (s : Fin (d + 1)) (r : Reg (d + 2)) :
    (regPopAt (Fin.succ s) r).bind (regPopAt (0 : Fin (d + 1))) =
      (regPopAt (0 : Fin (d + 2)) r).bind (regPopAt s) := by
  cases r with
  | topReg => rfl
  | «local» i =>
      cases i using Fin.cases with
      | zero =>
          have hp : regPopAt (Fin.succ s) (Reg.local (0 : Fin (d + 2))) =
              some (Reg.local (0 : Fin (d + 1))) := by
            have hlt : (0 : Fin (d + 2)).val < (Fin.succ s).val := by
              simp only [Fin.val_succ, Fin.val_zero]; omega
            refine (regPopAt_local_lt (s := Fin.succ s) (i := (0 : Fin (d + 2))) hlt).trans ?_
            simp only [Option.some.injEq, Reg.local.injEq]
            exact Fin.ext (by simp)
          have hz : regPopAt (0 : Fin (d + 2)) (Reg.local (0 : Fin (d + 2))) = none :=
            regPopAt_local_eq (s := 0) rfl
          rw [hp, Option.bind_some, regPopAt_local_eq (s := (0 : Fin (d + 1))) (i := (0 : Fin (d + 1))) rfl, hz]
          rfl
      | succ j =>
          by_cases hj : j.val < s.val
          · have hp : regPopAt (Fin.succ s) (Reg.local (Fin.succ j)) =
                some (Reg.local (Fin.succ (⟨j.val, by omega⟩ : Fin d))) := by
              have hlt : (Fin.succ j).val < (Fin.succ s).val := by
                simp only [Fin.val_succ]; omega
              refine (regPopAt_local_lt (s := Fin.succ s) (i := Fin.succ j) hlt).trans ?_
              simp only [Option.some.injEq, Reg.local.injEq]
              exact Fin.ext rfl
            have h0 : regPopAt (0 : Fin (d + 2)) (Reg.local (Fin.succ j)) =
                some (Reg.local j) := by
              refine (regPopAt_local_gt (s := (0 : Fin (d + 2))) (i := Fin.succ j) (by simp)
                (by simp)).trans ?_
              simp only [Option.some.injEq, Reg.local.injEq]
              exact Fin.ext (by simp)
            have hp2 : regPopAt (0 : Fin (d + 1)) (Reg.local (Fin.succ (⟨j.val, by omega⟩ : Fin d))) =
                some (Reg.local (⟨j.val, by omega⟩ : Fin d)) := by
              refine (regPopAt_local_gt (s := (0 : Fin (d + 1)))
                (i := Fin.succ (⟨j.val, by omega⟩ : Fin d)) (by simp) (by simp)).trans ?_
              simp only [Option.some.injEq, Reg.local.injEq]
              exact Fin.ext (by simp)
            have hp3 : regPopAt s (Reg.local j) = some (Reg.local (⟨j.val, by omega⟩ : Fin d)) := by
              refine (regPopAt_local_lt (s := s) (i := j) hj).trans ?_
              rfl
            rw [hp, Option.bind_some, hp2, h0, Option.bind_some, hp3]
          · by_cases hje : j.val = s.val
            · have hne : (Fin.succ j).val = (Fin.succ s).val := by
                simp only [Fin.val_succ]; omega
              have hp : regPopAt (Fin.succ s) (Reg.local (Fin.succ j)) = none :=
                regPopAt_local_eq (s := Fin.succ s) (i := Fin.succ j) hne
              have h0 : regPopAt (0 : Fin (d + 2)) (Reg.local (Fin.succ j)) = some (Reg.local j) := by
                refine (regPopAt_local_gt (s := (0 : Fin (d + 2))) (i := Fin.succ j) (by simp)
                  (by simp)).trans ?_
                simp only [Option.some.injEq, Reg.local.injEq]
                exact Fin.ext (by simp)
              have hp3 : regPopAt s (Reg.local j) = none :=
                regPopAt_local_eq (s := s) (i := j) hje
              rw [hp, h0, Option.bind_some, hp3]
              rfl
            · have hp : regPopAt (Fin.succ s) (Reg.local (Fin.succ j)) =
                  some (Reg.local (Fin.succ (⟨j.val - 1, by omega⟩ : Fin d))) := by
                have hge : ¬ (Fin.succ j).val < (Fin.succ s).val := by
                  simp only [Fin.val_succ]; omega
                have hne : ¬ (Fin.succ j).val = (Fin.succ s).val := by
                  simp only [Fin.val_succ]; omega
                refine (regPopAt_local_gt (s := Fin.succ s) (i := Fin.succ j) hge hne).trans ?_
                simp only [Option.some.injEq, Reg.local.injEq]
                exact Fin.ext (by simp only [Fin.val_succ]; omega)
              have h0 : regPopAt (0 : Fin (d + 2)) (Reg.local (Fin.succ j)) = some (Reg.local j) := by
                refine (regPopAt_local_gt (s := (0 : Fin (d + 2))) (i := Fin.succ j) (by simp)
                  (by simp)).trans ?_
                simp only [Option.some.injEq, Reg.local.injEq]
                exact Fin.ext (by simp)
              have hp2 : regPopAt (0 : Fin (d + 1))
                  (Reg.local (Fin.succ (⟨j.val - 1, by omega⟩ : Fin d))) =
                  some (Reg.local (⟨j.val - 1, by omega⟩ : Fin d)) := by
                refine (regPopAt_local_gt (s := (0 : Fin (d + 1)))
                  (i := Fin.succ (⟨j.val - 1, by omega⟩ : Fin d)) (by simp) (by simp)).trans ?_
                simp only [Option.some.injEq, Reg.local.injEq]
                exact Fin.ext (by simp)
              have hp3 : regPopAt s (Reg.local j) = some (Reg.local (⟨j.val - 1, by omega⟩ : Fin d)) :=
                regPopAt_local_gt (s := s) (i := j) hj hje
              rw [hp, Option.bind_some, hp2, h0, Option.bind_some, hp3]

/-- Popping slot `s.succ` then slot `0` = popping slot `0` then slot `s` (types). -/
theorem tyPopAt_succ_comm : ∀ {tv d : Nat} (s : Fin (d + 1)) (T : Ty tv (d + 2)),
    (tyPopAt (Fin.succ s) T).bind (tyPopAt (0 : Fin (d + 1))) =
      (tyPopAt (0 : Fin (d + 2)) T).bind (tyPopAt s)
  | _, _, s, .var i => by
      simp only [tyPopAt, Option.bind_some]
  | _, _, s, .unit => by
      simp only [tyPopAt, Option.bind_some]
  | _, _, s, .bot => by
      simp only [tyPopAt, Option.bind_some]
  | _, _, s, .prod a b => by
      have iha := tyPopAt_succ_comm s a
      have ihb := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind2_comm (o1 := tyPopAt (Fin.succ s) a) (o2 := tyPopAt (Fin.succ s) b)
        (A := tyPopAt 0) (B := tyPopAt 0) (G := fun a2 b2 => some (Ty.prod a2 b2))]
      rw [iha, ihb]
      rw [← Option.bind2_comm (o1 := tyPopAt 0 a) (o2 := tyPopAt 0 b)
        (A := tyPopAt s) (B := tyPopAt s) (G := fun a2 b2 => some (Ty.prod a2 b2))]
  | _, _, s, .sum a b => by
      have iha := tyPopAt_succ_comm s a
      have ihb := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind2_comm (o1 := tyPopAt (Fin.succ s) a) (o2 := tyPopAt (Fin.succ s) b)
        (A := tyPopAt 0) (B := tyPopAt 0) (G := fun a2 b2 => some (Ty.sum a2 b2))]
      rw [iha, ihb]
      rw [← Option.bind2_comm (o1 := tyPopAt 0 a) (o2 := tyPopAt 0 b)
        (A := tyPopAt s) (B := tyPopAt s) (G := fun a2 b2 => some (Ty.sum a2 b2))]
  | _, _, s, .mu body => by
      have ih := tyPopAt_succ_comm s body
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .arrow r0 m a b => by
      have ihr := regPopAt_succ_comm s r0
      have iha := tyPopAt_succ_comm s a
      have ihb := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind3_comm (o1 := regPopAt (Fin.succ s) r0) (o2 := tyPopAt (Fin.succ s) a)
        (o3 := tyPopAt (Fin.succ s) b) (A := regPopAt 0) (B := tyPopAt 0) (C := tyPopAt 0)
        (G := fun r2 a2 b2 => some (Ty.arrow r2 m a2 b2))]
      rw [ihr, iha, ihb]
      rw [← Option.bind3_comm (o1 := regPopAt 0 r0) (o2 := tyPopAt 0 a) (o3 := tyPopAt 0 b)
        (A := regPopAt s) (B := tyPopAt s) (C := tyPopAt s)
        (G := fun r2 a2 b2 => some (Ty.arrow r2 m a2 b2))]
  | _, _, s, .forallTy k body => by
      have ih := tyPopAt_succ_comm s body
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .forallReg r0 m bd a => by
      have ihr := regPopAt_succ_comm s r0
      have ihb := regPopAt_succ_comm s bd
      have iha := tyPopAt_succ_comm s a
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind3_comm (o1 := regPopAt (Fin.succ s) r0) (o2 := regPopAt (Fin.succ s) bd)
        (o3 := tyPopAt (Fin.succ s) a) (A := regPopAt 0) (B := regPopAt 0) (C := tyPopAt 0)
        (G := fun r2 b2 a2 => some (Ty.forallReg r2 m b2 a2))]
      rw [ihr, ihb, iha]
      rw [← Option.bind3_comm (o1 := regPopAt 0 r0) (o2 := regPopAt 0 bd) (o3 := tyPopAt 0 a)
        (A := regPopAt s) (B := regPopAt s) (C := tyPopAt s)
        (G := fun r2 b2 a2 => some (Ty.forallReg r2 m b2 a2))]
  | _, _, s, .forallMod m1 m2 a => by
      have ih := tyPopAt_succ_comm s a
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .forallSig sg a => by
      have ih := tyPopAt_succ_comm s a
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .algPass r0 m sg aid => by
      have ih := regPopAt_succ_comm s r0
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .algAct r0 m g b aid => by
      have ihr := regPopAt_succ_comm s r0
      have ihb := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind2_comm (o1 := regPopAt (Fin.succ s) r0) (o2 := tyPopAt (Fin.succ s) b)
        (A := regPopAt 0) (B := tyPopAt 0) (G := fun r2 b2 => some (Ty.algAct r2 m g b2 aid))]
      rw [ihr, ihb]
      rw [← Option.bind2_comm (o1 := regPopAt 0 r0) (o2 := tyPopAt 0 b)
        (A := regPopAt s) (B := tyPopAt s) (G := fun r2 b2 => some (Ty.algAct r2 m g b2 aid))]
  | _, _, s, .dyn sg b => by
      have ih := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .ref r0 m a => by
      have ihr := regPopAt_succ_comm s r0
      have iha := tyPopAt_succ_comm s a
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind2_comm (o1 := regPopAt (Fin.succ s) r0) (o2 := tyPopAt (Fin.succ s) a)
        (A := regPopAt 0) (B := tyPopAt 0) (G := fun r2 a2 => some (Ty.ref r2 m a2))]
      rw [ihr, iha]
      rw [← Option.bind2_comm (o1 := regPopAt 0 r0) (o2 := tyPopAt 0 a)
        (A := regPopAt s) (B := tyPopAt s) (G := fun r2 a2 => some (Ty.ref r2 m a2))]
  | _, _, s, .contP r0 m g q => by
      have ih := regPopAt_succ_comm s r0
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [← Option.bind_assoc, ih, Option.bind_assoc]
  | _, _, s, .contD r0 m g q b => by
      have ihr := regPopAt_succ_comm s r0
      have ihb := tyPopAt_succ_comm s b
      simp only [tyPopAt, bind_to, Option.bind_assoc, Option.pure_def, Option.bind_some]
      rw [Option.bind2_comm (o1 := regPopAt (Fin.succ s) r0) (o2 := tyPopAt (Fin.succ s) b)
        (A := regPopAt 0) (B := tyPopAt 0) (G := fun r2 b2 => some (Ty.contD r2 m g q b2))]
      rw [ihr, ihb]
      rw [← Option.bind2_comm (o1 := regPopAt 0 r0) (o2 := tyPopAt 0 b)
        (A := regPopAt s) (B := tyPopAt s) (G := fun r2 b2 => some (Ty.contD r2 m g q b2))]

/-- Popping slot `s.succ` then slot `0` = popping slot `0` then slot `s` (loans). -/
theorem loanPopAt_succ_comm {d : Nat} (s : Fin (d + 1)) (l : Loan (d + 2)) :
    (loanPopAt (Fin.succ s) l).bind (loanPopAt (0 : Fin (d + 1))) =
      (loanPopAt (0 : Fin (d + 2)) l).bind (loanPopAt s) := by
  obtain ⟨r, k⟩ := l
  simp only [loanPopAt]
  rw [Option.map_bind, Option.map_bind]
  simp only [loanPopAt]
  rw [← Option.bind_map', regPopAt_succ_comm, Option.bind_map']


/-- Orientation of `loanPopAt_succ_comm` used by the `filterMap` rewrite. -/
theorem loanPopAt_zero_comm {d : Nat} (s : Fin (d + 1)) (l : Loan (d + 2)) :
    (loanPopAt (0 : Fin (d + 2)) l).bind (loanPopAt s) =
      (loanPopAt (Fin.succ s) l).bind (loanPopAt (0 : Fin (d + 1))) :=
  (loanPopAt_succ_comm s l).symm

/-- `entryPopAt` commutes across the two region pops `s.succ` and `0`. -/
theorem entryPopAt_zero_comm {tv d : Nat} (s : Fin (d + 1)) (b : CtxEntry tv (d + 2)) :
    entryPopAt s (entryPopAt (0 : Fin (d + 2)) b) =
      entryPopAt (0 : Fin (d + 1)) (entryPopAt (Fin.succ s) b) := by
  have hty : (tyPopAt s ((tyPopAt (0 : Fin (d + 2)) b.ty).getD .unit)).getD .unit =
      (tyPopAt (0 : Fin (d + 1)) ((tyPopAt (Fin.succ s) b.ty).getD .unit)).getD .unit := by
    rw [Option.getD_bind (o := tyPopAt (0 : Fin (d + 2)) b.ty) (f := tyPopAt s) (u := Ty.unit)
      (v := Ty.unit) (by simp only [tyPopAt])]
    rw [Option.getD_bind (o := tyPopAt (Fin.succ s) b.ty) (f := tyPopAt (0 : Fin (d + 1)))
      (u := Ty.unit) (v := Ty.unit) (by simp only [tyPopAt])]
    rw [tyPopAt_succ_comm]
  have hlo : (b.loans.filterMap (loanPopAt (0 : Fin (d + 2)))).filterMap (loanPopAt s) =
      (b.loans.filterMap (loanPopAt (Fin.succ s))).filterMap (loanPopAt (0 : Fin (d + 1))) := by
    rw [filterMap_filterMap]
    simp only [loanPopAt_zero_comm]
    rw [← filterMap_filterMap]
  simp only [entryPopAt, hty, hlo]


/-- `Ctx.popAt` commutes across the two region pops `s.succ` and `0`. -/
theorem ctxPopAt_zero_comm {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 2) n) :
    Ctx.popAt s (Ctx.popAt (0 : Fin (d + 2)) Γ) =
      Ctx.popAt (0 : Fin (d + 1)) (Ctx.popAt (Fin.succ s) Γ) := by
  apply Ctx.ext
  intro x
  rw [ctxPopAt_get, ctxPopAt_get, ctxPopAt_get, ctxPopAt_get]
  exact entryPopAt_zero_comm s (Γ.get x)

/-- `Ctx.popAt s` commutes with the region-`0` exit `popLocal`. -/
theorem popAt_popLocal {tv d n : Nat} (s : Fin (d + 1)) (Γ : Ctx tv (d + 2) n) :
    Ctx.popAt s (Ctx.popLocal Γ) = Ctx.popLocal (Ctx.popAt (Fin.succ s) Γ) := by
  rw [← ctxPopAt_zero (Γ := Γ), ← ctxPopAt_zero (Γ := Ctx.popAt (Fin.succ s) Γ)]
  exact ctxPopAt_zero_comm s Γ

/-- `ClosureEntry` is stable under `Ctx.popAt`. -/
theorem closureEntry_popAt {tv d : Nat} (s : Fin (d + 1)) {r : Reg (d + 1)} {r' : Reg d}
    {m : Modality} {bIn bBodyIn bBodyOut bOut : CtxEntry tv (d + 1)}
    (h : ClosureEntry r m bIn bBodyIn bBodyOut bOut) (hp : regPopAt s r = some r') :
    ClosureEntry r' m (entryPopAt s bIn) (entryPopAt s bBodyIn) (entryPopAt s bBodyOut)
      (entryPopAt s bOut) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [entryPopAt, h1]
  · simp only [entryPopAt, h2]
  · simp only [entryPopAt, h3]
  · simp only [entryPopAt, h4]
  · simp only [entryPopAt, h5]
  · simp only [entryPopAt, h6]
  · simp only [entryPopAt, h7]
  · rcases h8 with ⟨h8a, h8b⟩ | ⟨hwf, hup, hmod⟩
    · exact Or.inl ⟨h8a, h8b⟩
    · refine Or.inr ⟨?_, hup, hmod⟩
      have hren := regPopAt_ren_cancel hp
      rw [← hren] at hwf
      exact tyPopAt_wfAt s bIn.ty r' hwf

/-- `ClosureCtx` is stable under `Ctx.popAt`. -/
theorem closureCtx_popAt {tv d n : Nat} (s : Fin (d + 1)) {r : Reg (d + 1)} {r' : Reg d}
    {m : Modality} {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv (d + 1) n}
    (h : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out) (hp : regPopAt s r = some r') :
    ClosureCtx r' m (Ctx.popAt s Γ_in) (Ctx.popAt s Γ_bodyIn) (Ctx.popAt s Γ_bodyOut)
      (Ctx.popAt s Γ_out) := by
  intro x
  rw [ctxPopAt_get, ctxPopAt_get, ctxPopAt_get, ctxPopAt_get]
  exact closureEntry_popAt s (h x) hp



/-! ## Section 3 (Part C) — Generalized Substitution (`typing_subst_gen`) & Wrapper -/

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

/-- `setMod` at a used variable never raises the entry's permission bound. -/
theorem setMod_use_upper_le {tv d n : Nat} {Γ : Ctx tv d n} {x : Fin n} {m m' : Modality}
    (hu : Modality.use m = some m') (hm : m = (Γ.get x).mod) :
    ∀ z : Fin n, Upper.le ((Ctx.setMod Γ x m').get z).mod.upper ((Γ.get z).mod.upper) = true := by
  intro z
  by_cases hxz : x = z
  · subst hxz
    rw [ctx_setMod_get_self, ← hm]
    exact use_upper_le hu
  · rw [ctx_setMod_get_ne _ _ hxz]
    exact upper_le_refl _

/-- `tAbsurd`-free typings never raise an entry's permission upper bound. -/
theorem typing_noAbsurd_upper_mono {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hna : noAbsurdTerm t = true) (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_in.get z).mod.upper = true := by
  revert hna
  induction ht with
  | vVar hl hu => intro _; exact setMod_use_upper_le hu rfl
  | vUnit => intro _ z; exact upper_le_refl _
  | vPair _ _ ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      exact upper_le_trans _ _ _ (ih2 hna.2 z) (ih1 hna.1 z)
  | vInl _ hk ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | vInr _ hk ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | vLam hk hcl hb hdis hwa hwb ih => intro _ z; exact closureEntry_out_upper_le (hcl z)
  | vRoll _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | vAlgAct hk => intro _ z; exact upper_le_refl _
  | vAlgPass => intro _ z; exact upper_le_refl _
  | tVal _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tApp _ _ hle ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      exact upper_le_trans _ _ _ (ih2 hna.2 z) (ih1 hna.1 z)
  | tFix _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tLet _ hk _ hdis hls hstr ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ
      simp only [ctx_get_succ, ctx_shiftR_get] at hb
      rw [ctx_popLocal_get]
      simp only [entryPop]
      exact upper_le_trans _ _ _ hb hchain
  | tSplit _ _ hdis2 hdis1 ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tCase _ _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1.1 z
      have hb := ih2 hna.1.2 z.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tBorrowLocal hcan _ hdis hls hstr ih =>
      intro hna z
      have hb := ih (by simpa only [noAbsurdTerm] using hna) z.succ
      simp only [ctx_get_succ, addLoan_mod, ctx_shiftR_get] at hb
      rw [ctx_popLocal_get]
      simp only [entryPop]
      exact hb
  | tBorrowOuter hwf hcan _ hdis ih =>
      intro hna z
      have hb := ih (by simpa only [noAbsurdTerm] using hna) z.succ
      simp only [ctx_get_succ, addLoan_mod] at hb
      exact hb
  | tNew hlow hk hwa _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tGet h1 h2 hk _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tReplace hk _ _ ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      exact upper_le_trans _ _ _ (ih2 hna.2 z) (ih1 hna.1 z)
  | tReborrow h1 h2 h3 hk _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tReborrowNested h1 h2 h3 h4 hsat hk _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tToDyn _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tProjRefFst _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tProjRefSnd _ ih =>
      intro hna z
      exact ih (by simpa only [noAbsurdTerm] using hna) z
  | tSplitRef _ _ hdis2 hdis1 ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tCaseRef _ _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1.1 z
      have hb := ih2 hna.1.2 z.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tWithAlgPass _ hle _ hdis ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tWithAlgAct hproto _ hle hup _ hdis hls hstr ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ
      simp only [ctx_get_succ, ctx_shiftR_get] at hb
      rw [ctx_popLocal_get]
      simp only [entryPop]
      exact upper_le_trans _ _ _ hb hchain
  | tUnroll _ _ hdis ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      have hchain := ih1 hna.1 z
      have hb := ih2 hna.2 z.succ
      simp only [ctx_get_succ] at hb
      exact upper_le_trans _ _ _ hb hchain
  | tResume hproto hres hdelta hobl hup _ _ ih1 ih2 =>
      intro hna z
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      exact upper_le_trans _ _ _ (ih2 hna.2 z) (ih1 hna.1 z)
  | tSub _ hle ih =>
      intro hna z
      have h := ih hna z
      have hle' := (hle z).2.2
      simp only [Modality.le, Bool.and_eq_true] at hle'
      exact upper_le_trans _ _ _ hle'.2 h
  | tAbsurd _ hs hu ih =>
      intro hna z
      simp only [noAbsurdTerm] at hna
      exact absurd hna (by decide)

/-- An erased modality has no `use`. -/
theorem use_eq_none_of_upper_u0 {m : Modality} (h : m.upper = .u0) : Modality.use m = none := by
  obtain ⟨l, u⟩ := m
  cases u
  · rfl
  · exact nomatch h
  · exact nomatch h

/-- Two-step upper-bound collapse: `a ≤ b = u0` forces `a = u0`. -/
theorem upper_eq_u0_of_le_of_eq {a b : Upper} (h1 : Upper.le a b = true) (h2 : b = .u0) :
    a = .u0 := by
  subst h2
  exact upper_eq_u0_of_le h1

/-- A borrowable variable has a live (`≠ u0`) permission bound. -/
theorem canBorrow_upper_ne {d : Nat} {bk : BorrowKind} {m : Modality} {ls : List (Loan d)}
    (h : canBorrow bk m ls = true) : m.upper ≠ .u0 := by
  simp only [canBorrow, Bool.and_eq_true] at h
  intro hc
  rw [hc] at h
  exact absurd h.1 (by decide)

/-- A borrowed host cannot be an erased variable. -/
theorem canBorrow_beq_false {tv d : Nat} {n : Nat} {x z : Fin n} {bk : BorrowKind}
    {Γ : Ctx tv d n} {ls : List (Loan d)}
    (hcan : canBorrow bk (Γ.get x).mod ls = true) (hz : (Γ.get z).mod.upper = .u0) :
    (x.val == z.val) = false := by
  cases hb : (x.val == z.val) with
  | false => rfl
  | true =>
      exfalso
      have hxz : x = z := Fin.ext (Nat.beq_eq.mp hb)
      subst hxz
      exact canBorrow_upper_ne hcan hz

/-- An erased variable is not free (used by `typing_noAbsurd_u0_not_free`'s `vVar` case). -/
theorem beq_val_false_of_use {tv d : Nat} {n : Nat} {x z : Fin n} {m' : Modality}
    {Γ : Ctx tv d n}
    (hu : Modality.use (Γ.get x).mod = some m') (hz : (Γ.get z).mod.upper = .u0) :
    (x.val == z.val) = false := by
  cases hb : (x.val == z.val) with
  | false => rfl
  | true =>
      exfalso
      have hxz : x = z := Fin.ext (Nat.beq_eq.mp hb)
      subst hxz
      rw [use_eq_none_of_upper_u0 hz] at hu
      exact absurd hu (by simp)

/-- A closure entry whose input modality is erased has an erased body-side modality. -/
theorem closureEntry_bodyIn_upper_u0 {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) (hz : bIn.mod.upper = .u0) :
    bBodyIn.mod.upper = .u0 := by
  by_cases hd : bBodyIn.mod.upper = .u0
  · exact hd
  · obtain ⟨-, -, hlive, -⟩ := closureEntry_captured h hd
    exact absurd hz hlive

/-- In a `tAbsurd`-free typing, an erased (`u0`) input variable cannot occur free in `t`. -/
theorem typing_noAbsurd_u0_not_free {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hna : noAbsurdTerm t = true) (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ z : Fin n, (Γ_in.get z).mod.upper = .u0 → hasFreeVar z t = false := by
  revert hna
  induction ht with
  | vVar hl hu => intro _ z hz; exact beq_val_false_of_use hu hz
  | vUnit => intro _ z _; rfl
  | vPair h1 h2 ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz,
        ih2 hna.2 z (upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | vInl _ hk ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | vInr _ hk ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | vLam hk hcl hb hdis hwa hwb ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z.succ
        (by simpa only [ctx_get_succ] using closureEntry_bodyIn_upper_u0 (hcl z) hz)
  | vRoll _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | vAlgAct hk => intro _ z _; rfl
  | vAlgPass => intro _ z _; rfl
  | tVal _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tApp h1 h2 hle ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz,
        ih2 hna.2 z (upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tFix _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ (by
        simp only [ctx_get_succ, ctx_shiftR_get]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tSplit h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ.succ (by
        simp only [ctx_get_succ]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1.1 z hz, ih2 hna.1.2 z.succ (by
            simp only [ctx_get_succ]
            exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1.1 h1 z) hz),
          ih3 hna.2 z.succ (by
            simp only [ctx_get_succ]
            exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1.1 h1 z) hz)]
      rfl
  | tBorrowLocal hcan h2 hdis hls hstr ih =>
      intro hna z hz
      simp only [hasFreeVar]
      rw [canBorrow_beq_false hcan hz, ih (by simpa only [noAbsurdTerm] using hna) z.succ (by
        simp only [ctx_get_succ, addLoan_mod, ctx_shiftR_get]
        exact hz)]
      rfl
  | tBorrowOuter hwf hcan h2 hdis ih =>
      intro hna z hz
      simp only [hasFreeVar]
      rw [canBorrow_beq_false hcan hz, ih (by simpa only [noAbsurdTerm] using hna) z.succ (by
        simp only [ctx_get_succ, addLoan_mod]
        exact hz)]
      rfl
  | tNew hlow hk hwa _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tGet h1 h2 hk _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tReplace hk h1 h2 ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz,
        ih2 hna.2 z (upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tReborrow h1 h2 h3 hk _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tReborrowNested h1 h2 h3 h4 hsat hk _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tToDyn _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tProjRefFst _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tProjRefSnd _ ih =>
      intro hna z hz
      exact ih (by simpa only [noAbsurdTerm] using hna) z hz
  | tSplitRef h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ.succ (by
        simp only [ctx_get_succ]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1.1 z hz, ih2 hna.1.2 z.succ (by
            simp only [ctx_get_succ]
            exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1.1 h1 z) hz),
          ih3 hna.2 z.succ (by
            simp only [ctx_get_succ]
            exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1.1 h1 z) hz)]
      rfl
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ (by
        simp only [ctx_get_succ]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tWithAlgAct hproto h1 hle hup h2 hdis hls hstr ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ (by
        simp only [ctx_get_succ, ctx_shiftR_get]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz, ih2 hna.2 z.succ (by
        simp only [ctx_get_succ]
        exact upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tResume hproto hres hdelta hobl hup h1 h2 ih1 ih2 =>
      intro hna z hz
      simp only [noAbsurdTerm, Bool.and_eq_true] at hna
      simp only [hasFreeVar]
      rw [ih1 hna.1 z hz,
        ih2 hna.2 z (upper_eq_u0_of_le_of_eq (typing_noAbsurd_upper_mono hna.1 h1 z) hz)]
      rfl
  | tSub h1 hle ih =>
      intro hna z hz
      exact ih hna z hz
  | tAbsurd _ hs hu ih =>
      intro hna z hz
      simp only [noAbsurdTerm] at hna
      exact absurd hna (by decide)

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

/-- Recording a modality in the gap slot and then deleting the slot returns the base context. -/
theorem ctxDelGap_setMod_gap {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) (md : Modality),
      ctxDelGap n j (Ctx.setMod (ctxInsGap n j Γ b) (gapPos n j) md) = Γ
  | 0, _, _, _ => rfl
  | j + 1, .extend e Γ, b, md => congrArg (Ctx.extend e) (ctxDelGap_setMod_gap n j Γ b md)

/-- The gap substitution at the gap position is the substituted value. -/
theorem gapσ_gapPos {tv d : Nat} (n : Nat) :
    ∀ (i j : Nat) (v : Val tv d n), gapσ n i j v (gapPos n j) = shiftVn j (shiftRn i v)
  | i, 0, v => rfl
  | i, j + 1, v => by
      show liftSubTerm (gapσ n i j v) (gapPos n j).succ = shiftVTerm (shiftVn j (shiftRn i v))
      rw [show liftSubTerm (gapσ n i j v) (gapPos n j).succ
            = shiftVTerm (gapσ n i j v (gapPos n j)) from rfl,
        gapσ_gapPos n i j v]

/-- A `modStep` that preserves the permission upper bound is a leftover weakening. -/
theorem modality_le_of_modWk_modStep {m m' : Modality}
    (h1 : modWk m' m = true) (h2 : modStep m m' = true) (h3 : m.upper = m'.upper) :
    Modality.le m' m = true := by
  obtain ⟨l, u⟩ := m
  obtain ⟨l', u'⟩ := m'
  revert h1 h2 h3
  cases l <;> cases u <;> cases l' <;> cases u' <;> decide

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
  sorry -- BLOCKED: exactly one sub-case of the `x = gapPos n j` branch (detail below).
    --
    -- ## What is proved by the available machinery
    --
    -- Write `b := ⟨a_gap, m_gap, ls_gap⟩` for the gap entry, so `Γ = ctxInsGap n j Γ_mid_base b`
    -- (`hΓ`) and `Γ.get (gapPos n j) = b` (`ctxInsGap_get_self`), and `m' = Modality.use m_gap`
    -- (`hu`).  At `x = gapPos n j` the substituted value is `shiftVn j (shiftRn i v)` itself
    -- (`gapσ_gapPos`), and `ctxDelGap n j (Γ.setMod x m') = Γ_mid_base`
    -- (`ctxDelGap_setMod_gap`).  So the only sensible witness is `Γ_in_out := Γ_mid_base`,
    -- the typing being `hinv.hv` (its guard holds: `use m_gap = some m'` forces `m_gap.upper ≠ .u0`),
    -- and the residual invariant is `SubstInvGen Δ v' a_gap m' Γ_mid_base Γ_mid_base`, whose
    -- *contextual* fields are all `rfl` (`Lower.le`/lower/upper equality on a context with itself,
    -- and `hzero` needs `Γ_mid_base = Γ_mid_base`; note `m'.lower = .l0` always, so `hlowerMono`
    -- and `hlower` are both *active* there).  The whole branch therefore reduces to the single
    -- obligation
    --   `m'.upper ≠ .u0 → Typing Δ Γ_mid_base (shiftVn j (shiftRn i v)) a_gap Γ_mid_base`.
    -- The `x ≠ gapPos n j` branch is *not* affected by this obstruction (it is a renaming/`setMod`
    -- transport task, per the existing TODO: `use_of_modWk` + `typing_modMorphism`).
    --
    -- ## The obstruction: a self-typing of the value at its own leftover
    --
    -- `m'.upper = m_gap.upper` (that is what `Modality.use` does), so the obligation is live exactly
    -- when `m_gap.upper = .uomega` (`m_gap.upper = .u1` gives `m' = Modality.zero`, hence a vacuous
    -- guard).  Split on `m_gap.lower`:
    --
    -- * `m_gap.lower = .l0` (`m_gap = ⟨.l0, .uomega⟩`): *provable*.  `hinv.hupper`
    --   (guard `m_gap.upper = .uomega`) gives upper equality, `hinv.hlower` (guard
    --   `m_gap.lower = .l0`) gives lower equality, and `hinv.hv` (guard `m_gap.upper ≠ .u0`) plus
    --   `typing_out_ty` / `typing_val_loans` give type and `loans` equality.  Hence
    --   `Γ_in_base = Γ_mid_base` as *contexts* (`Ctx.ext`), so `hinv.hv` **is** the required
    --   self-typing.
    -- * `m_gap.lower = .l1` (`m_gap = ⟨.l1, .uomega⟩`): *blocked*.  Now only upper equality is
    --   available (`hinv.hlower` is vacuous), so the route "transport `hinv.hv` from
    --   `Γ_mid_base` and `Typing.tSub` back" needs the per-entry morphism
    --   `modWk (Γ_mid_base z) (Γ_in_base z)`.  Machine-checked over the 6-element lattice, given
    --   `modStep (Γ_in_base z) (Γ_mid_base z)` (from `typing_val_mod_step`) and upper equality,
    --   that morphism holds **iff no entry's lower is raised**, and a raise
    --   (`Γ_in_base z = ⟨.l0, .uomega⟩ ↦ Γ_mid_base z = ⟨.l1, .uomega⟩`) *is* reachable through a
    --   trailing `Typing.tSub` of the value typing.  So the transport is unavailable, and what
    --   remains is precisely a self-typing lemma
    --     `Typing Δ Γ v a Γ'  →  equal uppers  →  Typing Δ Γ' v a Γ'`
    --   which is not derivable from the present hypotheses (its `vLam` case would have to re-close
    --   the closure at the *discharged* entry: `ClosureEntry`'s branch `m.upper = .uomega,
    --   m.lower = .l1` forces the body-context modality to carry the *input* entry's lower while
    --   `bOut.mod = ⟨.l0, .uomega⟩` is discharged, so the same body typing cannot be reused).
    --   In other words: the failure is the absence of a left-inverse/self-typing property of value
    --   typings at their own leftover, not the design of `SubstInvGen` (that was repaired above:
    --   `hlower` -> `hlowerMono`, and `SubstInvGen.modMorphism_uomega` is now proved for the
    --   `⟨.l1, .uomega⟩` gap modality, where the lower fields are vacuous).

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
  -- The typing part is free (`SubstGenGoal`'s output context is existential, so no `tSub` is
  -- needed), and `hv` goes through: `CtxLe Γ_mid Γ_out` gives
  -- `Upper.le (Γ_out.get x).mod.upper (Γ_mid.get x).mod.upper`, so `mOut.upper ≠ .u0 ⟹ mMid.upper ≠ .u0`.
  -- **Blocked** on field `hlowerMono`: for an *outer* entry `z ≠ gapPos n j`, `CtxLe` may raise
  -- the lower obligation `l0 ⇝ l1` (its `Modality.le` allows `Lower.le m1.lower m2.lower` when
  -- `m1.upper = .uomega`), while the induction hypothesis only provides
  -- `Lower.le (Γ_mid.get z).mod.lower (Γ_out'.get z).mod.lower`; `Lower.le l1 ·` is not implied by
  -- `Lower.le l0 ·`.  So this helper needs `hlowerMono` strengthened (e.g. to a `Lower.le` already
  -- stable under the `CtxLe` step, or `CtxLe` restricted to equal lowers on outer entries).
  sorry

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
  have hcase : m_out = Modality.zero ∨ m_out.upper ≠ .u0 := by
    by_cases hz : m_out = Modality.zero
    · exact Or.inl hz
    · refine Or.inr ?_
      intro hu
      exfalso
      apply hz
      obtain ⟨l, u⟩ := m_out
      cases l
      · cases u
        · rfl
        · exact absurd hu (by decide)
        · exact absurd hu (by decide)
      · simp only at hdis'
        exact absurd hdis' (by decide)
  have hle : CtxLe Γ_in_out Γ_out := by
    intro z
    obtain ⟨hty, hlo⟩ := hinv_out.sameShape z hcase
    have hlow := hinv_out.hlower hdis' z
    have hup : Upper.le (Γ_out.get z).mod.upper (Γ_in_out.get z).mod.upper = true := by
      rcases hcase with hz | hu
      · have heq := hinv_out.hzero hz
        rw [heq]
        cases (Γ_in_out.get z).mod.upper <;> rfl
      · exact typing_val_upper_mono rfl (hinv_out.hv hu) z
    refine ⟨hty, hlo, ?_⟩
    simp only [Modality.le, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨Or.inl ?_, hup⟩
    rw [hlow]
    cases (Γ_out.get z).mod.lower <;> rfl
  exact Typing.tSub hsub hle


/-! ## Section 2b — Base-anchored substitution invariant & exact local insertion

The old `SubstInvGen` stores `hv : Typing Δ Γ_in v a Γ_mid` **at the current (already-shifted)
context**, which forces a self-typing `Typing Δ Γ_mid v a Γ_mid` at the gap-`vVar` step and makes
`typing_val_popLocal` unprovable.

`SubstInvBase` instead anchors the value typing at the *base* `(d, n)` and records only a
`modStep`-reachability link from the base into the current `(d+i, n+j)` context.  At the gap step the
residual then relates `Γ_mid` to *itself* (reflexive `modStep`), so **no self-typing and no
`typing_val_popLocal` are ever needed**.  `typing_val_insLocals` supplies the *exact* (`CtxWk`-free)
insertion of the `j` local binders below the gap, which is what the `tLet`/`tSplit`/`tBorrow*`
exits need.

Machine-checked lattice facts behind the design (`/tmp` `decide`, all confirmed):

* `modStep` is reflexive-transitive; closed under `Modality.use` (`vVar(outer)`) and `Modality.le`
  (`tSub`);
* at the gap, `Modality.use m_gap = some m'` always has `m'.lower = .l0`, and the live
  (`upper = uomega`) case has `m' = ⟨.l0, .uomega⟩` while the base typing is untouched;
* the `tCase`-family two-branch merge is **not** closable with a bare `modStep` relation (plain
  join fails) — it must reuse the `invD`/`outInvLe`/`joinPick` machinery already proven for
  `typing_modMorphism` (`outInvLe_join`);
* `end-CtxLe` closes from equal lowers plus `Upper.le`-monotone uppers (the `hlower`/`hupper`/
  `hdis` side conditions retained below).
-/

/-- Outer-slot position `j + z` inside `Fin (n + j)` (the `n` outer entries sit *above* the gap). -/
def outerPos (n j : Nat) (z : Fin n) : Fin (n + j) := ⟨j + z.val, by omega⟩

/-- Low-slot position `k` inside `Fin (n + j)` (the `j` local binders *below* the gap). -/
def lowPos (n j : Nat) (k : Fin j) : Fin (n + j) := ⟨k.val, by omega⟩

theorem lowPos_succ (n j : Nat) (k : Fin j) : lowPos n (j + 1) k.succ = (lowPos n j k).succ := rfl

theorem outerPos_zero (n : Nat) (z : Fin n) : outerPos n 0 z = z :=
  Fin.ext (by simp [outerPos])

theorem outerPos_succ (n j : Nat) (z : Fin n) : outerPos n (j + 1) z = (outerPos n j z).succ :=
  Fin.ext (by simp [outerPos]; omega)

/-- `j`-fold **head** insertion: `es 0` at position `0`, …, `es (j-1)` at position `j-1`, and the
    original `n` entries from position `j` on. -/
def ctxConsN {tv d : Nat} {n : Nat} :
    (j : Nat) → (Fin j → CtxEntry tv d) → Ctx tv d n → Ctx tv d (n + j)
  | 0, _, Γ => Γ
  | j + 1, es, Γ => Ctx.extend (es 0) (ctxConsN j (fun k => es k.succ) Γ)

theorem ctxConsN_zero {tv d n : Nat} (es : Fin 0 → CtxEntry tv d) (Γ : Ctx tv d n) :
    ctxConsN 0 es Γ = Γ := rfl

theorem ctxConsN_succ {tv d n j : Nat} (es : Fin (j + 1) → CtxEntry tv d) (Γ : Ctx tv d n) :
    ctxConsN (j + 1) es Γ = Ctx.extend (es 0) (ctxConsN j (fun k => es k.succ) Γ) := rfl

/-- Reading the original base entries back from the insertion (they live at `j + z`). -/
theorem ctxConsN_get_outer {tv d n : Nat} :
    ∀ (j : Nat) (es : Fin j → CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n),
      (ctxConsN j es Γ).get (outerPos n j z) = Γ.get z
  | 0, _, Γ, z => by rw [ctxConsN_zero, outerPos_zero]
  | j + 1, es, Γ, z => by
      rw [ctxConsN_succ, outerPos_succ, ctx_get_succ]
      exact ctxConsN_get_outer j (fun k => es k.succ) Γ z

/-- Reading the inserted entries back at their own low positions. -/
theorem ctxConsN_get_low {tv d n : Nat} :
    ∀ (j : Nat) (es : Fin j → CtxEntry tv d) (Γ : Ctx tv d n) (k : Fin j),
      (ctxConsN j es Γ).get (lowPos n j k) = es k
  | 0, _, _, k => Fin.elim0 k
  | j + 1, es, Γ, k => by
      cases k using Fin.cases with
      | zero =>
          rw [ctxConsN_succ]
          show (Ctx.extend (es 0) (ctxConsN j (fun i => es i.succ) Γ)).get
              (lowPos n (j + 1) 0) = es 0
          rw [show lowPos n (j + 1) 0 = (0 : Fin (n + (j + 1))) from Fin.ext (by simp [lowPos]),
            ctx_get_zero]
      | succ k' =>
          rw [ctxConsN_succ]
          show (Ctx.extend (es 0) (ctxConsN j (fun i => es i.succ) Γ)).get
              (lowPos n (j + 1) k'.succ) = es k'.succ
          rw [show lowPos n (j + 1) k'.succ = (lowPos n j k').succ from
                Fin.ext (by simp [lowPos]),
            ctx_get_succ]
          exact ctxConsN_get_low j (fun i => es i.succ) Γ k'

/-- **Exact local-binder insertion for value typings.**  Unlike `typing_weakening` (which only
    returns a `CtxWk` relation), this inserts the `j` loan-free entries into *both* sides and the
    output context is *literally* `ctxConsN j es Γ_out` — the `CtxWk`-free property the
    base-anchored substitution needs at the `tLet`/`tSplit`/`tBorrow*` exits. -/
theorem typing_val_insLocals {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (j : Nat) (es : Fin j → CtxEntry tv d) (hlo : ∀ k, (es k).loans = [])
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ Γ_in v a Γ_out) :
    Typing Δ (ctxConsN j es Γ_in) (shiftVn j v) a (ctxConsN j es Γ_out) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
      exact typing_val_cons_weakening (ih (fun k => es k.succ) (fun k => hlo k.succ))
        (es 0) (hlo 0)

/-- `i`-fold lexical region shift of a type. -/
def tyShiftRn {tv d : Nat} : (i : Nat) → Ty tv d → Ty tv (d + i)
  | 0, a => a
  | i + 1, a => (tyShiftRn i a).shiftR

/-- **Base-anchored substitution invariant.**  The value typing `hv₀` is pinned at the base
    `(d, n)` and never re-derived; the current `(d+i, n+j)` contexts are linked to it only by
    `modStep`-reachability on the outer slots (`hin`/`hmid`).  The contextual fields
    (`hty`/`hloans`/`hlowerMono`/`hlower`/`hupper`/`hzero`) are those of the old `SubstInvGen`,
    retained because `end-CtxLe` needs them (`hdis ⇒ lower = l0`).

    The two *input-side* fields `hty₀`/`hloans₀` pin the **outer slots of the current input** to the
    base input: `hty₀` tracks the `i`-shifted base type, and `hloans₀` records that a variable
    occurring free in `v` never carries a loan (which is exactly what `SubstSafe` guarantees, so no
    `loans.map Loan.shiftR` bookkeeping is needed on the `i`-side at all). -/
structure SubstInvBase {tv : Nat} (Δ : TyEnv tv) {d n : Nat} (v : Val tv d n) (a₀ : Ty tv d)
    (m : Modality) (Γ₀_in Γ₀_mid : Ctx tv d n)
    {i j : Nat} (Γ_in_cur Γ_mid_cur : Ctx tv (d + i) (n + j)) : Prop where
  /-- The fixed base value typing (`v` at depth `d`; never shifted into the current contexts). -/
  hv₀ : Typing Δ Γ₀_in v a₀ Γ₀_mid
  /-- The current input's outer slots are `modStep`-reachable from the base input. -/
  hin : ∀ z : Fin n, modStep ((Γ₀_in.get z).mod) ((Γ_in_cur.get (outerPos n j z)).mod) = true
  /-- The current mid's outer slots are `modStep`-reachable from the base mid. -/
  hmid : ∀ z : Fin n, modStep ((Γ₀_mid.get z).mod) ((Γ_mid_cur.get (outerPos n j z)).mod) = true
  /-- Outer slots of the current input keep the `i`-shifted base input type. -/
  hty₀ : ∀ z : Fin n, (Γ_in_cur.get (outerPos n j z)).ty = tyShiftRn i (Γ₀_in.get z).ty
  /-- An outer slot whose variable occurs free in `v` is loan-free (`SubstSafe`'s promise). -/
  hloans₀ : ∀ z : Fin n, hasFreeVar z v = true → (Γ_in_cur.get (outerPos n j z)).loans = []
  /-- **Low slots are literally identical in both current contexts.**  The `j` binders *below* the
      gap are untouched by the substitution, so their whole entry (type, modality *and* loans)
      agrees.  This is what lets a `SubstBaseGoal` residual recover the *head entries* of its output
      context and hence discharge the binder rules (`tLet`/`tSplit`/`tWithAlg*`/`tUnroll`), whose
      premises pin those entries exactly. -/
  hlowEq : ∀ k : Fin j, (Γ_in_cur.get (lowPos n j k)) = Γ_mid_cur.get (lowPos n j k)
  /-- Current in/mid agree on types (needed for `sameShape` without the old `hv`). -/
  hty : ∀ w : Fin (n + j), (Γ_mid_cur.get w).ty = (Γ_in_cur.get w).ty
  /-- Current in/mid agree on active loans. -/
  hloans : ∀ w : Fin (n + j), (Γ_mid_cur.get w).loans = (Γ_in_cur.get w).loans
  /-- A discharged gap (`lower = l0`) only *keeps or drops* obligations. -/
  hlowerMono : m.lower = .l0 → ∀ w : Fin (n + j),
    Lower.le ((Γ_mid_cur.get w).mod.lower) ((Γ_in_cur.get w).mod.lower) = true
  /-- A discharged gap keeps the outer lower obligations equal (`end-CtxLe`). -/
  hlower : m.lower = .l0 → ∀ w : Fin (n + j),
    (Γ_in_cur.get w).mod.lower = (Γ_mid_cur.get w).mod.lower
  /-- A live `uomega` gap keeps the permission bounds equal. -/
  hupper : m.upper = .uomega → ∀ w : Fin (n + j),
    (Γ_mid_cur.get w).mod.upper = (Γ_in_cur.get w).mod.upper
  /-- An erased gap leaves the context literally unchanged. -/
  hzero : m = Modality.zero → Γ_mid_cur = Γ_in_cur

/-- `SubstInvBase` transport across inserting one more binder at the head of *both* current
    contexts (`vLam`/`tLet`/`tSplit` step; the gap slides from `j` to `j + 1`).  The base and `hv₀`
    are untouched. -/
theorem SubstInvBase.extend {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a₀ : Ty tv d}
    {m : Modality} {Γ₀_in Γ₀_mid : Ctx tv d n} {i j : Nat}
    {Γ_in_cur Γ_mid_cur : Ctx tv (d + i) (n + j)}
    (h : SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid Γ_in_cur Γ_mid_cur)
    (e : CtxEntry tv (d + i)) :
    SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid (j := j + 1)
      (Ctx.extend e Γ_in_cur) (Ctx.extend e Γ_mid_cur) where
  hv₀ := h.hv₀
  hin := by
    intro z
    rw [outerPos_succ, ctx_get_succ]
    exact h.hin z
  hmid := by
    intro z
    rw [outerPos_succ, ctx_get_succ]
    exact h.hmid z
  hty₀ := by
    intro z
    rw [outerPos_succ, ctx_get_succ]
    exact h.hty₀ z
  hloans₀ := by
    intro z hz
    rw [outerPos_succ, ctx_get_succ]
    exact h.hloans₀ z hz
  hlowEq := by
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ k' => rw [lowPos_succ, ctx_get_succ, ctx_get_succ]; exact h.hlowEq k'
  hty := by
    intro w
    cases w using Fin.cases with
    | zero => rfl
    | succ k => rw [ctx_get_succ, ctx_get_succ]; exact h.hty k
  hloans := by
    intro w
    cases w using Fin.cases with
    | zero => rfl
    | succ k => rw [ctx_get_succ, ctx_get_succ]; exact h.hloans k
  hlowerMono := by
    intro hl w
    cases w using Fin.cases with
    | zero => exact lower_le_self _
    | succ k => rw [ctx_get_succ, ctx_get_succ]; exact h.hlowerMono hl k
  hlower := by
    intro hl w
    cases w using Fin.cases with
    | zero => rfl
    | succ k => rw [ctx_get_succ, ctx_get_succ]; exact h.hlower hl k
  hupper := by
    intro hu w
    cases w using Fin.cases with
    | zero => rfl
    | succ k => rw [ctx_get_succ, ctx_get_succ]; exact h.hupper hu k
  hzero := by intro hm; rw [h.hzero hm]

/-- `SubstInvBase` transport across a lexical region shift of both current contexts (the `tLet`
    body step `i → i + 1`).  Regions shift in the entries but modalities are region-free, so every
    field transports by reflexivity/congruence. -/
theorem SubstInvBase.shiftR {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a₀ : Ty tv d}
    {m : Modality} {Γ₀_in Γ₀_mid : Ctx tv d n} {i j : Nat}
    {Γ_in_cur Γ_mid_cur : Ctx tv (d + i) (n + j)}
    (h : SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid Γ_in_cur Γ_mid_cur) :
    SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid (i := i + 1)
      (Ctx.shiftR Γ_in_cur) (Ctx.shiftR Γ_mid_cur) where
  hv₀ := h.hv₀
  hin := by
    intro z
    simp only [ctx_shiftR_get, entryShiftR]
    exact h.hin z
  hmid := by
    intro z
    simp only [ctx_shiftR_get, entryShiftR]
    exact h.hmid z
  hty₀ := by
    intro z
    simp only [ctx_shiftR_get, entryShiftR]
    exact congrArg Ty.shiftR (h.hty₀ z)
  hloans₀ := by
    intro z hz
    simp only [ctx_shiftR_get, entryShiftR]
    rw [h.hloans₀ z hz]
    rfl
  hlowEq := by
    intro k
    rw [ctx_shiftR_get, ctx_shiftR_get, h.hlowEq k]
  hty := by
    intro w
    simp only [ctx_shiftR_get, entryShiftR]
    rw [h.hty w]
  hloans := by
    intro w
    simp only [ctx_shiftR_get, entryShiftR]
    rw [h.hloans w]
  hlowerMono := by
    intro hl w
    simp only [ctx_shiftR_get, entryShiftR]
    exact h.hlowerMono hl w
  hlower := by
    intro hl w
    simp only [ctx_shiftR_get, entryShiftR]
    exact h.hlower hl w
  hupper := by
    intro hu w
    simp only [ctx_shiftR_get, entryShiftR]
    exact h.hupper hu w
  hzero := by intro hm; rw [h.hzero hm]


/-- A `SubstInv` (root shape, `i = j = 0`) is a `SubstInvBase` with the base taken to be the
    current context itself. -/
theorem SubstInvBase.ofSubstInv {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a : Ty tv d} {m : Modality} {Γ_in Γ_mid : Ctx tv d n}
    (h : SubstInv Δ v a m Γ_in Γ_mid)
    (hlo : ∀ z : Fin n, hasFreeVar z v = true → (Γ_in.get z).loans = []) :
    SubstInvBase Δ v a m Γ_in Γ_mid (i := 0) (j := 0) Γ_in Γ_mid where
  hv₀ := h.hv
  hin := by intro z; rw [outerPos_zero]; exact mod_step_refl _
  hmid := by intro z; rw [outerPos_zero]; exact mod_step_refl _
  hty₀ := by intro z; rw [outerPos_zero]; rfl
  hloans₀ := by intro z hz; rw [outerPos_zero]; exact hlo z hz
  hlowEq := fun k => Fin.elim0 k
  hty := by intro w; exact typing_out_ty h.hv w
  hloans := by intro w; exact typing_val_loans rfl h.hv w
  hlowerMono := by intro hl w; rw [h.hlower hl w]; exact lower_le_self _
  hlower := h.hlower
  hupper := h.hupper
  hzero := by intro hm; exact h.hzero (by rw [hm]; rfl)

/-- `SubstInvBase` survives region-`0` exit (`popLocal`, `i + 1 → i`).  **`hv₀` is untouched** —
    this is the lemma that replaces the unprovable `typing_val_popLocal`/`SubstInvGen.popLocal`. -/
theorem SubstInvBase.popLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a₀ : Ty tv d} {m : Modality} {Γ₀_in Γ₀_mid : Ctx tv d n} {i j : Nat}
    {Γ_in_cur Γ_mid_cur : Ctx tv ((d + i) + 1) (n + j)}
    (h : SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid (i := i + 1) Γ_in_cur Γ_mid_cur) :
    SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid (i := i)
      (Ctx.popLocal Γ_in_cur) (Ctx.popLocal Γ_mid_cur) where
  hv₀ := h.hv₀
  hin := by
    intro z
    simp only [ctx_popLocal_get, entryPop]
    exact h.hin z
  hmid := by
    intro z
    simp only [ctx_popLocal_get, entryPop]
    exact h.hmid z
  hty₀ := by
    intro z
    simp only [ctx_popLocal_get, entryPop]
    have hz := h.hty₀ z
    rw [hz]
    rw [show tyShiftRn (i + 1) (Γ₀_in.get z).ty = (tyShiftRn i (Γ₀_in.get z).ty).shiftR from rfl,
      ty_strengthen_shiftR]
    rfl
  hloans₀ := by
    intro z hz
    simp only [ctx_popLocal_get, entryPop]
    rw [h.hloans₀ z hz]
    rfl
  hlowEq := by
    intro k
    rw [ctx_popLocal_get, ctx_popLocal_get, h.hlowEq k]
  hty := by
    intro w
    simp only [ctx_popLocal_get, entryPop]
    rw [h.hty w]
  hloans := by
    intro w
    simp only [ctx_popLocal_get, entryPop]
    rw [h.hloans w]
  hlowerMono := by
    intro hl w
    simp only [ctx_popLocal_get, entryPop]
    exact h.hlowerMono hl w
  hlower := by
    intro hl w
    simp only [ctx_popLocal_get, entryPop]
    exact h.hlower hl w
  hupper := by
    intro hu w
    simp only [ctx_popLocal_get, entryPop]
    exact h.hupper hu w
  hzero := by intro hm; rw [h.hzero hm]

/-- `SubstInvBase` survives dropping an unused head binder (`tail`, `j + 1 → j`); `hv₀` untouched. -/
theorem SubstInvBase.tail {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a₀ : Ty tv d} {m : Modality} {Γ₀_in Γ₀_mid : Ctx tv d n} {i j : Nat}
    {bIn bMid : CtxEntry tv (d + i)} {Γ_in Γ_mid : Ctx tv (d + i) (n + j)}
    (h : SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid (j := j + 1)
      (Ctx.extend bIn Γ_in) (Ctx.extend bMid Γ_mid)) :
    SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid Γ_in Γ_mid where
  hv₀ := h.hv₀
  hin := by
    intro z
    have hz := h.hin z
    rw [outerPos_succ, ctx_get_succ] at hz
    exact hz
  hmid := by
    intro z
    have hz := h.hmid z
    rw [outerPos_succ, ctx_get_succ] at hz
    exact hz
  hty₀ := by
    intro z
    have hz := h.hty₀ z
    rw [outerPos_succ, ctx_get_succ] at hz
    exact hz
  hloans₀ := by
    intro z hz
    have h' := h.hloans₀ z hz
    rw [outerPos_succ, ctx_get_succ] at h'
    exact h'
  hlowEq := by
    intro k
    have hk := h.hlowEq k.succ
    rw [lowPos_succ, ctx_get_succ, ctx_get_succ] at hk
    exact hk
  hty := by
    intro w
    have hw := h.hty w.succ
    rw [ctx_get_succ, ctx_get_succ] at hw
    exact hw
  hloans := by
    intro w
    have hw := h.hloans w.succ
    rw [ctx_get_succ, ctx_get_succ] at hw
    exact hw
  hlowerMono := by
    intro hl w
    have hw := h.hlowerMono hl w.succ
    rw [ctx_get_succ, ctx_get_succ] at hw
    exact hw
  hlower := by
    intro hl w
    have hw := h.hlower hl w.succ
    rw [ctx_get_succ, ctx_get_succ] at hw
    exact hw
  hupper := by
    intro hu w
    have hw := h.hupper hu w.succ
    rw [ctx_get_succ, ctx_get_succ] at hw
    exact hw
  hzero := by
    intro hm
    cases h.hzero hm
    rfl

/-- `SubstInvBase` survives recording the *same* loan on the same variable in both current
    contexts; `hv₀` untouched (so, unlike the old `SubstInvGen.addLoan_unused`, **no `hasFreeVar`
    side condition is needed**). -/
theorem SubstInvBase.addLoan_unused {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n}
    {a₀ : Ty tv d} {m : Modality} {Γ₀_in Γ₀_mid : Ctx tv d n} {i j : Nat}
    {Γ_in_cur Γ_mid_cur : Ctx tv (d + i) (n + j)}
    (h : SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid Γ_in_cur Γ_mid_cur)
    (x : Fin (n + j)) (l : Loan (d + i))
    (hx : ∀ (z : Fin n), hasFreeVar z v = true → outerPos n j z ≠ x) :
    SubstInvBase Δ v a₀ m Γ₀_in Γ₀_mid
      (Ctx.addLoan Γ_in_cur x l) (Ctx.addLoan Γ_mid_cur x l) where
  hv₀ := h.hv₀
  hin := by intro z; rw [addLoan_mod]; exact h.hin z
  hmid := by intro z; rw [addLoan_mod]; exact h.hmid z
  hty₀ := by intro z; rw [addLoan_ty]; exact h.hty₀ z
  hloans₀ := by
    intro z hz
    have hne : x ≠ outerPos n j z := fun hc => hx z hz hc.symm
    rw [ctx_addLoan_get_ne _ _ hne, h.hloans₀ z hz]
  hlowEq := by
    intro k
    by_cases hxw : x = lowPos n j k
    · rw [hxw, ctx_addLoan_get_self, ctx_addLoan_get_self, h.hlowEq k]
    · rw [ctx_addLoan_get_ne _ _ hxw, ctx_addLoan_get_ne _ _ hxw, h.hlowEq k]
  hty := by intro w; rw [addLoan_ty, addLoan_ty, h.hty w]
  hloans := by
    intro w
    by_cases hxw : x = w
    · subst hxw
      rw [ctx_addLoan_get_self, ctx_addLoan_get_self, h.hloans x]
    · rw [ctx_addLoan_get_ne _ _ hxw, ctx_addLoan_get_ne _ _ hxw, h.hloans w]
  hlowerMono := by intro hl w; rw [addLoan_mod, addLoan_mod]; exact h.hlowerMono hl w
  hlower := by intro hl w; rw [addLoan_mod, addLoan_mod]; exact h.hlower hl w
  hupper := by intro hu w; rw [addLoan_mod, addLoan_mod]; exact h.hupper hu w
  hzero := by intro hm; rw [h.hzero hm]


/-- Base-anchored substitution goal: like `SubstGenGoal`, but carrying the new `SubstInvBase`
    (base `hv₀` at `(d, n)` + `modStep`-link into the current `(d+i, n+j)` context) instead of the
    old `SubstInvGen`.  `hagap : a_gap = tyShiftRn i a₀` records that the gap variable's type is the
    `i`-shifted type of the substituted value `v`. -/
def SubstBaseGoal {tv : Nat} (Δ : TyEnv tv) {s : TermSort} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    (Γ_in_full Γ_out_full : Ctx tv (d + i) (n + 1 + j))
    (t : Term s tv (d + i) (n + 1 + j)) (b : Ty tv (d + i)) : Prop :=
  ∀ (Γ₀_in Γ₀_mid : Ctx tv d n)
    (Γ_in_base Γ_mid_base : Ctx tv (d + i) (n + j))
    (m_gap : Modality) (ls_gap : List (Loan (d + i))),
    a_gap = tyShiftRn i a₀ →
    noAbsurdTerm t = true →
    notBorrowedTerm (gapPos n j) t = true →
    Γ_in_full = ctxInsGap n j Γ_mid_base ⟨a_gap, m_gap, ls_gap⟩ →
    SubstInvBase Δ v a₀ m_gap Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base →
    SubstSafe i j v Γ_in_base t →
    ∃ Γ_in_out : Ctx tv (d + i) (n + j),
      Typing Δ Γ_in_base (subTerm (gapσ n i j v) t) b Γ_in_out ∧
      SubstInvBase Δ v a₀ (Γ_out_full.get (gapPos n j)).mod Γ₀_in Γ₀_mid
        Γ_in_out (ctxDelGap n j Γ_out_full) ∧
      (Γ_out_full.get (gapPos n j)).ty = a_gap

/-- Leaf value families transported into `SubstBaseGoal` (`unit`, `algAct`, `algPass`). -/
theorem substBase_values_simple {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    (∀ Γ : Ctx tv (d + i) (n + 1 + j), SubstBaseGoal Δ i j v a₀ a_gap Γ Γ .unit .unit) ∧
    (∀ (Γ : Ctx tv (d + i) (n + 1 + j)) r m g ret aid, Kinding Δ ret .type →
      SubstBaseGoal Δ i j v a₀ a_gap Γ Γ (.algAct r m g ret aid) (.algAct r m g ret aid)) ∧
    (∀ (Γ : Ctx tv (d + i) (n + 1 + j)) r m sig aid,
      SubstBaseGoal Δ i j v a₀ a_gap Γ Γ (.algPass r m sig aid) (.algPass r m sig aid)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap _ _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in_base, Typing.vUnit, hinv, rfl⟩
  · intro Γ r m g ret aid hk Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap _ _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in_base, Typing.vAlgAct hk, hinv, rfl⟩
  · intro Γ r m sig aid Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap _ _ _ hΓ hinv _
    subst hΓ
    rw [ctxDelGap_insGap, ctxInsGap_get_self]
    exact ⟨Γ_in_base, Typing.vAlgPass, hinv, rfl⟩

/-- `tVal` / `tApp` / `tFix` transported into `SubstBaseGoal`. -/
theorem substBase_tVal_tApp_tFix {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {a : Ty tv (d + i)},
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 a →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.val v0) a) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v1 v2 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {m : Modality} {a b : Ty tv (d + i)},
      Upper.le .u1 m.upper = true →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v1 (.arrow r m a b) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ1 Γ2 v2 a →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.app v1 v2) b) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {a : Ty tv (d + i)},
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.arrow r Modality.any a a) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.fix v0) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tVal h1, hinv', hty'⟩
  · intro Γ0 Γ1 Γ2 v1 v2 r m a b hle ih1 ih2 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
    simp only [Bool.and_eq_true] at hna'
    have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
    simp only [Bool.and_eq_true] at hnb'
    have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      exact ⟨hwf, hlo, hn'.1⟩
    obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna'.1 hnb'.1 hΓ hinv hsafe1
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
    obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid Γ_mid' (ctxDelGap n j Γ1)
      (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb'.2 hgap hinv1 hsafe2
    exact ⟨Γ_out', Typing.tApp h1 h2 hle, hinv2, hty2⟩
  · intro _ _ _ _ _ ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tFix h1, hinv', hty'⟩


/-- `vPair` transported into `SubstBaseGoal`. -/
theorem substBase_vPair {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {v1 v2 : Val tv (d + i) (n + 1 + j)}
    {a b : Ty tv (d + i)}
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v1 a)
    (ih2 : SubstBaseGoal Δ i j v a₀ a_gap Γ1 Γ2 v2 b) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.pair v1 v2) (.prod a b) := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
        notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
    simp only [Bool.and_eq_true] at hn'
    exact ⟨hwf, hlo, hn'.1⟩
  obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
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
  obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid Γ_mid' (ctxDelGap n j Γ1)
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb'.2 hgap hinv1 hsafe2
  exact ⟨Γ_out', Typing.vPair h1 h2, hinv2, hty2⟩

/-- `vInl` / `vInr` / `vRoll` transported into `SubstBaseGoal`. -/
theorem substBase_vInl_vInr_vRoll {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {a b : Ty tv (d + i)},
      Kinding Δ b .type → SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 a →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.inl v0 b) (.sum a b)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {a b : Ty tv (d + i)},
      Kinding Δ a .type → SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 b →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.inr a v0) (.sum a b)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {body : Ty (tv + 1) (d + i)},
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (body.instTV (.mu body)) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.roll body v0) (.mu body)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ hk ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vInl h1 hk, hinv', hty'⟩
  · intro _ _ _ _ _ hk ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vInr h1 hk, hinv', hty'⟩
  · intro _ _ _ _ ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.vRoll h1, hinv', hty'⟩


/-- `tNew` / `tGet` / `tReplace` transported into `SubstBaseGoal`. -/
theorem substBase_refs_simple {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)}
      {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      (tyMod Δ a).lower = .l0 → Kinding Δ a .type → a.wfAt r = true →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 a →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.refNew r v0) (.ref r Modality.aff a)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {mRef : Modality}
      {v0 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Upper.le .u1 mRef.upper = true → Upper.le .uomega (tyMod Δ a).upper = true →
      Kinding Δ a .type →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r mRef a) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.get v0) a) ∧
    (∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)}
      {v1 v2 : Val tv (d + i) (n + 1 + j)} {a : Ty tv (d + i)},
      Kinding Δ a .type →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v1 (.ref r Modality.aff a) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ1 Γ2 v2 a →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.replace v1 v2) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ hlow hk hwa ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', h1, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tNew hlow hk hwa h1, hinv', hty'⟩
  · intro _ _ _ _ _ _ h1 h2 hk ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hv, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tGet h1 h2 hk hv, hinv', hty'⟩
  · intro Γ0 Γ1 Γ2 r v1 v2 a hk ih1 ih2 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    have hna' : noAbsurdTerm v1 && noAbsurdTerm v2 = true := hna
    simp only [Bool.and_eq_true] at hna'
    have hnb' : notBorrowedTerm (gapPos n j) v1 && notBorrowedTerm (gapPos n j) v2 = true := hnb
    simp only [Bool.and_eq_true] at hnb'
    have hsafe1 : SubstSafe i j v Γ_in_base v1 := by
      intro z hz
      obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
      have hn' : notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v1 &&
          notBorrowedTerm ⟨j + 1 + z.val, by omega⟩ v2 = true := hn
      simp only [Bool.and_eq_true] at hn'
      exact ⟨hwf, hlo, hn'.1⟩
    obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna'.1 hnb'.1 hΓ hinv hsafe1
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
    obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid Γ_mid' (ctxDelGap n j Γ1)
      (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb'.2 hgap hinv1 hsafe2
    exact ⟨Γ_out', Typing.tReplace hk h1 h2, hinv2, hty2⟩


/-! ## Section 2c — `setMod` building blocks & the recorded `consumeTransport` obstruction

`typing_val_consumeTransport` (B-a) needs two ingredients:

1. **Unused-slot modality replacement.**  For a slot `z` with `hasFreeVar z t = false` one wants to
   overwrite `z`'s modality with an arbitrary `m_cur` in *both* contexts.  For a value `t` this is
   representable, but `vLam`'s body is an `Expr` (`= Term .expr`), so the `vLam` case must re-type
   the body at the dead-`z` context — i.e. the lemma has to be stated for **all sorts**, making it a
   full context-weakening-at-an-unused-slot lemma (34 cases with the `tLet`/`tSplit`/`tCase`/
   `tBorrow*` binder machinery), not the ~10 value rules.  The `setMod` commutation blocks below are
   the reusable bottom layer for it.

2. **Modality transport direction.**  `typing_modMorphism` moves a typing to an *earlier* input
   context and returns the output only up to `CtxWkMod`.  The needed `modWk` facts are recorded
   below: the **input** side is available for live `z` (`modWk ⟨l0,uomega⟩ ⟨l1,uomega⟩ = true`), but
   the **output** side is *not* (`hv₀` discharges `Γ₀_mid z` to `⟨l0,uomega⟩` while `t`'s `tSub`
   may raise `Γ_mid_base z` back to `⟨l1,uomega⟩`, and `modWk ⟨l1,uomega⟩ ⟨l0,uomega⟩ = false`),
   so `typing_modMorphism` cannot target `Γ_mid_base` exactly. -/

/-- `setMod` twice at the same slot collapses to the last write. -/
theorem ctx_setMod_self_self {tv d n : Nat} (Γ : Ctx tv d n) (z : Fin n) (m m' : Modality) :
    Ctx.setMod (Ctx.setMod Γ z m) z m' = Ctx.setMod Γ z m' := by
  apply Ctx.ext; intro w
  by_cases hzw : z = w
  · subst hzw; simp only [ctx_setMod_get_self]
  · rw [ctx_setMod_get_ne _ _ hzw m', ctx_setMod_get_ne _ _ hzw m]
    exact (ctx_setMod_get_ne _ _ hzw m').symm

/-- `CtxLe` is stable under `setMod` at the same slot with the same modality. -/
theorem ctxLe_setMod {tv d n : Nat} {Γ₁ Γ₂ : Ctx tv d n} (h : CtxLe Γ₁ Γ₂) (z : Fin n)
    (m : Modality) : CtxLe (Ctx.setMod Γ₁ z m) (Ctx.setMod Γ₂ z m) :=
  fun w => by
    by_cases hzw : z = w
    · subst hzw
      obtain ⟨hty, hlo, _⟩ := h z
      refine ⟨?_, ?_, ?_⟩
      · rw [ctx_setMod_ty, ctx_setMod_ty]; exact hty
      · rw [ctx_setMod_loans, ctx_setMod_loans]; exact hlo
      · rw [ctx_setMod_get_self, ctx_setMod_get_self]
        exact mod_le_refl m
    · rw [ctx_setMod_get_ne _ _ hzw m, ctx_setMod_get_ne _ _ hzw m]
      exact h w

/-- Input-side transport is available for a live (`uomega`) slot. -/
theorem modWk_input_l1_uomega : modWk (⟨.l0, .uomega⟩ : Modality) ⟨.l1, .uomega⟩ = true := by
  decide

/-- **Output-side transport obstruction** (machine-checked): `hv₀` discharges the base output slot
    (`use ⟨l1,uomega⟩ = ⟨l0,uomega⟩`), while `t`'s `tSub` may raise it back to `⟨l1,uomega⟩`; then
    `modWk (Γ_mid_base z) (Γ₀_mid z)` is false, so the output cannot be pinned to `Γ_mid_base`. -/
theorem modWk_output_blocked :
    modStep (⟨.l0, .uomega⟩ : Modality) ⟨.l1, .uomega⟩ = true ∧
      modWk (⟨.l1, .uomega⟩ : Modality) ⟨.l0, .uomega⟩ = false := by decide

end Irinquia.Proofs

/-! ## Section 4 — QTT-split substitution: the erased (`u0`) gap

The single `SubstInvGen` invariant conflates three QTT regimes.  We split it into three
independent theorems, dispatched on `m.upper`.  This section proves the `u0` regime: an erased
gap entry is never *used*, so the substituted value is syntactically irrelevant
(`hasFreeVar 0 t = false`) and the whole step is a pure renaming inversion. -/

namespace Irinquia.Proofs

theorem bool_or_true_left {a b : Bool} (h : a = true) : (a || b) = true := by
  rw [h]; rfl

theorem bool_or_true_right {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a <;> simp [h]

/-- `liftSubTerm` of a variable substitution is a `liftRen`-shifted variable substitution. -/
theorem liftSubTerm_var_ren {tv d : Nat} {n k : Nat} (τ : Fin n → Fin k) :
    liftSubTerm (fun i => ((Term.var (τ i)) : Val tv d k)) =
      (fun i => ((Term.var (liftRen τ i)) : Val tv d (k + 1))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact shiftVTerm_var (τ j)

/-- Region-lifted companion of `liftSubTerm_var_ren`. -/
theorem liftSubTermR_var_ren {tv d : Nat} {n k : Nat} (τ : Fin n → Fin k) :
    liftSubTermR (fun i => ((Term.var (τ i)) : Val tv d k)) =
      (fun i => ((Term.var (liftRen τ i)) : Val tv (d + 1) (k + 1))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      show shiftRTerm (shiftVTerm ((Term.var (τ j)) : Val tv d k))
        = ((Term.var (liftRen τ (Fin.succ j))) : Val tv (d + 1) (k + 1))
      rw [shiftVTerm_var]
      rfl

/-! ### Renaming composition and substitution commutation -/

theorem liftRen_comp {n m k : Nat} (τ : Fin n → Fin m) (ρ : Fin m → Fin k) :
    (fun x : Fin (n + 1) => liftRen ρ (liftRen τ x)) = liftRen (fun i => ρ (τ i)) := by
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Renaming composition: two successive renamings compose. -/
theorem renTerm_renTerm : ∀ {s : TermSort} {tv d n m k : Nat} (t : Term s tv d n)
    (τ : Fin n → Fin m) (ρ : Fin m → Fin k),
    renTerm ρ (renTerm τ t) = renTerm (fun i => ρ (τ i)) t
  | _, _, _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, _, _, .unit, _, _ => rfl
  | _, _, _, _, _, _, .loc _ _, _, _ => rfl
  | _, _, _, _, _, _, .algPass _ _ _ _, _, _ => rfl
  | _, _, _, _, _, _, .algAct _ _ _ _ _, _, _ => rfl
  | _, _, _, _, _, _, .lam _ _ _ e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .pair v1 v2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v1 τ ρ, renTerm_renTerm v2 τ ρ]
  | _, _, _, _, _, _, .inl v _, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .inr _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .roll _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .val v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .app v1 v2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v1 τ ρ, renTerm_renTerm v2 τ ρ]
  | _, _, _, _, _, _, .letIn e1 e2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm e1 τ ρ, renTerm_renTerm e2 (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .split v e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ, renTerm_renTerm e (liftRen (liftRen τ)) (liftRen (liftRen ρ)),
        liftRen_comp, liftRen_comp]
  | _, _, _, _, _, _, .case v e1 e2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ, renTerm_renTerm e1 (liftRen τ) (liftRen ρ),
        renTerm_renTerm e2 (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .unroll v e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ, renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .fix v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .absurd _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .borrowLocal _ _ e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .borrowOuter _ _ _ e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .refNew _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .get v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .replace v1 v2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v1 τ ρ, renTerm_renTerm v2 τ ρ]
  | _, _, _, _, _, _, .reborrow _ _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .reborrowNested _ _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .toDyn _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .projRef _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ]
  | _, _, _, _, _, _, .splitRef v e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ, renTerm_renTerm e (liftRen (liftRen τ)) (liftRen (liftRen ρ)),
        liftRen_comp, liftRen_comp]
  | _, _, _, _, _, _, .caseRef v e1 e2, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm v τ ρ, renTerm_renTerm e1 (liftRen τ) (liftRen ρ),
        renTerm_renTerm e2 (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .withAlgPass _ vAlg e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm vAlg τ ρ, renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .withAlgAct _ vAlg e, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm vAlg τ ρ, renTerm_renTerm e (liftRen τ) (liftRen ρ), liftRen_comp]
  | _, _, _, _, _, _, .resume vK _ v, τ, ρ => by
      simp only [renTerm]
      rw [renTerm_renTerm vK τ ρ, renTerm_renTerm v τ ρ]

/-- **A renaming that retracts a variable substitution inverts it.**  If `ρ` retracts `τ` on every
    variable occurring free in `t`, then renaming by `ρ` after substituting `.var ∘ τ` returns `t`. -/
theorem renTerm_subTerm_var_ren : ∀ {s : TermSort} {tv d : Nat} {n k : Nat}
    (t : Term s tv d n) (τ : Fin n → Fin k) (ρ : Fin k → Fin n),
    (∀ x : Fin n, hasFreeVar x t = true → ρ (τ x) = x) →
    renTerm ρ (subTerm (fun i => ((Term.var (τ i)) : Val tv d k)) t) = t
  | _, _, _, _, _, .var y, τ, ρ, h => by
      simp only [subTerm, renTerm]
      exact congrArg Term.var (h y (by
        simp only [hasFreeVar]
        exact Nat.beq_eq.mpr rfl))
  | _, _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, _, .loc _ _, _, _, _ => rfl
  | _, _, _, _, _, .algPass _ _ _ _, _, _, _ => rfl
  | _, _, _, _, _, .algAct _ _ _ _ _, _, _, _ => rfl
  | _, _, _, n, _, .lam _ _ _ e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j hx]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, n, _, .pair v1 v2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v1 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      have h2 : ∀ x : Fin n, hasFreeVar x v2 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_right hx)
      rw [renTerm_subTerm_var_ren v1 τ ρ h1, renTerm_subTerm_var_ren v2 τ ρ h2]
  | _, _, _, _, _, .inl v _, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .inr _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .roll _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .val v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, n, _, .app v1 v2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v1 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      have h2 : ∀ x : Fin n, hasFreeVar x v2 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_right hx)
      rw [renTerm_subTerm_var_ren v1 τ ρ h1, renTerm_subTerm_var_ren v2 τ ρ h2]
  | _, _, _, n, _, .letIn e1 e2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x e1 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren e1 τ ρ h1]
      rw [liftSubTermR_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e2 = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e2 (liftRen τ) (liftRen ρ) hs]
  | _, _, _, n, _, .split v e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren v τ ρ h1]
      rw [liftSubTerm_var_ren, liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1 + 1), hasFreeVar x e = true →
          liftRen (liftRen ρ) (liftRen (liftRen τ) x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ y =>
            cases y using Fin.cases with
            | zero => rfl
            | succ j =>
                show (ρ (τ j)).succ.succ = j.succ.succ
                rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen (liftRen τ)) (liftRen (liftRen ρ)) hs]
  | _, _, _, n, _, .case v e1 e2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left (bool_or_true_left hx))
      rw [renTerm_subTerm_var_ren v τ ρ h1]
      rw [liftSubTerm_var_ren]
      have hs1 : ∀ x : Fin (n + 1), hasFreeVar x e1 = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_left (bool_or_true_right hx))]
      have hs2 : ∀ x : Fin (n + 1), hasFreeVar x e2 = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e1 (liftRen τ) (liftRen ρ) hs1,
        renTerm_subTerm_var_ren e2 (liftRen τ) (liftRen ρ) hs2]
  | _, _, _, n, _, .unroll v e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren v τ ρ h1]
      rw [liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, _, _, .fix v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .absurd _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, n, _, .borrowLocal bk y e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [h y (bool_or_true_left (Nat.beq_eq.mpr rfl))]
      rw [liftSubTermR_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, n, _, .borrowOuter _ _ y e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [h y (bool_or_true_left (Nat.beq_eq.mpr rfl))]
      rw [liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, _, _, .refNew _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .get v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, n, _, .replace v1 v2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v1 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      have h2 : ∀ x : Fin n, hasFreeVar x v2 = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_right hx)
      rw [renTerm_subTerm_var_ren v1 τ ρ h1, renTerm_subTerm_var_ren v2 τ ρ h2]
  | _, _, _, _, _, .reborrow _ _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .reborrowNested _ _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .toDyn _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, _, _, .projRef _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_var_ren v τ ρ h]
  | _, _, _, n, _, .splitRef v e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren v τ ρ h1]
      rw [liftSubTerm_var_ren, liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1 + 1), hasFreeVar x e = true →
          liftRen (liftRen ρ) (liftRen (liftRen τ) x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ y =>
            cases y using Fin.cases with
            | zero => rfl
            | succ j =>
                show (ρ (τ j)).succ.succ = j.succ.succ
                rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen (liftRen τ)) (liftRen (liftRen ρ)) hs]
  | _, _, _, n, _, .caseRef v e1 e2, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left (bool_or_true_left hx))
      rw [renTerm_subTerm_var_ren v τ ρ h1]
      rw [liftSubTerm_var_ren]
      have hs1 : ∀ x : Fin (n + 1), hasFreeVar x e1 = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_left (bool_or_true_right hx))]
      have hs2 : ∀ x : Fin (n + 1), hasFreeVar x e2 = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e1 (liftRen τ) (liftRen ρ) hs1,
        renTerm_subTerm_var_ren e2 (liftRen τ) (liftRen ρ) hs2]
  | _, _, _, n, _, .withAlgPass _ vAlg e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x vAlg = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren vAlg τ ρ h1]
      rw [liftSubTerm_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, n, _, .withAlgAct _ vAlg e, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x vAlg = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      rw [renTerm_subTerm_var_ren vAlg τ ρ h1]
      rw [liftSubTermR_var_ren]
      have hs : ∀ x : Fin (n + 1), hasFreeVar x e = true → liftRen ρ (liftRen τ x) = x := by
        intro x hx
        cases x using Fin.cases with
        | zero => rfl
        | succ j =>
            show (ρ (τ j)).succ = j.succ
            rw [h j (bool_or_true_right hx)]
      rw [renTerm_subTerm_var_ren e (liftRen τ) (liftRen ρ) hs]
  | _, _, _, n, _, .resume vK _ v, τ, ρ, h => by
      simp only [subTerm, renTerm]
      have h1 : ∀ x : Fin n, hasFreeVar x vK = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_left hx)
      have h2 : ∀ x : Fin n, hasFreeVar x v = true → ρ (τ x) = x :=
        fun x hx => h x (bool_or_true_right hx)
      rw [renTerm_subTerm_var_ren vK τ ρ h1, renTerm_subTerm_var_ren v τ ρ h2]

/-! ### `renTerm`/`subTerm` commutation with a last-index hole -/

/-- A renaming commutes with `shiftVTerm`. -/
theorem renTerm_shiftVTerm {tv d : Nat} {m k : Nat} (w : Val tv d m) (ρ : Fin m → Fin k) :
    renTerm (liftRen ρ) (shiftVTerm w) = shiftVTerm (renTerm ρ w) := by
  show renTerm (liftRen ρ) (renTerm (Fin.succ : Fin m → Fin (m + 1)) w)
    = renTerm (Fin.succ : Fin k → Fin (k + 1)) (renTerm ρ w)
  rw [renTerm_renTerm, renTerm_renTerm]
  rfl

/-- `renTerm`/`liftSubTerm` compatibility. -/
theorem renTerm_liftSubTerm {tv d : Nat} {n m k : Nat} (σ : Fin n → Val tv d m)
    (ρ : Fin m → Fin k) :
    (fun i : Fin (n + 1) => renTerm (liftRen ρ) (liftSubTerm σ i))
      = liftSubTerm (fun i => renTerm ρ (σ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact renTerm_shiftVTerm (σ j) ρ

/-- `renTerm`/`liftSubTermR` compatibility. -/
theorem renTerm_liftSubTermR {tv d : Nat} {n m k : Nat} (σ : Fin n → Val tv d m)
    (ρ : Fin m → Fin k) :
    (fun i : Fin (n + 1) => renTerm (liftRen ρ) (liftSubTermR σ i))
      = liftSubTermR (fun i => renTerm ρ (σ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      show renTerm (liftRen ρ) (renTermR (Fin.succ : Fin d → Fin (d + 1)) (shiftVTerm (σ j)))
        = renTermR (Fin.succ : Fin d → Fin (d + 1)) (shiftVTerm (renTerm ρ (σ j)))
      rw [← renTermR_renTerm]
      exact congrArg (fun Y => renTermR (Fin.succ : Fin d → Fin (d + 1)) Y)
        (renTerm_shiftVTerm (σ j) ρ)

/-- **`renTerm` commutes with `subTerm`** when the substitution is a variable substitution on all
    but its *last* index, and that last index is unused. -/
theorem renTerm_subTerm_last : ∀ {s : TermSort} {tv d : Nat} {n m k : Nat}
    (t : Term s tv d (n + 1)) (σ : Fin (n + 1) → Val tv d m) (τ : Fin n → Fin m)
    (ρ : Fin m → Fin k),
    (∀ i : Fin n, σ (Fin.castSucc i) = .var (τ i)) →
    hasFreeVar (Fin.last n) t = false →
    renTerm ρ (subTerm σ t) = subTerm (fun i => renTerm ρ (σ i)) t
  | _, tv, d, n, m, _, .var _, _, _, _, _, _ => rfl
  | _, tv, d, n, m, _, .unit, _, _, _, _, _ => rfl
  | _, tv, d, n, m, _, .loc _ _, _, _, _, _, _ => rfl
  | _, tv, d, n, m, _, .algPass _ _ _ _, _, _, _, _, _ => rfl
  | _, tv, d, n, m, _, .algAct _ _ _ _ _, _, _, _, _, _ => rfl
  | _, tv, d, n, m, _, .lam _ _ _ e, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      have hσ' : ∀ i : Fin (n + 1), liftSubTerm σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftVTerm (σ (Fin.castSucc j)) = ((Term.var ((τ j).succ)) : Val tv d (m + 1))
            rw [hσ j]
            rfl
      have hfree' : hasFreeVar (Fin.last (n + 1)) e = false := hfree
      rw [renTerm_subTerm_last e (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hfree',
        renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .pair v1 v2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v1 σ τ ρ hσ hf1, renTerm_subTerm_last v2 σ τ ρ hσ hf2]
  | _, tv, d, n, m, _, .inl v _, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .inr _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .roll _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .val v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .app v1 v2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v1 σ τ ρ hσ hf1, renTerm_subTerm_last v2 σ τ ρ hσ hf2]
  | _, tv, d, n, m, _, .letIn e1 e2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last e1 σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTermR σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftRTerm (shiftVTerm (σ (Fin.castSucc j)))
              = ((Term.var ((τ j).succ)) : Val tv (d + 1) (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e2 (liftSubTermR σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_liftSubTermR]
  | _, tv, d, n, m, _, .split v e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1 + 1),
          liftSubTerm (liftSubTerm σ) (Fin.castSucc i) = .var (liftRen (liftRen τ) i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ l =>
                show shiftVTerm (shiftVTerm (σ (Fin.castSucc l)))
                  = ((Term.var ((τ l).succ.succ)) : Val tv d (m + 1 + 1))
                rw [hσ l]
                rfl
      rw [renTerm_subTerm_last e (liftSubTerm (liftSubTerm σ)) (liftRen (liftRen τ))
            (liftRen (liftRen ρ)) hσ' hf2, renTerm_liftSubTerm, renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .case v e1 e2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTerm σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftVTerm (σ (Fin.castSucc j)) = ((Term.var ((τ j).succ)) : Val tv d (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e1 (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_subTerm_last e2 (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf3,
        renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .unroll v e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTerm σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftVTerm (σ (Fin.castSucc j)) = ((Term.var ((τ j).succ)) : Val tv d (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .fix v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .absurd _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .borrowLocal bk y e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      cases y using Fin.lastCases with
      | last =>
          have h2 : ((Fin.last n).val == (Fin.last n).val) = true := Nat.beq_eq.mpr rfl
          rw [h2] at hf1
          exact Bool.noConfusion hf1
      | cast i =>
          have hy : σ (Fin.castSucc i) = .var (τ i) := hσ i
          simp only [subTerm, renTerm, hy]
          have hσ' : ∀ j : Fin (n + 1), liftSubTermR σ (Fin.castSucc j) = .var (liftRen τ j) := by
            intro j
            cases j using Fin.cases with
            | zero => rfl
            | succ l =>
                show shiftRTerm (shiftVTerm (σ (Fin.castSucc l)))
                  = ((Term.var ((τ l).succ)) : Val tv (d + 1) (m + 1))
                rw [hσ l]
                rfl
          rw [renTerm_subTerm_last e (liftSubTermR σ) (liftRen τ) (liftRen ρ) hσ' hf2,
            renTerm_liftSubTermR]
  | _, tv, d, n, m, _, .borrowOuter _ _ y e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      cases y using Fin.lastCases with
      | last =>
          have h2 : ((Fin.last n).val == (Fin.last n).val) = true := Nat.beq_eq.mpr rfl
          rw [h2] at hf1
          exact Bool.noConfusion hf1
      | cast i =>
          have hy : σ (Fin.castSucc i) = .var (τ i) := hσ i
          simp only [subTerm, renTerm, hy]
          have hσ' : ∀ j : Fin (n + 1), liftSubTerm σ (Fin.castSucc j) = .var (liftRen τ j) := by
            intro j
            cases j using Fin.cases with
            | zero => rfl
            | succ l =>
                show shiftVTerm (σ (Fin.castSucc l))
                  = ((Term.var ((τ l).succ)) : Val tv d (m + 1))
                rw [hσ l]
                rfl
          rw [renTerm_subTerm_last e (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf2,
            renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .refNew _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .get v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .replace v1 v2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v1 σ τ ρ hσ hf1, renTerm_subTerm_last v2 σ τ ρ hσ hf2]
  | _, tv, d, n, m, _, .reborrow _ _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .reborrowNested _ _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .toDyn _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .projRef _ v, σ, τ, ρ, hσ, hfree => by
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hfree]
  | _, tv, d, n, m, _, .splitRef v e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1 + 1),
          liftSubTerm (liftSubTerm σ) (Fin.castSucc i) = .var (liftRen (liftRen τ) i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ l =>
                show shiftVTerm (shiftVTerm (σ (Fin.castSucc l)))
                  = ((Term.var ((τ l).succ.succ)) : Val tv d (m + 1 + 1))
                rw [hσ l]
                rfl
      rw [renTerm_subTerm_last e (liftSubTerm (liftSubTerm σ)) (liftRen (liftRen τ))
            (liftRen (liftRen ρ)) hσ' hf2, renTerm_liftSubTerm, renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .caseRef v e1 e2, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last v σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTerm σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftVTerm (σ (Fin.castSucc j)) = ((Term.var ((τ j).succ)) : Val tv d (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e1 (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_subTerm_last e2 (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf3,
        renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .withAlgPass _ vAlg e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last vAlg σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTerm σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftVTerm (σ (Fin.castSucc j)) = ((Term.var ((τ j).succ)) : Val tv d (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e (liftSubTerm σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_liftSubTerm]
  | _, tv, d, n, m, _, .withAlgAct _ vAlg e, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last vAlg σ τ ρ hσ hf1]
      have hσ' : ∀ i : Fin (n + 1), liftSubTermR σ (Fin.castSucc i) = .var (liftRen τ i) := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            show shiftRTerm (shiftVTerm (σ (Fin.castSucc j)))
              = ((Term.var ((τ j).succ)) : Val tv (d + 1) (m + 1))
            rw [hσ j]
            rfl
      rw [renTerm_subTerm_last e (liftSubTermR σ) (liftRen τ) (liftRen ρ) hσ' hf2,
        renTerm_liftSubTermR]
  | _, tv, d, n, m, _, .resume vK _ v, σ, τ, ρ, hσ, hfree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at hfree
      obtain ⟨hf1, hf2⟩ := hfree
      simp only [subTerm, renTerm]
      rw [renTerm_subTerm_last vK σ τ ρ hσ hf1, renTerm_subTerm_last v σ τ ρ hσ hf2]

/-! ### Inverting `subTerm0` for an erased binder -/

/-- Delete index `0` of `Fin (n+2)` (used only for `n ≥ 1`, where the junk index exists). -/
def skipZero {n : Nat} (i : Fin (n + 2)) : Fin (n + 1) :=
  Fin.cases (Fin.last n) (fun j => j) i

theorem skipZero_succ {n : Nat} (j : Fin (n + 1)) : skipZero (Fin.succ j) = j := rfl

/-- **The erased binder is syntactically vacuous**: if `0` is not free in `t`, then substituting
    `v` for `0` is a pure renaming, so renaming by `Fin.succ` inverts it. -/
theorem renTerm_succ_subTerm0_of_not_free {tv d n : Nat} {s : TermSort}
    {t : Term s tv d (n + 1)} {v : Val tv d n}
    (h : hasFreeVar (0 : Fin (n + 1)) t = false) :
    renTerm (Fin.succ : Fin n → Fin (n + 1)) (subTerm0 v t) = t := by
  cases n with
  | zero =>
      -- `t : Term s tv d 1` has no free variables at all: use the last-index commutation lemma.
      have hsub : subTerm0 v t = subTerm (fun _ => v) t := by
        refine subTerm_congr t 0 (Fin.cases v (fun i => .var i)) (fun _ => v) h ?_
        intro k _
        cases k using Fin.cases with
        | zero => rfl
        | succ j => exact j.elim0
      rw [hsub]
      have hcomm := renTerm_subTerm_last (n := 0) (m := 0) (k := 1) t (fun _ => v)
        (Fin.elim0) (Fin.succ : Fin 0 → Fin 1) (fun i => i.elim0) (by
          simpa only [Fin.last_zero] using h)
      rw [hcomm]
      have hcongr : subTerm (fun i => renTerm (Fin.succ : Fin 0 → Fin 1) ((fun _ => v) i)) t
          = subTerm (fun i => (Term.var i : Val tv d 1)) t := by
        refine subTerm_congr t 0 _ _ h ?_
        intro k hk
        exact absurd (Fin.ext (by omega : k.val = 0)) hk
      rw [hcongr, subTerm_varTerm]
  | succ m =>
      have hcongr : subTerm0 v t
          = subTerm (fun i => ((Term.var (skipZero i)) : Val tv d (m + 1))) t := by
        refine subTerm_congr t 0 (Fin.cases v (fun j => .var j))
          (fun i => ((Term.var (skipZero i)) : Val tv d (m + 1))) h ?_
        intro k hk
        cases k using Fin.cases with
        | zero => exact absurd rfl hk
        | succ j => rfl
      rw [hcongr]
      rw [renTerm_subTerm_var_ren t skipZero (Fin.succ : Fin (m + 1) → Fin (m + 2)) (by
        intro x hx
        cases x using Fin.cases with
        | zero => exact absurd hx (by rw [h]; exact Bool.noConfusion)
        | succ j => rfl)]

/-- **Substitution at an erased (`u0`) gap modality.**  The gap entry is never used, so the
    substituted value is irrelevant and the whole step is a `typing_ren_inv` inversion. -/
theorem typing_subst_u0 {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {v : Val tv d n} {t : Term s tv d (n + 1)}
    {a b : Ty tv d} {m m_out : Modality}
    (_hv : Typing Δ Γ_in v a Γ_mid)
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_mid) t b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hna : noAbsurdTerm t = true)
    (hm : m.upper = .u0)
    (hzero : m.upper = .u0 → Γ_mid = Γ_in) :
    Typing Δ Γ_in (subTerm0 v t) b Γ_out := by
  have hfree : hasFreeVar (0 : Fin (n + 1)) t = false :=
    typing_noAbsurd_u0_not_free hna ht 0 hm
  have hren : t = renTerm (Fin.succ : Fin n → Fin (n + 1)) (subTerm0 v t) :=
    (renTerm_succ_subTerm0_of_not_free hfree).symm
  have h := typing_ren_inv t ht (Fin.succ : Fin n → Fin (n + 1))
    (fun _ _ hc => Fin.succ_inj.mp hc) hren
  rwa [ctxPull_succ_extend, ctxPull_succ_extend, hzero hm] at h


/-! ### Section 4b — The `uomega` regime: modality-grid facts

In the `uomega` regime (`m.upper = .uomega`) the gap entry is *used*, possibly many times, and so
is the value `v`; the accounting of the substitution theorem rests on the following grid facts, all
machine-checked on the 6-element contract lattice `Lower × Upper`:

* **`vVar(gap)`** — consuming a `uomega` slot yields exactly `⟨l0, uomega⟩`
  (`use_of_upper_uomega`), and `⟨l0, uomega⟩` is below *every* modality
  (`modality_le_l0_uomega`): this single `Modality.le` is the closing `tSub` step of the case.
* **`vVar(outer)`** — consumption is `modWk`-stable (`mod_wk_use`) and never raises the upper bound
  (`use_upper_le`, `Proofs.TypingMorph`), so a slot that is `uomega` in `Γ_in` is still `uomega`
  in every earlier state `Γ_cur` (`mod_wk_uomega_upper`); consequently `v` never consumes a `u1`
  slot (`use_u1_of_leftover_u0`).
* **`tSub` / branch joins** — a `uomega` target of a `modStep` has a `uomega` source
  (`mod_step_uomega_upper`), so delaying `tSub` to the end of the case is sound, and joining live
  leftovers keeps `uomega` (`Upper.join .uomega _`).

`uomega_grid` collects the table in one `decide`-checked statement. -/

/-- Consuming a `uomega` slot yields exactly `⟨l0, uomega⟩`. -/
theorem use_of_upper_uomega {m : Modality} (h : m.upper = .uomega) :
    Modality.use m = some ⟨.l0, .uomega⟩ := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;>
    (first
      | (exfalso; revert h; decide)
      | rfl)

/-- A `u0` leftover always comes from a `u1` slot: consuming a slot never turns a `u1` obligation
    into a `uomega` one, so a value whose slots are all `uomega` never consumes a `u1` slot. -/
theorem use_u1_of_leftover_u0 {m m' : Modality} (h : Modality.use m = some m')
    (hm' : m'.upper = .u0) : m.upper = .u1 := by
  obtain ⟨l, u⟩ := m
  cases u with
  | u0 =>
      simp only [Modality.use] at h
      exact absurd h (by simp)
  | u1 => rfl
  | uomega =>
      have h2 : m' = ⟨.l0, .uomega⟩ := Option.some.inj (show (some m' : Option Modality)
        = some ⟨.l0, .uomega⟩ from h.symm)
      subst h2
      exact absurd hm' (by decide)

/-- `⟨l0, uomega⟩` is below every modality — the closing `tSub` step of the `uomega` case. -/
theorem modality_le_l0_uomega (m : Modality) :
    Modality.le (⟨.l0, .uomega⟩ : Modality) m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

/-- A `uomega` target of a consumption/weakening step has a `uomega` source: `tSub` can never
    fabricate a `uomega` obligation out of a `u1`/`u0` slot. -/
theorem mod_step_uomega_upper {m m' : Modality} (h : modStep m m' = true)
    (hu : m'.upper = .uomega) : m.upper = .uomega := by
  obtain ⟨l, u⟩ := m
  obtain ⟨l', u'⟩ := m'
  revert h hu
  cases l <;> cases u <;> cases l' <;> cases u' <;>
    (intro h hu
     first
      | (exfalso; revert hu; decide)
      | (exfalso; revert h; decide)
      | rfl)

/-- **`modWk` into a `uomega` slot forces a `uomega` source**: every earlier state `Γ_cur` keeps
    the `uomega` upper bound of a slot that is `uomega` in `Γ_in`. -/
theorem mod_wk_uomega_upper {m₁ m : Modality} (h : modWk m₁ m = true)
    (hu : m.upper = .uomega) : m₁.upper = .uomega := by
  have halive := mod_wk_alive h (by rw [hu]; decide)
  exact mod_step_uomega_upper halive.1 hu

/-- **Consumption commutes with `modWk`** (the `vVar`-step obligation): if `m₁` is an earlier state
    of `m` and `m`'s slot is consumed to `m'`, then `m₁`'s slot is consumed to some `m₁'` which is
    still an earlier state of `m'`. -/
theorem mod_wk_use {m₁ m m' : Modality} (hwk : modWk m₁ m = true)
    (hu : Modality.use m = some m') :
    ∃ m₁', Modality.use m₁ = some m₁' ∧ modWk m₁' m' = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  cases u with
  | u0 =>
      simp only [Modality.use] at hu
      exact absurd hu (by simp)
  | u1 =>
      have hm' : m' = ⟨.l0, .u0⟩ := Option.some.inj (show (some m' : Option Modality)
        = some ⟨.l0, .u0⟩ from hu.symm)
      subst hm'
      cases u₁ with
      | u0 =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .u0⟩, rfl, by decide⟩))
      | u1 =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .u0⟩, rfl, by decide⟩))
      | uomega =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .uomega⟩, rfl, by decide⟩))
  | uomega =>
      have hm' : m' = ⟨.l0, .uomega⟩ := Option.some.inj (show (some m' : Option Modality)
        = some ⟨.l0, .uomega⟩ from hu.symm)
      subst hm'
      cases u₁ with
      | u0 =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .u0⟩, rfl, by decide⟩))
      | u1 =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .uomega⟩, rfl, by decide⟩))
      | uomega =>
          cases l₁ <;> cases l <;>
            (first
              | (exfalso; revert hwk; decide)
              | (exact ⟨⟨.l0, .uomega⟩, rfl, by decide⟩))

/-- **`CtxWkMod` preserves `uomega` slots.** -/
theorem ctxWkMod_uomega_upper {tv d n : Nat} {Γ₁ Γ : Ctx tv d n} (h : CtxWkMod Γ₁ Γ)
    (z : Fin n) (hu : (Γ.get z).mod.upper = .uomega) : (Γ₁.get z).mod.upper = .uomega :=
  mod_wk_uomega_upper (h.mod z) hu

/-- **The `uomega` grid table, machine-checked.** -/
theorem uomega_grid :
    (∀ m : Modality, m.upper = .uomega → Modality.use m = some ⟨.l0, .uomega⟩) ∧
    (∀ m : Modality, Modality.le (⟨.l0, .uomega⟩ : Modality) m = true) ∧
    (∀ m m' : Modality, modStep m m' = true → m'.upper = .uomega → m.upper = .uomega) ∧
    (∀ m m' : Modality, Modality.use m = some m' → Upper.le m'.upper m.upper = true) ∧
    (∀ m m' : Modality, Modality.use m = some m' → m'.upper = .u0 → m.upper = .u1) ∧
    (Modality.le (⟨.l0, .uomega⟩ : Modality) ⟨.l1, .uomega⟩ = true) ∧
    (∀ u : Upper, u ≠ .u0 → Upper.join .uomega u = .uomega) ∧
    (Modality.use (⟨.l1, .u1⟩ : Modality) = some ⟨.l0, .u0⟩) ∧
    (Modality.use (⟨.l0, .u1⟩ : Modality) = some ⟨.l0, .u0⟩) :=
  ⟨fun m hm => use_of_upper_uomega (m := m) hm,
   modality_le_l0_uomega,
   fun m m' h1 h2 => mod_step_uomega_upper (m := m) (m' := m') h1 h2,
   fun m m' h1 => use_upper_le (m := m) (m' := m') h1,
   fun m m' h1 h2 => use_u1_of_leftover_u0 (m := m) (m' := m') h1 h2,
   by decide,
   fun u _ => by cases u <;> rfl,
   rfl,
   rfl⟩


/-! ### Section 4c — `uomega` substitution: gap-position plumbing & flat families

`SubstInvBase`/`SubstBaseGoal` (Section 2b) already carry the base-anchored invariant; this section
adds the `ctxInsGap`/`ctxDelGap` slot plumbing needed by `substBase_vVar`'s *outer* branch (the gap
sits at `gapPos n j`, so outer slot `z` reads position `outerPos n j z` in the base context and
`outerPos n (j+1) z` in the gap-extended context) and closes one more flat family (`tResume`). -/

/-- Writing the modality of `Ctx.extend` at a successor slot commutes with the extension. -/
theorem ctx_setMod_extend_succ {tv d m : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d m)
    (z : Fin m) (md : Modality) :
    Ctx.setMod (Ctx.extend b Γ) z.succ md = Ctx.extend b (Ctx.setMod Γ z md) := by
  apply Ctx.ext
  intro w
  cases w using Fin.cases with
  | zero =>
      rw [ctx_setMod_get_ne (m + 1) (Ctx.extend b Γ) (Fin.succ_ne_zero z) md, ctx_get_zero,
        ctx_get_zero]
  | succ k =>
      by_cases hzk : z = k
      · subst hzk
        rw [ctx_get_succ, ctx_setMod_get_self, ctx_setMod_get_self, ctx_get_succ]
      · have h1 : (Ctx.setMod (Ctx.extend b Γ) z.succ md).get k.succ
            = (Ctx.extend b Γ).get k.succ :=
          ctx_setMod_get_ne (m + 1) (Ctx.extend b Γ) (x := z.succ) (y := k.succ)
            (by intro hc; exact hzk (Fin.succ_inj.mp hc)) md
        have h2 : (Ctx.extend b (Γ.setMod z md)).get k.succ = (Ctx.setMod Γ z md).get k :=
          ctx_get_succ b (Ctx.setMod Γ z md) k
        have h3 : (Ctx.setMod Γ z md).get k = Γ.get k :=
          ctx_setMod_get_ne m Γ (x := z) (y := k) hzk md
        have h4 : (Ctx.extend b Γ).get k.succ = Γ.get k := ctx_get_succ b Γ k
        rw [h1, h2, h3, h4]

/-- Base slot `z` read *above* the gap insertion point `j`: position `j + 1 + z` inside
    `Fin (n + 1 + j)`.  This is the gap-skipping locator dual to `outerPos` (`Fin (n + j)`) for
    contexts that still carry the gap entry. -/
def gapOuterPos (n j : Nat) (z : Fin n) : Fin (n + 1 + j) := ⟨j + 1 + z.val, by omega⟩

/-- Low slot `k` (`< j`, i.e. *below* the gap) read in the gap-carrying context `Fin (n + 1 + j)`. -/
def gapLowPos (n j : Nat) (k : Fin j) : Fin (n + 1 + j) := ⟨k.val, by omega⟩

theorem gapLowPos_zero (n j : Nat) : gapLowPos n (j + 1) 0 = (0 : Fin (n + 1 + (j + 1))) := rfl

theorem gapLowPos_succ (n j : Nat) (k : Fin j) :
    gapLowPos n (j + 1) k.succ = (gapLowPos n j k).succ := by
  apply Fin.ext
  simp only [gapLowPos, Fin.val_succ]

theorem gapOuterPos_zero (n : Nat) (z : Fin n) :
    gapOuterPos n 0 z = (z.succ : Fin (n + 1)) := by
  apply Fin.ext
  simp only [gapOuterPos, Fin.val_succ]
  omega

theorem gapOuterPos_succ (n j : Nat) (z : Fin n) :
    gapOuterPos n (j + 1) z = (gapOuterPos n j z).succ := by
  apply Fin.ext
  simp only [gapOuterPos, Fin.val_succ]
  omega

/-- Unfolding of `ctxInsGap` at the empty insertion depth. -/
theorem ctxInsGap_zero {tv d n : Nat} (Γ : Ctx tv d n) (b : CtxEntry tv d) :
    ctxInsGap n 0 Γ b = Ctx.extend b Γ := rfl

/-- Unfolding of `ctxInsGap` one binder down. -/
theorem ctxInsGap_succ {tv d n j : Nat} (e : CtxEntry tv d) (Γ : Ctx tv d (n + j))
    (b : CtxEntry tv d) :
    ctxInsGap n (j + 1) (Ctx.extend e Γ) b = Ctx.extend e (ctxInsGap n j Γ b) := rfl

/-- Unfolding of `ctxDelGap` at the empty insertion depth. -/
theorem ctxDelGap_zero {tv d n : Nat} (e : CtxEntry tv d) (Γ : Ctx tv d n) :
    ctxDelGap n 0 (Ctx.extend e Γ) = Γ := rfl

/-- Unfolding of `ctxDelGap` one binder down. -/
theorem ctxDelGap_succ {tv d n j : Nat} (e : CtxEntry tv d) (Γ : Ctx tv d (n + 1 + j)) :
    ctxDelGap n (j + 1) (Ctx.extend e Γ) = Ctx.extend e (ctxDelGap n j Γ) := rfl

/-- **Reading an outer slot past the gap.**  The base slot `z` sits at `gapOuterPos n j z` in the
    gap-carrying context and at `outerPos n j z` in the gap-free one. -/
theorem ctxInsGap_get_outer {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) (z : Fin n),
      (ctxInsGap n j Γ b).get (gapOuterPos n j z) = Γ.get (outerPos n j z)
  | 0, Γ, b, z => by
      rw [gapOuterPos_zero, outerPos_zero, ctxInsGap_zero]
      rfl
  | j + 1, .extend e Γ, b, z => by
      rw [gapOuterPos_succ, outerPos_succ, ctx_get_succ]
      exact ctxInsGap_get_outer n j Γ b z

/-- **Reading an outer slot past the gap, gap-free side.**  Inverse direction of
    `ctxInsGap_get_outer` for the *deleted* context. -/
theorem ctxDelGap_get_outer {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)) (z : Fin n),
      (ctxDelGap n j Γ).get (outerPos n j z) = Γ.get (gapOuterPos n j z)
  | 0, .extend e Γ, z => by
      rw [outerPos_zero, gapOuterPos_zero, ctxDelGap_zero, ctx_get_succ]
  | j + 1, .extend e Γ, z => by
      rw [outerPos_succ, gapOuterPos_succ, ctx_get_succ, ctxDelGap_succ]
      exact ctxDelGap_get_outer n j Γ z

/-- **Reading a low slot below the gap.** -/
theorem ctxInsGap_get_low {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) (k : Fin j),
      (ctxInsGap n j Γ b).get (gapLowPos n j k) = Γ.get (lowPos n j k)
  | 0, _, _, k => Fin.elim0 k
  | j + 1, .extend e Γ, b, k => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k' =>
          rw [gapLowPos_succ, lowPos_succ, ctx_get_succ, ctxInsGap_succ, ctx_get_succ]
          exact ctxInsGap_get_low n j Γ b k'

/-- **Reading a low slot below the gap, gap-free side.** -/
theorem ctxDelGap_get_low {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)) (k : Fin j),
      (ctxDelGap n j Γ).get (lowPos n j k) = Γ.get (gapLowPos n j k)
  | 0, _, k => Fin.elim0 k
  | j + 1, .extend e Γ, k => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k' =>
          rw [lowPos_succ, gapLowPos_succ, ctx_get_succ, ctxDelGap_succ, ctx_get_succ]
          exact ctxDelGap_get_low n j Γ k'

/-- **Writing an outer slot commutes with gap deletion** (the `setMod` counterpart of
    `ctxDelGap_get_outer`): the outer slot of the deleted context is `outerPos n j z`, in the
    gap-carrying context it is `gapOuterPos n j z`. -/
theorem ctxDelGap_setMod_outer {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)) (z : Fin n) (md : Modality),
      ctxDelGap n j (Ctx.setMod Γ (gapOuterPos n j z) md)
        = Ctx.setMod (ctxDelGap n j Γ) (outerPos n j z) md
  | 0, .extend e Γ, z, md => by
      rw [gapOuterPos_zero, ctx_setMod_extend_succ, ctxDelGap_zero, ctxDelGap_zero,
        outerPos_zero]
  | j + 1, .extend e Γ, z, md => by
      rw [gapOuterPos_succ, ctx_setMod_extend_succ, ctxDelGap_succ, ctxDelGap_succ,
        outerPos_succ, ctx_setMod_extend_succ, ctxDelGap_setMod_outer n j Γ z md]

/-- **Gap insertion commutes with a lexical region shift.** -/
theorem ctxInsGap_shiftR {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d),
      ctxInsGap n j (Ctx.shiftR Γ) (entryShiftR b) = Ctx.shiftR (ctxInsGap n j Γ b)
  | 0, Γ, b => rfl
  | j + 1, .extend e Γ, b => by
      show Ctx.extend (entryShiftR e) (ctxInsGap n j (Ctx.shiftR Γ) (entryShiftR b))
          = Ctx.extend (entryShiftR e) (Ctx.shiftR (ctxInsGap n j Γ b))
      rw [ctxInsGap_shiftR n j Γ b]

/-- **Gap deletion commutes with a lexical region shift.** -/
theorem ctxDelGap_shiftR {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)),
      ctxDelGap n j (Ctx.shiftR Γ) = Ctx.shiftR (ctxDelGap n j Γ)
  | 0, .extend e Γ => rfl
  | j + 1, .extend e Γ => by
      show Ctx.extend (entryShiftR e) (ctxDelGap n j (Ctx.shiftR Γ))
          = Ctx.extend (entryShiftR e) (Ctx.shiftR (ctxDelGap n j Γ))
      rw [ctxDelGap_shiftR n j Γ]

/-- **Gap insertion commutes with region-`0` exit.** -/
theorem ctxInsGap_popLocal {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv (d + 1) (n + j)) (b : CtxEntry tv (d + 1)),
      ctxInsGap n j (Ctx.popLocal Γ) (entryPop b) = Ctx.popLocal (ctxInsGap n j Γ b)
  | 0, Γ, b => rfl
  | j + 1, .extend e Γ, b => by
      show Ctx.extend (entryPop e) (ctxInsGap n j (Ctx.popLocal Γ) (entryPop b))
          = Ctx.extend (entryPop e) (Ctx.popLocal (ctxInsGap n j Γ b))
      rw [ctxInsGap_popLocal n j Γ b]

/-- **Gap deletion commutes with region-`0` exit.** -/
theorem ctxDelGap_popLocal {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv (d + 1) (n + 1 + j)),
      ctxDelGap n j (Ctx.popLocal Γ) = Ctx.popLocal (ctxDelGap n j Γ)
  | 0, .extend e Γ => rfl
  | j + 1, .extend e Γ => by
      show Ctx.extend (entryPop e) (ctxDelGap n j (Ctx.popLocal Γ))
          = Ctx.extend (entryPop e) (Ctx.popLocal (ctxDelGap n j Γ))
      rw [ctxDelGap_popLocal n j Γ]

/-- **Gap-jump plumbing for `tLet`-style binders.**  Consing a head binder on both sides and then
    region-shifting is the same as inserting the (region-shifted) gap entry one step further up:
    this is exactly the `Γ_in_full` shape of a `tLet` body (`j ↦ j+1` with an extra `Ctx.shiftR`). -/
theorem ctxInsGap_extend_shiftR {tv d : Nat} (n : Nat) (j : Nat) (E : CtxEntry tv (d + 1))
    (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) :
    ctxInsGap n (j + 1) (Ctx.extend E (Ctx.shiftR Γ)) (entryShiftR b)
      = Ctx.extend E (Ctx.shiftR (ctxInsGap n j Γ b)) := by
  rw [ctxInsGap_succ, ctxInsGap_shiftR]

/-- **`vVar` at the gap.**  With `x = gapPos n j` the substituted term is the shifted value itself
    (`gapσ_gapPos`), the output context collapses to `Γ_mid_base` (`ctxDelGap_setMod_gap`) and the
    residual modality is the gap's post-consumption modality `m'`.  The whole step therefore
    reduces to a *single* obligation: a typing of the shifted value at the current `(i, j)` contexts
    (`hval`).  Everything else — the output context, the residual modality and all nine
    `SubstInvBase` fields — closes here. -/
theorem substBase_vVar_gap_of_typing {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    (hval : ∀ (Γ_in_base Γ_mid_base : Ctx tv (d + i) (n + j)),
      Typing Δ Γ_in_base (shiftVn j (shiftRn i v)) a_gap Γ_mid_base)
    {Γ : Ctx tv (d + i) (n + 1 + j)} {m' : Modality} :
    SubstBaseGoal Δ i j v a₀ a_gap Γ (Ctx.setMod Γ (gapPos n j) m')
      (.var (gapPos n j)) a_gap := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap _ _ _ hΓ hinv _
  subst hΓ
  have hb : (ctxInsGap n j Γ_mid_base ⟨a_gap, m_gap, ls_gap⟩).get (gapPos n j)
      = ⟨a_gap, m_gap, ls_gap⟩ := ctxInsGap_get_self n j Γ_mid_base ⟨a_gap, m_gap, ls_gap⟩
  refine ⟨Γ_mid_base, ?_, ?_, ?_⟩
  · show Typing Δ Γ_in_base (gapσ n i j v (gapPos n j)) a_gap Γ_mid_base
    rw [gapσ_gapPos n i j v]
    exact hval Γ_in_base Γ_mid_base
  · rw [ctx_setMod_get_self, ctxDelGap_setMod_gap]
    exact
      { hv₀ := hinv.hv₀
        hin := fun z => mod_step_trans (typing_val_mod_step rfl hinv.hv₀ z) (hinv.hmid z)
        hmid := fun z => hinv.hmid z
        hty₀ := fun z => by rw [hinv.hty (outerPos n j z)]; exact hinv.hty₀ z
        hloans₀ := fun z hz => by rw [hinv.hloans (outerPos n j z)]; exact hinv.hloans₀ z hz
        hlowEq := fun _ => rfl
        hty := fun _ => rfl
        hloans := fun _ => rfl
        hlowerMono := fun _ _ => lower_le_self _
        hlower := fun _ _ => rfl
        hupper := fun _ _ => rfl
        hzero := fun _ => rfl }
  · rw [ctx_setMod_get_self, hb]


/-- A `borrowLocal` that never borrows through `z` borrows some *other* variable. -/
theorem notBorrowedTerm_borrowLocal_ne {tv d n : Nat} {z y : Fin n} {bk : BorrowKind}
    {e : Term .expr tv (d + 1) (n + 1)}
    (h : notBorrowedTerm z (.borrowLocal bk y e) = true) : y ≠ z := by
  intro hc
  rw [hc] at h
  simp only [notBorrowedTerm] at h
  exact absurd h (by simp)

/-- A `borrowOuter` that never borrows through `z` borrows some *other* variable. -/
theorem notBorrowedTerm_borrowOuter_ne {tv d n : Nat} {z y : Fin n} {r : Fin d}
    {bk : BorrowKind} {e : Term .expr tv d (n + 1)}
    (h : notBorrowedTerm z (.borrowOuter r bk y e) = true) : y ≠ z := by
  intro hc
  rw [hc] at h
  simp only [notBorrowedTerm] at h
  exact absurd h (by simp)

/-- **A typing that never borrows through `z` leaves `z`'s active loans untouched.**  Needed by the
    `tLet`/`tWithAlgAct` bodies: their first premise is an *expression* typing, so
    `typing_val_loans` does not apply.  `noAbsurdTerm` is required because `tAbsurd` may fabricate
    arbitrary output loans. -/
theorem typing_notBorrowed_loans {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out → noAbsurdTerm t = true →
      ∀ z : Fin n, notBorrowedTerm z t = true → (Γ_out.get z).loans = (Γ_in.get z).loans := by
  intro s d n Γ_in Γ_out t a ht
  induction ht with
  | vVar hl hu => intro _ z _; exact ctx_setMod_loans _ _ _ z
  | vUnit => intro _ z _; rfl
  | vAlgAct _ => intro _ z _; rfl
  | vAlgPass => intro _ z _; rfl
  | vPair h1 h2 ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      exact (ih2 hna.2 z hnb.2).trans (ih1 hna.1 z hnb.1)
  | vInl _ _ ih => intro hna z hnb; exact ih hna z hnb
  | vInr _ _ ih => intro hna z hnb; exact ih hna z hnb
  | vRoll _ ih => intro hna z hnb; exact ih hna z hnb
  | vLam hk hcl hb hdis hwa hwb ih =>
      intro _ z _
      obtain ⟨-, -, -, -, -, h6, -⟩ := hcl z
      exact h6
  | tVal _ ih => intro hna z hnb; exact ih hna z hnb
  | tFix _ ih => intro hna z hnb; exact ih hna z hnb
  | tApp h1 h2 hle ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      exact (ih2 hna.2 z hnb.2).trans (ih1 hna.1 z hnb.1)
  | tReplace hk h1 h2 ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      exact (ih2 hna.2 z hnb.2).trans (ih1 hna.1 z hnb.1)
  | tResume hproto hres hdelta hobl hup h1 h2 ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      exact (ih2 hna.2 z hnb.2).trans (ih1 hna.1 z hnb.1)
  | tNew hlow hk hwa h ih => intro hna z hnb; exact ih hna z hnb
  | tGet h1 h2 hk h ih => intro hna z hnb; exact ih hna z hnb
  | tReborrow h1 h2 h3 hk h ih => intro hna z hnb; exact ih hna z hnb
  | tReborrowNested h1 h2 h3 h4 hsat hk h ih => intro hna z hnb; exact ih hna z hnb
  | tToDyn h ih => intro hna z hnb; exact ih hna z hnb
  | tProjRefFst h ih => intro hna z hnb; exact ih hna z hnb
  | tProjRefSnd h ih => intro hna z hnb; exact ih hna z hnb
  | tAbsurd h1 hs hu ih => intro hna; exact absurd hna Bool.false_ne_true
  | tSub h1 hle ih =>
      intro hna z hnb
      exact (hle z).2.1.trans (ih hna z hnb)
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      simp only [ctx_popLocal_get, entryPop]
      have hb := ih2 hna.2 z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ, ctx_shiftR_get] at hb
      simp only [entryShiftR] at hb
      rw [hb, ih1 hna.1 z hnb.1]
      exact filterMap_strengthen_map_shiftR _
  | tWithAlgAct hproto h1 hle hup h2 hdis hls hstr ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      simp only [ctx_popLocal_get, entryPop]
      have hb := ih2 hna.2 z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ, ctx_shiftR_get] at hb
      simp only [entryShiftR] at hb
      rw [hb, ih1 hna.1 z hnb.1]
      exact filterMap_strengthen_map_shiftR _
  | tSplit h1 h2 hd2 hd1 ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.2 z.succ.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ, ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1 z hnb.1)
  | tSplitRef h1 h2 hd2 hd1 ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.2 z.succ.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ, ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1 z hnb.1)
  | tCase h1 h2 h3 hd1 hd2 ih1 ih2 ih3 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.1.2 z.succ hnb.1.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1.1 z hnb.1.1)
  | tCaseRef h1 h2 h3 hd1 hd2 ih1 ih2 ih3 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.1.2 z.succ hnb.1.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1.1 z hnb.1.1)
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.2 z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1 z hnb.1)
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro hna z hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih2 hna.2 z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      exact hb.trans (ih1 hna.1 z hnb.1)
  | tBorrowLocal hcan h1 hdis hls hstr ih =>
      intro hna z hnb
      have hne := notBorrowedTerm_borrowLocal_ne hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      simp only [ctx_popLocal_get, entryPop]
      have hb := ih hna z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      rw [hb, ctx_addLoan_get_ne _ _ hne, ctx_shiftR_get]
      simp only [entryShiftR]
      exact filterMap_strengthen_map_shiftR _
  | tBorrowOuter hwf hcan h1 hdis ih =>
      intro hna z hnb
      have hne := notBorrowedTerm_borrowOuter_ne hnb
      simp only [noAbsurdTerm, notBorrowedTerm, Bool.and_eq_true] at hna hnb
      have hb := ih hna z.succ hnb.2
      rw [ctx_get_succ, ctx_get_succ] at hb
      rw [hb, ctx_addLoan_get_ne _ _ hne]

/-! ### Section 4e — the binder rules

`SubstInvBase.hlowEq` pins the `j` binders *below* the gap, so a `SubstBaseGoal` residual hands back
the head entries of its output context exactly (`Ctx.extend bIn Γ`).  That is precisely what the
binder rules need, because their premises pin the body's *output* head entries
(`⟨a, m_out, ls_out⟩`): the residual's head entry is matched against the rule's, the head binder is
dropped with `SubstInvBase.tail`, and the region-shift variants are popped with
`SubstInvBase.popLocal` (whose `ctxDelGap`/`Ctx.popLocal` commutation is `ctxDelGap_popLocal`). -/

/-- A positive-length context is an extension. -/
theorem ctx_extend_inv {tv d : Nat} : ∀ {m : Nat} (Γ : Ctx tv d (m + 1)),
    ∃ (b : CtxEntry tv d) (Γ' : Ctx tv d m), Γ = Ctx.extend b Γ'
  | _, .extend b Γ => ⟨b, Γ, rfl⟩

/-- Region-level `wfAt` under `Reg.shift` (local copy of the `FaithfulBridge` fact, which is not
    imported here). -/
theorem reg_wfAt_shift' {d : Nat} (r b : Reg d) : (r.shift).wfAt (b.shift) = r.wfAt b := by
  cases r <;> cases b <;> simp [Reg.shift, Reg.wfAt, Reg.le] <;> omega

/-- `wfAt` is invariant under a lexical region shift. -/
theorem wfAt_shiftR' {tv d : Nat} (r : Reg d) (a : Ty tv d) :
    (a.shiftR).wfAt r.shift = a.wfAt r := by
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod x y ihx ihy => simp only [Ty.shiftR, Ty.wfAt, ihx, ihy]
  | sum x y ihx ihy => simp only [Ty.shiftR, Ty.wfAt, ihx, ihy]
  | mu body ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | arrow r' m x y ihx ihy => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift', ihx, ihy]
  | forallTy k body ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | forallReg r' m bd a ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift', ih]
  | forallMod m1 m2 a ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | forallSig s a ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | algPass r' m s aid => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift']
  | algAct r' m g bd aid ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift', ih]
  | dyn s bd ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | ref r' m a ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift', ih]
  | contP r' m g q => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift']
  | contD r' m g q bd ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift', ih]

/-- The `topReg` specialization actually used below (`rw` needs the syntactic match). -/
theorem wfAt_topReg_shiftR' {tv d : Nat} (a : Ty tv d) :
    (a.shiftR).wfAt (Reg.topReg : Reg (d + 1)) = a.wfAt (Reg.topReg : Reg d) :=
  wfAt_shiftR' (tv := tv) (Reg.topReg) a

/-- `SubstSafe` survives consing one entry (no region shift). -/
theorem substSafe_extend {tv : Nat} {d n : Nat} {i j : Nat} {v : Val tv d n}
    {Γ : Ctx tv (d + i) (n + j)} {E : CtxEntry tv (d + i)}
    {s : TermSort} {tb : Term s tv (d + i) (n + 1 + (j + 1))}
    (h : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ.get ⟨j + z.val, by omega⟩).loans = [])
    (hnot : ∀ (z : Fin n), hasFreeVar z v = true →
      notBorrowedTerm ⟨j + 1 + 1 + z.val, by omega⟩ tb = true) :
    SubstSafe i (j + 1) v (Ctx.extend E Γ) tb := by
  intro z hz
  obtain ⟨hwf, hlo⟩ := h z hz
  have hpos : (⟨(j + 1) + z.val, by omega⟩ : Fin (n + (j + 1)))
      = (⟨j + z.val, by omega⟩ : Fin (n + j)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
  exact ⟨by rw [hpos, ctx_get_succ]; exact hwf,
    by rw [hpos, ctx_get_succ]; exact hlo, hnot z hz⟩

/-- `SubstSafe` survives consing one entry under a lexical region shift (the `tLet`/`tWithAlgAct`
    body). -/
theorem substSafe_extend_shiftR {tv : Nat} {d n : Nat} {i j : Nat} {v : Val tv d n}
    {Γ : Ctx tv (d + i) (n + j)} {E : CtxEntry tv (d + i + 1)}
    {s : TermSort} {tb : Term s tv (d + i + 1) (n + 1 + (j + 1))}
    (h : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ.get ⟨j + z.val, by omega⟩).loans = [])
    (hnot : ∀ (z : Fin n), hasFreeVar z v = true →
      notBorrowedTerm ⟨j + 1 + 1 + z.val, by omega⟩ tb = true) :
    SubstSafe (i + 1) (j + 1) v (Ctx.extend E (Ctx.shiftR Γ)) tb := by
  intro z hz
  obtain ⟨hwf, hlo⟩ := h z hz
  have hpos : (⟨(j + 1) + z.val, by omega⟩ : Fin (n + (j + 1)))
      = (⟨j + z.val, by omega⟩ : Fin (n + j)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
  refine ⟨?_, ?_, hnot z hz⟩
  · rw [hpos, ctx_get_succ, ctx_shiftR_get]
    simp only [entryShiftR]
    rw [wfAt_topReg_shiftR']
    exact hwf
  · rw [hpos, ctx_get_succ, ctx_shiftR_get]
    simp only [entryShiftR]
    rw [hlo]
    rfl

/-- `tUnroll` transported into `SubstBaseGoal` (one body binder, no region shift). -/
theorem substBase_tUnroll {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)}
    {v0 : Val tv (d + i) (n + 1 + j)} {body : Ty (tv + 1) (d + i)}
    {e : Expr tv (d + i) (n + 1 + (j + 1))} {b : Ty tv (d + i)} {m_out : Modality}
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v0 (.mu body))
    (ih2 : SubstBaseGoal Δ i (j + 1) v a₀ a_gap
      (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1)
      (Ctx.extend ⟨body.instTV (.mu body), m_out, []⟩ Γ2) e b)
    (hdis : m_out.discharged = true) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.unroll v0 e) b := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm v0 && noAbsurdTerm e = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) v0 && notBorrowedTerm (gapPos n j).succ e = true :=
    hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base v0 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, hlo, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, by rw [typing_val_loans rfl h1]; exact hlo⟩

  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hΓ' : Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1
      = ctxInsGap n (j + 1)
          (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩
            (ctxDelGap n j Γ1))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩) hgap1).trans
      (ctxInsGap_succ (⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩
        : CtxEntry tv (d + i)) (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend hinv1
    (⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ : CtxEntry tv (d + i))
  have hnb2 : notBorrowedTerm (gapPos n (j + 1)) e = true := by
    rw [← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe i (j + 1) v
      (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1sub) e := by
    refine substSafe_extend (Γ := Γ1sub) hsafeG1 ?_
    intro z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpe : (⟨j + 1 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 1)))
        = (⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hpe]
    exact hn.2
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1sub)
    (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩
      (ctxDelGap n j Γ1))
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨bIn, Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) Γ_out'
  have hb0 : bIn = (⟨body.instTV (.mu body), m_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 1))
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb0] at hbody hinv2
  exact ⟨Γ_in'', Typing.tUnroll h1 hbody hdis, SubstInvBase.tail hinv2, hty2⟩

/-- `tWithAlgPass` transported into `SubstBaseGoal` (one body binder, no region shift). -/
theorem substBase_tWithAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)}
    {r rAlg : Reg (d + i)} {m0 : Modality} {sig : SigId} {aid : AlgId}
    {vAlg : Val tv (d + i) (n + 1 + j)} {e : Expr tv (d + i) (n + 1 + (j + 1))}
    {bRet : Ty tv (d + i)} {m0_out : Modality}
    (hle : Reg.le r rAlg = true)
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 vAlg (.algPass rAlg m0 sig aid))
    (ih2 : SubstBaseGoal Δ i (j + 1) v a₀ a_gap
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1)
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ Γ2) e bRet)
    (hdis : m0_out.discharged = true) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.withAlgPass r vAlg e) bRet := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm vAlg && noAbsurdTerm e = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) vAlg && notBorrowedTerm (gapPos n j).succ e = true :=
    hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base vAlg := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, hlo, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, by rw [typing_val_loans rfl h1]; exact hlo⟩

  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hΓ' : Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1
      = ctxInsGap n (j + 1)
          (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ (ctxDelGap n j Γ1))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩) hgap1).trans
      (ctxInsGap_succ (⟨.algPass rAlg m0 sig aid, m0, []⟩ : CtxEntry tv (d + i)) (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend hinv1
    (⟨.algPass rAlg m0 sig aid, m0, []⟩ : CtxEntry tv (d + i))
  have hnb2 : notBorrowedTerm (gapPos n (j + 1)) e = true := by
    rw [← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe i (j + 1) v
      (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1sub) e := by
    refine substSafe_extend (Γ := Γ1sub) hsafeG1 ?_
    intro z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpe : (⟨j + 1 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 1)))
        = (⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hpe]
    exact hn.2
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1sub)
    (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ (ctxDelGap n j Γ1))
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨bIn, Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) Γ_out'
  have hb0 : bIn = (⟨.algPass rAlg m0 sig aid, m0_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 1))
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb0] at hbody hinv2
  exact ⟨Γ_in'', Typing.tWithAlgPass h1 hle hbody hdis, SubstInvBase.tail hinv2, hty2⟩

/-- `tSplit` transported into `SubstBaseGoal` (two body binders, no region shift). -/
theorem substBase_tSplit {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)}
    {v0 : Val tv (d + i) (n + 1 + j)} {a1 a2 b : Ty tv (d + i)}
    {e : Expr tv (d + i) (n + 1 + (j + 2))} {m1_out m2_out : Modality}
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v0 (.prod a1 a2))
    (ih2 : SubstBaseGoal Δ i (j + 2) v a₀ a_gap
      (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1))
      (Ctx.extend ⟨a2, m2_out, []⟩ (Ctx.extend ⟨a1, m1_out, []⟩ Γ2)) e b)
    (hdis2 : m2_out.discharged = true) (hdis1 : m1_out.discharged = true) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.split v0 e) b := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm v0 && noAbsurdTerm e = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) v0
      && notBorrowedTerm (gapPos n j).succ.succ e = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base v0 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, hlo, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, by rw [typing_val_loans rfl h1]; exact hlo⟩
  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hstep1 : Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1
      = ctxInsGap n (j + 1) (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ (ctxDelGap n j Γ1))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨a1, tyMod Δ a1, []⟩) hgap1).trans
      (ctxInsGap_succ (n := n) (j := j) (⟨a1, tyMod Δ a1, []⟩ : CtxEntry tv (d + i))
        (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hΓ' : Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)
      = ctxInsGap n (j + 2)
          (Ctx.extend ⟨a2, tyMod Δ a2, []⟩
            (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ (ctxDelGap n j Γ1)))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨a2, tyMod Δ a2, []⟩) hstep1).trans
      (ctxInsGap_succ (n := n) (j := j + 1) (⟨a2, tyMod Δ a2, []⟩ : CtxEntry tv (d + i))
        (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ (ctxDelGap n j Γ1))
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend
    (SubstInvBase.extend hinv1 (⟨a1, tyMod Δ a1, []⟩ : CtxEntry tv (d + i)))
    (⟨a2, tyMod Δ a2, []⟩ : CtxEntry tv (d + i))
  have hnb2 : notBorrowedTerm (gapPos n (j + 2)) e = true := by
    rw [← gapPos_succ, ← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe i (j + 2) v
      (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1sub)) e := by
    intro z hz
    obtain ⟨hwf, hlo⟩ := hsafeG1 z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpos : (⟨(j + 2) + z.val, by omega⟩ : Fin (n + (j + 2)))
        = ((⟨j + z.val, by omega⟩ : Fin (n + j)).succ).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have hpe : (⟨j + 2 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 2)))
        = ((⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    exact ⟨by rw [hpos, ctx_get_succ, ctx_get_succ]; exact hwf,
      by rw [hpos, ctx_get_succ, ctx_get_succ]; exact hlo,
      by rw [hpe]; exact hn.2⟩
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1sub))
    (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ (ctxDelGap n j Γ1)))
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨b2, rest, rfl⟩ := ctx_extend_inv (m := n + (j + 1)) Γ_out'
  obtain ⟨b1', Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) rest
  have hb2 : b2 = (⟨a2, m2_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 2))
    rw [ctxDelGap_succ] at h0
    rw [ctxDelGap_succ] at h0
    exact h0
  have hb1 : b1' = (⟨a1, m1_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨1, by omega⟩ : Fin (j + 2))
    rw [ctxDelGap_succ] at h0
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb2, hb1] at hbody hinv2
  rw [ctxDelGap_succ] at hinv2
  rw [ctxDelGap_succ] at hinv2
  exact ⟨Γ_in'', Typing.tSplit h1 hbody hdis2 hdis1,
    SubstInvBase.tail (SubstInvBase.tail hinv2), hty2⟩


/-- `tLet` transported into `SubstBaseGoal` (one body binder under a region shift). -/
theorem substBase_tLet {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 : Ctx tv (d + i) (n + 1 + j)} {Γ2 : Ctx tv (d + i + 1) (n + 1 + j)}
    {e1 : Expr tv (d + i) (n + 1 + j)} {e2 : Expr tv (d + i + 1) (n + 1 + (j + 1))}
    {a : Ty tv (d + i)} {bBody : Ty tv (d + i + 1)} {b : Ty tv (d + i)}
    {m_x_out : Modality} {ls_x_out : List (Loan (d + i + 1))}
    (hk : Kinding Δ a .type)
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 e1 a)
    (ih2 : SubstBaseGoal Δ (i + 1) (j + 1) v a₀ a_gap.shiftR
      (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ1))
      (Ctx.extend ⟨a.shiftR, m_x_out, ls_x_out⟩ Γ2) e2 bBody)
    (hdis : m_x_out.discharged = true)
    (hls : ls_x_out.filterMap Loan.strengthen = [])
    (hstr : bBody.strengthen = some b) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 (Ctx.popLocal Γ2) (.letIn e1 e2) b := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm e1 && noAbsurdTerm e2 = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) e1 && notBorrowedTerm (gapPos n j).succ e2 = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base e1 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, _, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, hinv1.hloans₀ z hz⟩
  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hΓ' : Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ1)
      = ctxInsGap n (j + 1)
          (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR (ctxDelGap n j Γ1)))
          (entryShiftR ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩) :=
    (congrArg (fun Γ => Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ)) hgap1).trans
      (ctxInsGap_extend_shiftR n j (⟨a.shiftR, tyMod Δ a, []⟩ : CtxEntry tv (d + i + 1))
        (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend (SubstInvBase.shiftR hinv1)
    (⟨a.shiftR, tyMod Δ a, []⟩ : CtxEntry tv (d + i + 1))
  have hagap' : a_gap.shiftR = tyShiftRn (i + 1) a₀ := by rw [hagap]; rfl
  have hnb2 : notBorrowedTerm (gapPos n (j + 1)) e2 = true := by
    rw [← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe (i + 1) (j + 1) v
      (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ1sub)) e2 := by
    refine substSafe_extend_shiftR (Γ := Γ1sub) hsafeG1 ?_
    intro z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpe : (⟨j + 1 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 1)))
        = (⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hpe]
    exact hn.2
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ1sub))
    (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR (ctxDelGap n j Γ1)))
    (Γ1.get (gapPos n j)).mod ((Γ1.get (gapPos n j)).loans.map Loan.shiftR)
    hagap' hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨bIn, Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) Γ_out'
  have hb0 : bIn = (⟨a.shiftR, m_x_out, ls_x_out⟩ : CtxEntry tv (d + i + 1)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 1))
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb0] at hbody hinv2
  rw [ctxDelGap_succ] at hinv2
  refine ⟨Ctx.popLocal Γ_in'', ?_, ?_, ?_⟩
  · refine Typing.tLet h1 hk ?_ hdis hls hstr
    rw [liftSubTermR_gapσ]
    exact hbody
  · rw [ctxDelGap_popLocal, ctx_popLocal_get]
    simp only [entryPop]
    exact SubstInvBase.tail (SubstInvBase.popLocal hinv2)
  · simp only [ctx_popLocal_get, entryPop]
    have h2 : (Γ2.get (gapPos n j)).ty = a_gap.shiftR := by
      have h := hty2
      rw [← gapPos_succ] at h
      rw [ctx_get_succ] at h
      exact h
    rw [h2, ty_strengthen_shiftR]
    rfl

/-- `tWithAlgAct` transported into `SubstBaseGoal` (one body binder under a region shift). -/
theorem substBase_tWithAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 : Ctx tv (d + i) (n + 1 + j)} {Γ2 : Ctx tv (d + i + 1) (n + 1 + j)}
    {r rAlg : Reg (d + i)} {m0 : Modality} {g : ProtoId}
    {proto : ProtoSchema (Ty 0 0)} {aid : AlgId}
    {vAlg : Val tv (d + i) (n + 1 + j)} {e : Expr tv (d + i + 1) (n + 1 + (j + 1))}
    {bBody : Ty tv (d + i + 1)} {bRet : Ty tv (d + i)}
    {m0_out : Modality} {ls0_out : List (Loan (d + i + 1))}
    (hproto : Δ.protos g = some proto)
    (hle : Reg.le r rAlg = true)
    (hup : Upper.le .u1 m0.upper = true)
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 vAlg (.algAct rAlg m0 g bRet aid))
    (ih2 : SubstBaseGoal Δ (i + 1) (j + 1) v a₀ a_gap.shiftR
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ1))
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩ Γ2) e bBody)
    (hdis : m0_out.discharged = true)
    (hls : ls0_out.filterMap Loan.strengthen = [])
    (hstr : bBody.strengthen = some bRet) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 (Ctx.popLocal Γ2) (.withAlgAct r vAlg e) bRet := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm vAlg && noAbsurdTerm e = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) vAlg && notBorrowedTerm (gapPos n j).succ e = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base vAlg := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, _, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, hinv1.hloans₀ z hz⟩
  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hΓ' : Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ1)
      = ctxInsGap n (j + 1)
          (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩
            (Ctx.shiftR (ctxDelGap n j Γ1)))
          (entryShiftR ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩) :=
    (congrArg (fun Γ => Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩
      (Ctx.shiftR Γ)) hgap1).trans
      (ctxInsGap_extend_shiftR n j
        (⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ : CtxEntry tv (d + i + 1))
        (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend (SubstInvBase.shiftR hinv1)
    (⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ : CtxEntry tv (d + i + 1))
  have hagap' : a_gap.shiftR = tyShiftRn (i + 1) a₀ := by rw [hagap]; rfl
  have hnb2 : notBorrowedTerm (gapPos n (j + 1)) e = true := by
    rw [← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe (i + 1) (j + 1) v
      (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ1sub)) e := by
    refine substSafe_extend_shiftR (Γ := Γ1sub) hsafeG1 ?_
    intro z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpe : (⟨j + 1 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 1)))
        = (⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hpe]
    exact hn.2
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ1sub))
    (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR (ctxDelGap n j Γ1)))
    (Γ1.get (gapPos n j)).mod ((Γ1.get (gapPos n j)).loans.map Loan.shiftR)
    hagap' hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨bIn, Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) Γ_out'
  have hb0 : bIn = (⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩
      : CtxEntry tv (d + i + 1)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 1))
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb0] at hbody hinv2
  rw [ctxDelGap_succ] at hinv2
  refine ⟨Ctx.popLocal Γ_in'', ?_, ?_, ?_⟩
  · refine Typing.tWithAlgAct hproto h1 hle hup ?_ hdis hls hstr
    rw [liftSubTermR_gapσ]
    exact hbody
  · rw [ctxDelGap_popLocal, ctx_popLocal_get]
    simp only [entryPop]
    exact SubstInvBase.tail (SubstInvBase.popLocal hinv2)
  · simp only [ctx_popLocal_get, entryPop]
    have h2 : (Γ2.get (gapPos n j)).ty = a_gap.shiftR := by
      have h := hty2
      rw [← gapPos_succ] at h
      rw [ctx_get_succ] at h
      exact h
    rw [h2, ty_strengthen_shiftR]
    rfl


/-- The gap substitution at a **low** slot (`< j`) is the corresponding base variable. -/
theorem gapσ_gapLowPos {tv d : Nat} (n : Nat) :
    ∀ (i j : Nat) (v : Val tv d n) (k : Fin j),
      gapσ n i j v (gapLowPos n j k) = (Term.var (lowPos n j k) : Val tv (d + i) (n + j))
  | _, 0, _, k => Fin.elim0 k
  | i, j + 1, v, k => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k' =>
          rw [gapLowPos_succ, lowPos_succ]
          show liftSubTerm (gapσ n i j v) (Fin.succ (gapLowPos n j k')) = _
          rw [show liftSubTerm (gapσ n i j v) (Fin.succ (gapLowPos n j k'))
                = shiftVTerm (gapσ n i j v (gapLowPos n j k')) from rfl]
          rw [gapσ_gapLowPos n i j v k', shiftVTerm_var]

/-- The gap substitution at an **outer** slot (`> j`) is the corresponding base variable. -/
theorem gapσ_gapOuterPos {tv d : Nat} (n : Nat) :
    ∀ (i j : Nat) (v : Val tv d n) (z : Fin n),
      gapσ n i j v (gapOuterPos n j z) = (Term.var (outerPos n j z) : Val tv (d + i) (n + j))
  | i, 0, v, z => by
      rw [gapOuterPos_zero, outerPos_zero]
      rfl
  | i, j + 1, v, z => by
      rw [gapOuterPos_succ, outerPos_succ]
      show liftSubTerm (gapσ n i j v) (Fin.succ (gapOuterPos n j z)) = _
      rw [show liftSubTerm (gapσ n i j v) (Fin.succ (gapOuterPos n j z))
            = shiftVTerm (gapσ n i j v (gapOuterPos n j z)) from rfl]
      rw [gapσ_gapOuterPos n i j v z, shiftVTerm_var]

/-- A slot that is not the gap position is either low or outer. -/
theorem fin_gap_split {n j : Nat} (x : Fin (n + 1 + j)) (hx : x ≠ gapPos n j) :
    (∃ k : Fin j, x = gapLowPos n j k) ∨ (∃ z : Fin n, x = gapOuterPos n j z) := by
  rcases Nat.lt_trichotomy x.val j with hlt | heq | hgt
  · exact Or.inl ⟨⟨x.val, hlt⟩, Fin.ext (by simp [gapLowPos])⟩
  · exact absurd (Fin.ext (by simp [gapPos]; omega)) hx
  · exact Or.inr ⟨⟨x.val - (j + 1), by omega⟩, Fin.ext (by simp [gapOuterPos]; omega)⟩

/-- `Ctx.addLoan` at an **outer** slot is pushed through `ctxInsGap`. -/
theorem ctxInsGap_addLoan_outer {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) (z : Fin n) (l : Loan d),
      ctxInsGap n j (Ctx.addLoan Γ (outerPos n j z) l) b
        = Ctx.addLoan (ctxInsGap n j Γ b) (gapOuterPos n j z) l
  | 0, Γ, b, z, l => by
      rw [outerPos_zero, gapOuterPos_zero, ctxInsGap_zero]
      exact (ctx_addLoan_extend_succ b Γ z l).symm
  | j + 1, .extend e Γ, b, z, l => by
      have h1 : ctxInsGap n (j + 1) (Ctx.addLoan (Ctx.extend e Γ) (outerPos n (j + 1) z) l) b
          = Ctx.extend e (ctxInsGap n j (Ctx.addLoan Γ (outerPos n j z) l) b) := by
        rw [outerPos_succ, ctx_addLoan_extend_succ, ctxInsGap_succ]
      rw [h1, ctxInsGap_addLoan_outer n j Γ b z l, gapOuterPos_succ, ctxInsGap_succ,
        ctx_addLoan_extend_succ]

/-- `Ctx.addLoan` at a **low** slot is pushed through `ctxInsGap`. -/
theorem ctxInsGap_addLoan_low {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + j)) (b : CtxEntry tv d) (k : Fin j) (l : Loan d),
      ctxInsGap n j (Ctx.addLoan Γ (lowPos n j k) l) b
        = Ctx.addLoan (ctxInsGap n j Γ b) (gapLowPos n j k) l
  | 0, _, _, k, _ => Fin.elim0 k
  | j + 1, .extend e Γ, b, k, l => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k' =>
          have h1 : ctxInsGap n (j + 1) (Ctx.addLoan (Ctx.extend e Γ) (lowPos n (j + 1) k'.succ) l) b
              = Ctx.extend e (ctxInsGap n j (Ctx.addLoan Γ (lowPos n j k') l) b) := by
            rw [lowPos_succ, ctx_addLoan_extend_succ, ctxInsGap_succ]
          rw [h1, ctxInsGap_addLoan_low n j Γ b k' l, gapLowPos_succ, ctxInsGap_succ,
            ctx_addLoan_extend_succ]

/-- `Ctx.addLoan` at an **outer** slot is pushed through `ctxDelGap`. -/
theorem ctxDelGap_addLoan_outer {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)) (z : Fin n) (l : Loan d),
      ctxDelGap n j (Ctx.addLoan Γ (gapOuterPos n j z) l)
        = Ctx.addLoan (ctxDelGap n j Γ) (outerPos n j z) l
  | 0, .extend e Γ, z, l => by
      rw [gapOuterPos_zero, outerPos_zero, ctx_addLoan_extend_succ, ctxDelGap_zero, ctxDelGap_zero]
  | j + 1, .extend e Γ, z, l => by
      have h1 : ctxDelGap n (j + 1) (Ctx.addLoan (Ctx.extend e Γ) (gapOuterPos n (j + 1) z) l)
          = Ctx.extend e (ctxDelGap n j (Ctx.addLoan Γ (gapOuterPos n j z) l)) := by
        rw [gapOuterPos_succ, ctx_addLoan_extend_succ, ctxDelGap_succ]
      rw [h1, ctxDelGap_addLoan_outer n j Γ z l, outerPos_succ, ctxDelGap_succ,
        ctx_addLoan_extend_succ]

/-- `Ctx.addLoan` at a **low** slot is pushed through `ctxDelGap`. -/
theorem ctxDelGap_addLoan_low {tv d : Nat} (n : Nat) :
    ∀ (j : Nat) (Γ : Ctx tv d (n + 1 + j)) (k : Fin j) (l : Loan d),
      ctxDelGap n j (Ctx.addLoan Γ (gapLowPos n j k) l)
        = Ctx.addLoan (ctxDelGap n j Γ) (lowPos n j k) l
  | 0, _, k, _ => Fin.elim0 k
  | j + 1, .extend e Γ, k, l => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k' =>
          have h1 : ctxDelGap n (j + 1) (Ctx.addLoan (Ctx.extend e Γ) (gapLowPos n (j + 1) k'.succ) l)
              = Ctx.extend e (ctxDelGap n j (Ctx.addLoan Γ (gapLowPos n j k') l)) := by
            rw [gapLowPos_succ, ctx_addLoan_extend_succ, ctxDelGap_succ]
          rw [h1, ctxDelGap_addLoan_low n j Γ k' l, lowPos_succ, ctxDelGap_succ,
            ctx_addLoan_extend_succ]

/-- `tSplitRef` transported into `SubstBaseGoal` (two body binders, no region shift). -/
theorem substBase_tSplitRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)}
    {v0 : Val tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {m : Modality}
    {a1 a2 b : Ty tv (d + i)}
    {e : Expr tv (d + i) (n + 1 + (j + 2))} {m1_out m2_out : Modality}
    (ih1 : SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 v0 (.ref r m (.prod a1 a2)))
    (ih2 : SubstBaseGoal Δ i (j + 2) v a₀ a_gap
      (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1))
      (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ2)) e b)
    (hdis2 : m2_out.discharged = true) (hdis1 : m1_out.discharged = true) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.splitRef v0 e) b := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  have hna' : noAbsurdTerm v0 && noAbsurdTerm e = true := hna
  simp only [Bool.and_eq_true] at hna'
  have hnb' : notBorrowedTerm (gapPos n j) v0
      && notBorrowedTerm (gapPos n j).succ.succ e = true := hnb
  simp only [Bool.and_eq_true] at hnb'
  have hsafe1 : SubstSafe i j v Γ_in_base v0 := by
    intro z hz
    obtain ⟨hwf, hlo, hn⟩ := hsafe z hz
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    exact ⟨hwf, hlo, hn.1⟩
  obtain ⟨Γ1sub, h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
  have hsafeG1 : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ1sub.get ⟨j + z.val, by omega⟩).ty.wfAt .topReg = true ∧
      (Γ1sub.get ⟨j + z.val, by omega⟩).loans = [] := by
    intro z hz
    obtain ⟨hwf, _, _⟩ := hsafe z hz
    exact ⟨by rw [typing_out_ty h1]; exact hwf, hinv1.hloans₀ z hz⟩
  have hgap1 : Γ1 = ctxInsGap n j (ctxDelGap n j Γ1)
      ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ := by
    rw [← hty1]; exact (ctxInsGap_delGap n j Γ1).symm
  have hstep1 : Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1
      = ctxInsGap n (j + 1) (Ctx.extend ⟨.ref r m a1, m, []⟩ (ctxDelGap n j Γ1))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨.ref r m a1, m, []⟩) hgap1).trans
      (ctxInsGap_succ (n := n) (j := j) (⟨.ref r m a1, m, []⟩ : CtxEntry tv (d + i))
        (ctxDelGap n j Γ1)
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hΓ' : Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)
      = ctxInsGap n (j + 2)
          (Ctx.extend ⟨.ref r m a2, m, []⟩
            (Ctx.extend ⟨.ref r m a1, m, []⟩ (ctxDelGap n j Γ1)))
          ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩ :=
    (congrArg (Ctx.extend ⟨.ref r m a2, m, []⟩) hstep1).trans
      (ctxInsGap_succ (n := n) (j := j + 1) (⟨.ref r m a2, m, []⟩ : CtxEntry tv (d + i))
        (Ctx.extend ⟨.ref r m a1, m, []⟩ (ctxDelGap n j Γ1))
        ⟨a_gap, (Γ1.get (gapPos n j)).mod, (Γ1.get (gapPos n j)).loans⟩).symm
  have hinv' := SubstInvBase.extend
    (SubstInvBase.extend hinv1 (⟨.ref r m a1, m, []⟩ : CtxEntry tv (d + i)))
    (⟨.ref r m a2, m, []⟩ : CtxEntry tv (d + i))
  have hnb2 : notBorrowedTerm (gapPos n (j + 2)) e = true := by
    rw [← gapPos_succ, ← gapPos_succ]; exact hnb'.2
  have hsafe' : SubstSafe i (j + 2) v
      (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1sub)) e := by
    intro z hz
    obtain ⟨hwf, hlo⟩ := hsafeG1 z hz
    have hn := (hsafe z hz).2.2
    simp only [notBorrowedTerm, Bool.and_eq_true] at hn
    have hpos : (⟨(j + 2) + z.val, by omega⟩ : Fin (n + (j + 2)))
        = ((⟨j + z.val, by omega⟩ : Fin (n + j)).succ).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have hpe : (⟨j + 2 + 1 + z.val, by omega⟩ : Fin (n + 1 + (j + 2)))
        = ((⟨j + 1 + z.val, by omega⟩ : Fin (n + 1 + j)).succ).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    exact ⟨by rw [hpos, ctx_get_succ, ctx_get_succ]; exact hwf,
      by rw [hpos, ctx_get_succ, ctx_get_succ]; exact hlo,
      by rw [hpe]; exact hn.2⟩
  obtain ⟨Γ_out', hbody, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid
    (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1sub))
    (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ (ctxDelGap n j Γ1)))
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb2 hΓ' hinv' hsafe'
  obtain ⟨b2, rest, rfl⟩ := ctx_extend_inv (m := n + (j + 1)) Γ_out'
  obtain ⟨b1', Γ_in'', rfl⟩ := ctx_extend_inv (m := n + j) rest
  have hb2 : b2 = (⟨.ref r m a2, m2_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨0, by omega⟩ : Fin (j + 2))
    rw [ctxDelGap_succ] at h0
    rw [ctxDelGap_succ] at h0
    exact h0
  have hb1 : b1' = (⟨.ref r m a1, m1_out, []⟩ : CtxEntry tv (d + i)) := by
    have h0 := hinv2.hlowEq (⟨1, by omega⟩ : Fin (j + 2))
    rw [ctxDelGap_succ] at h0
    rw [ctxDelGap_succ] at h0
    exact h0
  rw [hb2, hb1] at hbody hinv2
  rw [ctxDelGap_succ] at hinv2
  rw [ctxDelGap_succ] at hinv2
  exact ⟨Γ_in'', Typing.tSplitRef h1 hbody hdis2 hdis1,
    SubstInvBase.tail (SubstInvBase.tail hinv2), hty2⟩

/-- `tReborrow` transported into `SubstBaseGoal` (flat, one premise). -/
theorem substBase_tReborrow {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
    {r r' : Reg (d + i)} {m m' : Modality} {a : Ty tv (d + i)}
    (h1 : Reg.le r' r = true) (h2 : Modality.sat m m' = true)
    (h3 : Upper.le .u1 m.upper = true) (hk : Kinding Δ a .unsized)
    (ih : SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r m a)) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.reborrow r' m' v0) (.ref r' m' a) := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  obtain ⟨Γ_out', hb, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna hnb hΓ hinv hsafe
  exact ⟨Γ_out', Typing.tReborrow h1 h2 h3 hk hb, hinv', hty'⟩

/-- `tReborrowNested` transported into `SubstBaseGoal` (flat, one premise). -/
theorem substBase_tReborrowNested {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
    {r1 r2 r' : Reg (d + i)} {m1 m2 m' : Modality} {a : Ty tv (d + i)}
    (h1 : Reg.le r' r1 = true) (h2 : Reg.le r' r2 = true)
    (h3 : Upper.le .u1 m1.upper = true) (h4 : Upper.le .u1 m2.upper = true)
    (hsat : Modality.sat ⟨.l0, Upper.join m1.upper m2.upper⟩ m' = true)
    (hk : Kinding Δ a .unsized)
    (ih : SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r1 m1 (.ref r2 m2 a))) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.reborrowNested r' m' v0) (.ref r' m' a) := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  obtain ⟨Γ_out', hb, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna hnb hΓ hinv hsafe
  exact ⟨Γ_out', Typing.tReborrowNested h1 h2 h3 h4 hsat hk hb, hinv', hty'⟩

/-- `tToDyn` transported into `SubstBaseGoal` (flat, one premise). -/
theorem substBase_tToDyn {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i))
    {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
    {r : Reg (d + i)} {m : Modality} {sig : SigId} {aid : AlgId} {bRet : Ty tv (d + i)}
    (ih : SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r m (.algPass r m sig aid))) :
    SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.toDyn sig v0) (.ref r m (.dyn sig bRet)) := by
  intro Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
  obtain ⟨Γ_out', hb, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna hnb hΓ hinv hsafe
  exact ⟨Γ_out', Typing.tToDyn hb, hinv', hty'⟩

/-- `tProjRefFst` / `tProjRefSnd` transported into `SubstBaseGoal` (flat, one premise). -/
theorem substBase_tProjRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {m : Modality} {a1 a2 : Ty tv (d + i)},
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r m (.prod a1 a2)) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.projRef true v0) (.ref r m a1)) ∧
    (∀ {Γ_in Γ_out : Ctx tv (d + i) (n + 1 + j)} {v0 : Val tv (d + i) (n + 1 + j)}
      {r : Reg (d + i)} {m : Modality} {a1 a2 : Ty tv (d + i)},
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out v0 (.ref r m (.prod a1 a2)) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ_in Γ_out (.projRef false v0) (.ref r m a2)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ _ _ _ ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hb, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tProjRefFst hb, hinv', hty'⟩
  · intro _ _ _ _ _ _ _ ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
    obtain ⟨Γ_out', hb, hinv', hty'⟩ := ih Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
      hagap hna hnb hΓ hinv hsafe
    exact ⟨Γ_out', Typing.tProjRefSnd hb, hinv', hty'⟩


/-! **Status of Section 2b/4c and what is still open.**

Closed with `SubstInvBase.hlowEq` (low slots below the gap agree entrywise, hence a residual hands back
the head entries of its output context exactly, and `SubstInvBase.tail` drops them):

* `substBase_tUnroll`, `substBase_tWithAlgPass`, `substBase_tSplit`, `substBase_tSplitRef`
  (head binders, no region shift);
* `substBase_tLet`, `substBase_tWithAlgAct` (one binder under `Ctx.shiftR`, closed by
  `SubstInvBase.popLocal` + `ctxDelGap_popLocal` + `ctxInsGap_extend_shiftR` + `liftSubTermR_gapσ`).

Flat single-premise families (the invariant passes through unchanged, `rfl` on the `t`-component of
`noAbsurdTerm`/`notBorrowedTerm`): `substBase_tReborrow`, `substBase_tReborrowNested`,
`substBase_tToDyn`, `substBase_tProjRef` (`projRef true`/`false`).

The `tLet`/`tWithAlgAct` bodies also need `SubstSafe` at the *first premise's* output context, which
`typing_notBorrowed_loans` (proved above) supplies for arbitrary expression typings; the free-variable
slots' loan-freeness itself comes straight from the previous residual's `SubstInvBase.hloans₀`.

Still open (each with its measured obstruction):

* `substBase_vVar`, `x = gapPos n j`: *closed modulo one typing* — see `substBase_vVar_gap_of_typing`.
  The single missing input is `Typing Δ Γ_in_base (shiftVn j (shiftRn i v)) a_gap Γ_mid_base`.  It is the
  base→current transport of `SubstInvBase.hv₀`, and it is **not** derivable by `typing_modMorphism`:
  that lemma moves a typing to an *earlier* (more permissive) input and returns its output only up to
  `CtxWkMod` (`modWk_output_blocked`), whereas `hin`/`hmid` go *forward* (`modStep base current`) and the
  substituted term must be typed at the *exact* leftover `Γ_mid_base`.  The transport additionally needs
  the outer slots' **loans** to agree (`Γ_in_base` vs `Γ₀_in`-mapped), which the invariant tracks only for
  free variables (`hloans₀`) / between the two current contexts (`hloans`).

* `substBase_vVar`, `x ≠ gapPos n j`: a renaming/`setMod` transport; it needs the *used* slot's modality to
  agree between `Γ_in_base` and `Γ_mid_base` (`Modality.use` on two merely `modStep`-related entries can
  differ), because the residual mid is pinned to `ctxDelGap n j (Ctx.setMod Γ x m')` exactly.

* Not yet written: `substBase_tCase`/`tCaseRef` (two-branch join: per the Section 2b preamble the plain
  `modStep` relation does not join, so the branch merge must reuse `outInvLe_join`/`invD`/`joinPick`).

* `substBase_tBorrowLocal`/`substBase_tBorrowOuter`: the *body* invariant needs the recorded loan
  (`SubstInvBase.addLoan_unused`) at the body's slot, so the proof has to push `Ctx.addLoan` through
  `ctxInsGap`/`ctxDelGap` — i.e. it needs a three-way position split on the borrowed variable `x`
  (`gapLowPos`/`gapPos`/`gapOuterPos`, cf. `ctxInsGap_get_low`/`_get_self`/`_get_outer`), the fresh
  side condition of `addLoan_unused` (supplied by `notBorrowedTerm_borrowOuter_ne` /
  `notBorrowedTerm_borrowLocal_ne` against `SubstSafe`'s not-borrowed component), and `canBorrow_of_val`
  to move the eligibility shadow from `Γ_in_base` to the rule's input.  `x = gapPos n j` additionally
  makes `subTerm` produce a `.letIn (.val v) …` (the host is the *substituted value*), i.e. that branch
  needs the `tLet` machinery plus a typing of the value at the current contexts — the same single
  obligation `substBase_vVar_gap_of_typing` isolates. -/
/-- `tResume` transported into `SubstBaseGoal` (flat rule: the output context is the second value's
    output, so the invariant passes through unchanged). -/
theorem substBase_tResume {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    (i j : Nat) (v : Val tv d n) (a₀ : Ty tv d) (a_gap : Ty tv (d + i)) :
    ∀ {Γ0 Γ1 Γ2 : Ctx tv (d + i) (n + 1 + j)} {r : Reg (d + i)} {g : ProtoId}
      {proto : ProtoSchema (Ty 0 0)} {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)}
      {qP : Fin proto.nP} {mK : Modality} {vK v0 : Val tv (d + i) (n + 1 + j)}
      {bRet : Ty tv (d + i)},
      Δ.protos g = some proto → proto.isResuming qD = true → proto.deltaD qD beta = .inl qP →
      (proto.obligD qD = .mustCleanup → mK.lower = .l1) → Upper.le .u1 mK.upper = true →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ1 vK (.contD r mK g qD.val bRet) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ1 Γ2 v0 (Ty.liftClosed tv (d + i) (proto.payloadD qD beta)) →
      SubstBaseGoal Δ i j v a₀ a_gap Γ0 Γ2 (.resume vK beta.val v0) bRet := by
  intro Γ0 Γ1 Γ2 r g proto qD beta qP mK vK v0 bRet hproto hisum hdelta hoblig hle ih1 ih2
    Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap hagap hna hnb hΓ hinv hsafe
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
  obtain ⟨Γ_mid', h1, hinv1, hty1⟩ := ih1 Γ₀_in Γ₀_mid Γ_in_base Γ_mid_base m_gap ls_gap
    hagap hna'.1 hnb'.1 hΓ hinv hsafe1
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
  obtain ⟨Γ_out', h2, hinv2, hty2⟩ := ih2 Γ₀_in Γ₀_mid Γ_mid' (ctxDelGap n j Γ1)
    (Γ1.get (gapPos n j)).mod (Γ1.get (gapPos n j)).loans hagap hna'.2 hnb'.2 hgap hinv1 hsafe2
  exact ⟨Γ_out', Typing.tResume hproto hisum hdelta hoblig hle h1 h2, hinv2, hty2⟩

end Irinquia.Proofs
