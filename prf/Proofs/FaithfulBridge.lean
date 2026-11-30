import Init.Omega
import BridgeSpec
import Semantics
import Typing
import Proofs.TypingMeta
import Proofs.Metatheory
import Proofs.CellsMono
import Proofs.LevelUsage
import Proofs.LinAccounting
import Proofs.RValOblig
import Proofs.ObligFn
import Proofs.StoreLinear
import Proofs.Soundness
import Proofs.ContLinear
import Proofs.MainSoundness
import Proofs.Bridge

/-!
# Faithful linear erasure and usage safety for `SupportedFrag`

This module closes the eight `SupportedFrag`-facing theorems of the catalogue:

* `erase_preserves_typing`, `typing_implies_config_typing_lin_cov`,
  `typing_soundness_no_trap`;
* `usage_preserves_coverAll`, `usage_preserves_linearity`,
  `usage_preserves_binderOK`, `usage_preserves_lin_cov`,
  `usage_preserves_cont_1shot`.

Every proof is fully constructive: no incomplete proof terms.

Status: the three catalogue entries `usage_preserves_coverAll`, `usage_preserves_lin_cov`
and `usage_preserves_cont_1shot` are closed here (together with the reusable structural
lemmas `noLoc_erase_of_typing`, `mem_termObligsσ_noLoc`, `cover_flow_l`,
`supported_coverAll`).  The remaining five entries
(`erase_preserves_typing`, `usage_preserves_linearity`, `usage_preserves_binderOK`,
`typing_implies_config_typing_lin_cov`, `typing_soundness_no_trap`) are not yet closed.
F-2 additionally lands the reusable context-shape lemma
`typing_out_ty` (types are preserved by `Typing`; only modalities/loans move), which is the
first building block of the usage invariant still needed for the linearity/binder theorems.

After the `Reg.le .topReg r` repair in `BridgeSpec`, the axiom footprint of every closed
theorem above is exactly `[propext, Quot.sound]`.
-/

namespace Irinquia.Proofs

/-! ## 1. Structural facts about the supported fragment

`SupportedFrag` is a side condition *paired with* a real `Typing` derivation.  The syntactic
obligations it carries (no continuation literals, the branch cover, single-use binders) can be
read off structurally, exactly as for `BridgeFrag`.
-/

/-- Every supported term erases to a term with no continuation-handle occurrence. -/
theorem supported_contOcc {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hf : SupportedFrag Δ Γ t a) :
    ∀ k : ContId, contOcc k (erase t) = 0 := by
  induction hf with
  | var _ _ => intro k; rfl
  | unit _ => intro k; rfl
  | pair _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | inl _ _ ih => intro k; exact ih k
  | inr _ _ ih => intro k; exact ih k
  | algPass _ _ => intro k; rfl
  | algAct _ _ => intro k; rfl
  | val _ ih => intro k; exact ih k
  | letIn _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | split _ _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | endReg _ ih => intro k; exact ih k
  | new _ _ _ _ ih => intro k; exact ih k
  | get _ _ _ ih => intro k; exact ih k
  | replace _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | withAlgPass _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | withAlgAct _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | lam _ _ _ _ _ _ ih => intro k; exact ih k
  | app _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | case _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, ih3 k]
  | roll _ _ _ ih => intro k; exact ih k
  | unroll _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | fix _ _ _ _ _ ih => intro k; exact ih k
  | resume _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]

/-- Erasure of a well-typed source term contains no location literal: `loc` has no typing
    rule and every other erasure clause preserves location-freeness of its subterms. -/
theorem noLoc_erase_of_typing {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Γ_out : Ctx tv d n}
    (h : Typing Δ Γ t a Γ_out) : noLoc (erase t) = true := by
  induction h <;> simp_all [erase, noLoc]

/-- `(a == a) = true`, computed with `Nat.beq_eq` so that no classical `BEq` instance
    (notably the derived one for `Reg`, which uses `Classical.choice`) is involved. -/
theorem faithful_nat_beq_self (a : Nat) : (a == a) = true := Nat.beq_eq.mpr rfl

/-- The indicator of a self-comparison is `1`. -/
theorem faithful_bit_self (a : Nat) : bit (a == a) = 1 := by rw [faithful_nat_beq_self]; rfl

/-- The multiplicity `bit (a == b)` is positive exactly when the indices agree. -/
theorem bit_pos_iff {a b : Nat} : 0 < bit (a == b) ↔ a = b := by
  constructor
  · intro h
    cases hb : (a == b)
    · rw [hb] at h
      exact absurd h (Nat.lt_irrefl 0)
    · exact Nat.beq_eq.mp hb
  · intro h
    subst h
    rw [faithful_bit_self]
    exact Nat.one_pos

/-- `bit (a == b)` is zero exactly when the indices differ. -/
theorem bit_zero_iff {a b : Nat} : bit (a == b) = 0 ↔ a ≠ b := by
  constructor
  · intro h hab
    subst hab
    rw [faithful_bit_self] at h
    exact Nat.one_ne_zero h
  · intro h
    cases hb : (a == b)
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) h

/-- `liftOblig` at the newly-bound level owns nothing. -/
theorem liftOblig_zero_app {n : Nat} (σ : Fin n → List Loc) :
    liftOblig σ (0 : Fin (n + 1)) = [] := by
  show Fin.cases [] σ (0 : Fin (n + 1)) = []
  rw [Fin.cases_zero]

/-- `liftOblig` at an older level is the original assignment. -/
theorem liftOblig_succ_app {n : Nat} (σ : Fin n → List Loc) (i : Fin n) :
    liftOblig σ i.succ = σ i := by
  show Fin.cases [] σ i.succ = σ i
  rw [Fin.cases_succ]

/-- **Membership characterisation of obligations.**  In a location-free erased term, a
    location belongs to the obligation list of an assignment exactly when the assignment
    gives it to a variable that the term uses in an owning position. -/
theorem mem_termObligsσ_noLoc {S : Store} {n : Nat} {σ : Fin n → List Loc} :
    ∀ {s : TermSort} (t : ETerm s n), noLoc t = true → ∀ l : Loc,
      (l ∈ termObligsσ S σ t ↔ ∃ x : Fin n, l ∈ σ x ∧ 0 < oblCount t x)
  | _, .var y, _, l => by
      constructor
      · intro h
        exact ⟨y, by simpa [termObligsσ] using h, by show 0 < bit (y.val == y.val); rw [faithful_bit_self]; exact Nat.one_pos⟩
      · rintro ⟨x, hx, hb⟩
        have hyx : y = x := Fin.ext (bit_pos_iff.mp (by simpa [oblCount] using hb))
        subst hyx
        simpa [termObligsσ] using hx
  | _, .unit, _, l => by simp [termObligsσ, oblCount]
  | _, .loc _, h, l => by simp [noLoc] at h
  | _, .lam e, h, l => by
      constructor
      · intro hm
        obtain ⟨x, hx, hb⟩ :=
          (mem_termObligsσ_noLoc (σ := liftOblig σ) e h l).mp (by simpa [termObligsσ] using hm)
        cases x using Fin.cases with
        | zero => simp [liftOblig_zero_app] at hx
        | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by simpa [oblCount] using hb⟩
      · rintro ⟨z, hz, hb⟩
        exact (mem_termObligsσ_noLoc (σ := liftOblig σ) e h l).mpr
          ⟨z.succ, by simpa [liftOblig_succ_app] using hz, by simpa [oblCount] using hb⟩
  | _, .pair v1 v2, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v1 h.1 l, mem_termObligsσ_noLoc v2 h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v1 x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x, hx, by omega⟩
  | _, .inl v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .inr v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .roll v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .algPass, _, l => by simp [termObligsσ, oblCount]
  | _, .algAct, _, l => by simp [termObligsσ, oblCount]
  | _, .contP _, _, l => by simp [termObligsσ, oblCount]
  | _, .contD _, _, l => by simp [termObligsσ, oblCount]
  | _, .recLam _, _, l => by simp [termObligsσ, oblCount]
  | _, .val v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .app v1 v2, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v1 h.1 l, mem_termObligsσ_noLoc v2 h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v1 x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x, hx, by omega⟩
  | _, .letReg e1 e2, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc e1 h.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e2 h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount e1 x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .split v e, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v h.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig (liftOblig σ)) e h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ y => cases y using Fin.cases with
            | zero =>
                rw [liftOblig_succ_app, liftOblig_zero_app] at hx
                exact absurd hx (by simp)
            | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x.succ.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .case v e1 e2, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v h.1.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e1 h.1.2 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e2 h.2 l]
      constructor
      · rintro ((⟨x, hx, hb⟩ | ⟨x, hx, hb⟩) | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v x
        · exact Or.inl (Or.inl ⟨x, hx, h1⟩)
        · by_cases h2 : 0 < oblCount e1 x.succ
          · exact Or.inl (Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, h2⟩)
          · exact Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .unroll v e, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v h.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .fix v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .absurd v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .borReg x e, h, l => by
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc (σ := liftOblig σ) e h l]
      constructor
      · rintro (hx | ⟨y, hy, hb⟩)
        · exact ⟨x, hx, by show 0 < bit (x.val == x.val) + oblCount e x.succ; rw [faithful_bit_self]; omega⟩
        · cases y using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hy
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hy, by omega⟩
      · rintro ⟨y, hy, hb⟩
        by_cases hyx : y = x
        · subst hyx
          exact Or.inl (by simpa using hy)
        · refine Or.inr ⟨y.succ, by simpa [liftOblig_succ_app] using hy, ?_⟩
          have hbit : bit (x.val == y.val) = 0 := by
            rw [bit_zero_iff]; exact fun h => hyx (Fin.ext h).symm
          have hb' : 0 < bit (x.val == y.val) + oblCount e y.succ := hb
          omega
  | _, .refNew _ v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .get v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .replace v1 v2, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v1 h.1 l, mem_termObligsσ_noLoc v2 h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v1 x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x, hx, by omega⟩
  | _, .projRef _ v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .withAlgPass v e, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v h.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .withAlgAct v e, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc v h.1 l,
        mem_termObligsσ_noLoc (σ := liftOblig σ) e h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · cases x using Fin.cases with
          | zero => simp [liftOblig_zero_app] at hx
          | succ z => exact ⟨z, by simpa [liftOblig_succ_app] using hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount v x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x.succ, by simpa [liftOblig_succ_app] using hx, by omega⟩
  | _, .resume vK _ v, h, l => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp only [termObligsσ, oblCount, List.mem_append]
      rw [mem_termObligsσ_noLoc vK h.1 l, mem_termObligsσ_noLoc v h.2 l]
      constructor
      · rintro (⟨x, hx, hb⟩ | ⟨x, hx, hb⟩)
        · exact ⟨x, hx, by omega⟩
        · exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, hb⟩
        by_cases h1 : 0 < oblCount vK x
        · exact Or.inl ⟨x, hx, h1⟩
        · exact Or.inr ⟨x, hx, by omega⟩
  | _, .allocLin _, _, l => by simp [termObligsσ, oblCount]
  | _, .consumeLin v, h, l => by
      simpa only [termObligsσ, oblCount] using mem_termObligsσ_noLoc v h l
  | _, .capture, _, l => by simp [termObligsσ, oblCount]



/-- Branch-cover flow: if every owning occurrence of the branch body's variable is owned by
    the scrutinee or the other branch, the same holds for the obligation lists. -/
theorem cover_flow_l {n : Nat}
    {sx sz : TermSort} {x : ETerm sx n} {z : ETerm sz (n + 1)} {y : EExpr (n + 1)}
    (hx : noLoc x = true) (hy : noLoc y = true) (hz : noLoc z = true)
    (hflow : ∀ k : Fin n, 0 < oblCount y k.succ → 0 < oblCount x k + oblCount z k.succ) :
    ∀ (S : Store) (σ : Fin n → List Loc) (l : Loc),
      l ∈ termObligsσ S (liftOblig σ) y →
      l ∈ termObligsσ S σ x ++ termObligsσ S (liftOblig σ) z := by
  intro S σ l hl
  obtain ⟨k, hk, hb⟩ := (mem_termObligsσ_noLoc y hy l).mp hl
  cases k using Fin.cases with
  | zero => rw [liftOblig_zero_app] at hk; exact absurd hk (by simp)
  | succ j =>
      have hp := hflow j hb
      rw [List.mem_append]
      by_cases h1 : 0 < oblCount x j
      · exact Or.inl ((mem_termObligsσ_noLoc x hx l).mpr
          ⟨j, by simpa [liftOblig_succ_app] using hk, h1⟩)
      · exact Or.inr ((mem_termObligsσ_noLoc z hz l).mpr
          ⟨j.succ, by simpa [liftOblig_succ_app] using hk, by omega⟩)

theorem usage_preserves_cont_1shot {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    (∀ k : ContId, contOcc k (erase e) = 0) ∧
    ContAccounting (erase e) [] [] := by
  have _ := ht
  have h0 := supported_contOcc hfrag
  refine ⟨h0, ContAccounting.mk (fun k => ?_)⟩
  simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0 k]

/-- Location-free supported terms satisfy the assignment-free branch cover in every store. -/
theorem supported_coverAll {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hf : SupportedFrag Δ Γ t a) :
    noLoc (erase t) = true → ∀ S : Store, CoverAll S (erase t) := by
  induction hf with
  | var _ _ => intro _ S; trivial
  | unit _ => intro _ S; trivial
  | pair _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | inl _ _ ih => intro hno S; exact ih (by simpa [erase, noLoc] using hno) S
  | inr _ _ ih => intro hno S; exact ih (by simpa [erase, noLoc] using hno) S
  | algPass _ _ => intro _ S; trivial
  | algAct _ _ => intro _ S; trivial
  | val _ ih => intro hno S; exact ih (by simpa [erase, noLoc] using hno) S
  | letIn _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | split _ _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | endReg _ ih => intro hno S; exact ih hno S
  | new _ _ _ _ ih =>
      intro hno S
      exact ih (by simpa [erase, noLoc] using hno) S
  | get _ _ _ ih =>
      intro hno S
      exact ih (by simpa [erase, noLoc] using hno) S
  | replace _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | withAlgPass _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | withAlgAct _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | lam _ _ _ _ _ _ ih =>
      intro hno S
      exact ih (by simpa [erase, noLoc] using hno) S
  | app _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | case _ _ _ _ _ _ _ hflow _ ihv ihe1 ihe2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ihv hno.1.1 S, ihe1 hno.1.2 S, ihe2 hno.2 S,
        cover_flow_l hno.1.1 hno.1.2 hno.2 (fun k hk => (hflow k).1 hk),
        cover_flow_l hno.1.1 hno.2 hno.1.2 (fun k hk => (hflow k).2 hk)⟩
  | roll _ _ _ ih =>
      intro hno S
      exact ih (by simpa [erase, noLoc] using hno) S
  | unroll _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | fix _ _ _ _ _ ih =>
      intro hno S
      exact ih (by simpa [erase, noLoc] using hno) S
  | resume _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩

theorem usage_preserves_coverAll {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (hfrag : SupportedFrag Δ Γ_in t a) :
    ∀ S : Store, CoverAll S (erase t) :=
  supported_coverAll hfrag (noLoc_erase_of_typing ht)

theorem usage_preserves_lin_cov {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    CoverAll srcS (erase e) ∧
    LinAccounting srcS (exprObligs srcS (erase e)) ∧
    NoConsumedLoc srcS (erase e) := by
  refine ⟨usage_preserves_coverAll ht hfrag srcS, ?_, ?_⟩
  · rw [exprObligs_nil_of_emptyCells srcS_emptyCells]
    exact src_accounting
  · exact noConsumedLoc_of_emptyCells srcS_emptyCells (erase e)

end Irinquia.Proofs

namespace Irinquia.Proofs

theorem extend_ty {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b Γ).get z.succ).ty = (Γ.get z).ty := rfl

theorem extend2_ty {tv d n : Nat} (b1 b2 : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b2 (Ctx.extend b1 Γ)).get z.succ.succ).ty = (Γ.get z).ty := rfl

theorem extend_get_succ {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    (Ctx.extend b Γ).get z.succ = Γ.get z := rfl

theorem extend_shiftR_ty {tv d n : Nat} (b : CtxEntry tv (d+1)) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b (Ctx.shiftR Γ)).get z.succ).ty = (Γ.get z).ty.shiftR := by
  rw [extend_get_succ]
  rw [ctx_shiftR_get]; rfl

theorem addLoan_ty {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (l : Loan d) (z : Fin n) :
    ((Ctx.addLoan Γ x l).get z).ty = (Γ.get z).ty := by
  by_cases h : x = z
  · subst h; rw [ctx_addLoan_get_self]
  · rw [ctx_addLoan_get_ne _ Γ h]

theorem extend_addLoan_shiftR_ty {tv d n : Nat} (b : CtxEntry tv (d+1))
    (Γ : Ctx tv d n) (x : Fin n) (l : Loan (d+1)) (z : Fin n) :
    ((Ctx.extend b ((Ctx.shiftR Γ).addLoan x l)).get z.succ).ty = (Γ.get z).ty.shiftR := by
  rw [extend_get_succ, addLoan_ty, ctx_shiftR_get]; rfl

theorem entryPop_ty {tv d : Nat} (b : CtxEntry tv (d+1)) :
    (entryPop b).ty = b.ty.strengthen.getD .unit := rfl

theorem typing_out_ty {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ t a Γ_out) : ∀ z : Fin n, (Γ_out.get z).ty = (Γ.get z).ty := by
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ x m'
      intro z
      by_cases hxz : x = z
      · subst hxz; rw [ctx_setMod_get_self]
      · rw [ctx_setMod_get_ne _ Γ hxz]
  | vUnit => intro z; rfl
  | vPair _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | vInl _ _ ih => intro z; exact ih z
  | vInr _ _ ih => intro z; exact ih z
  | vLam hk hcl hb hdis hwa hwb ih =>
      intro z
      obtain ⟨h1, h2, h3, -⟩ := hcl z
      exact h3
  | tVal _ ih => intro z; exact ih z
  | tApp _ _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      rw [extend_shiftR_ty] at hb
      rw [hb, ty_strengthen_shiftR]
      exact ih1 z
  | tSplit h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro z
      have hb := ih2 z.succ.succ
      rw [extend2_ty] at hb
      exact hb.trans (ih1 z)
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tFix _ ih => intro z; exact ih z
  | tAbsurd _ hs ih => intro z; exact (hs z).1.trans (ih z)
  | tBorrowLocal hcan hb hdis hls hstr ih =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hbody := ih z.succ
      rw [extend_addLoan_shiftR_ty] at hbody
      rw [extend_ty] at hbody
      rw [hbody, ty_strengthen_shiftR]
      rfl
  | tBorrowOuter hwf hcan hb hdis ih =>
      intro z
      have hbody := ih z.succ
      rw [extend_ty] at hbody
      rw [extend_ty] at hbody
      rw [addLoan_ty] at hbody
      exact hbody
  | tEndReg hsurv hb ih =>
      intro z
      have h := ih z
      rw [ctx_cut_get, entryCut_ty] at h
      exact h
  | tNew _ _ _ _ ih => intro z; exact ih z
  | tGet _ _ _ _ ih => intro z; exact ih z
  | tReplace _ _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tReborrow _ _ _ _ _ ih => intro z; exact ih z
  | tReborrowNested _ _ _ _ _ _ _ ih => intro z; exact ih z
  | tToDyn _ ih => intro z; exact ih z
  | tProjRefFst _ ih => intro z; exact ih z
  | tProjRefSnd _ ih => intro z; exact ih z
  | tSplitRef h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro z
      have hb := ih2 z.succ.succ
      rw [extend2_ty] at hb
      exact hb.trans (ih1 z)
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tWithAlgAct hproto h1 hle hup h2 hdis hls hstr ih1 ih2 =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hbody := ih2 z.succ
      rw [extend_ty] at hbody
      rw [extend_shiftR_ty] at hbody
      rw [hbody, ty_strengthen_shiftR]
      exact ih1 z
  | vRoll _ ih => intro z; exact ih z
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | vAlgAct hk => intro z; rfl
  | vAlgPass => intro z; rfl
  | tResume h1 h2 h3 h4 h5 hvK hv ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tSub _ hle ih => intro z; exact (hle z).1.trans (ih z)

/-! ## 3. Modality-level building blocks for the usage invariant -/

/-- Region lifting `shift_R` never changes a type's intrinsic modality. -/
theorem tyMod_shiftR {tv d : Nat} (Δ : TyEnv tv) :
    (a : Ty tv d) → tyMod Δ a.shiftR = tyMod Δ a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR Δ a, tyMod_shiftR Δ b]
  | .sum a b => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR Δ a, tyMod_shiftR Δ b]
  | .mu body => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR (Δ.extendTy .type) body]
  | .arrow _ _ _ _ => rfl
  | .forallTy k body => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR (Δ.extendTy k) body]
  | .forallReg _ _ _ _ => rfl
  | .forallMod _ _ a => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR Δ a]
  | .forallSig _ a => by
      simp only [Ty.shiftR, tyMod, tyMod_shiftR Δ a]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ _ _ => rfl
  | .dyn _ _ => rfl
  | .ref _ _ _ => rfl
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

/-- A supported *plain* type is droppable: its intrinsic modality has lower bound `l0`.
    (The two hypotheses are needed together: `TyPlain` alone accepts type variables, whose
    modality is read off `Δ`, while `SupportedTy` alone accepts linear products.) -/
theorem tyMod_lower_of_plain {tv d : Nat} (Δ : TyEnv tv) :
    (a : Ty tv d) → SupportedTy Δ a = true → TyPlain a = true → (tyMod Δ a).lower = .l0
  | .var _ => by intro h; simp [SupportedTy] at h
  | .unit => by intro _ _; rfl
  | .bot => by intro _ _; rfl
  | .prod a b => by
      intro hs hp
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [TyPlain, Bool.and_eq_true] at hp
      simp only [tyMod, Modality.meet, Lower.add]
      rw [tyMod_lower_of_plain Δ a hs.1 hp.1, tyMod_lower_of_plain Δ b hs.2 hp.2]
  | .sum a b => by
      intro hs hp
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [TyPlain, Bool.and_eq_true] at hp
      simp only [tyMod, Modality.meet, Lower.add]
      rw [tyMod_lower_of_plain Δ a hs.1 hp.1, tyMod_lower_of_plain Δ b hs.2 hp.2]
  | .mu body => by
      intro hs hp
      simp only [SupportedTy, Bool.and_eq_true, TyPlain] at hs hp
      show (tyMod (Δ.extendTy .type) body).lower = .l0
      exact tyMod_lower_of_plain (Δ.extendTy .type) body hs.2 hp
  | .arrow _ m _ _ => by
      intro _ hp
      simp only [TyPlain, Bool.and_eq_true] at hp
      simp only [tyMod]
      exact lower_eq_of_beq hp.1.1
  | .forallTy _ _ => by intro h; simp [SupportedTy] at h
  | .forallReg _ _ _ _ => by intro h; simp [SupportedTy] at h
  | .forallMod _ _ _ => by intro h; simp [SupportedTy] at h
  | .forallSig _ _ => by intro h; simp [SupportedTy] at h
  | .algPass _ m _ _ => by
      intro _ hp
      simp only [TyPlain] at hp
      simp only [tyMod]
      exact lower_eq_of_beq hp
  | .algAct _ m _ _ _ => by
      intro _ hp
      simp only [TyPlain, Bool.and_eq_true] at hp
      simp only [tyMod]
      exact lower_eq_of_beq hp.1
  | .dyn _ _ => by intro h; simp [SupportedTy] at h
  | .ref _ _ _ => by intro _ hp; simp [TyPlain] at hp
  | .contP _ _ _ _ => by intro _ hp; simp [TyPlain] at hp
  | .contD _ _ _ _ _ => by intro _ hp; simp [TyPlain] at hp

/-- `UseOut m m'` is the graph of `Modality.use`: `m'` is the leftover modality that one
    consumption step of `m` produces. -/
def UseOut (m m' : Modality) : Prop := Modality.use m = some m'

/-- The leftover modality of a consumption step is always discharged (`lower = l0`). -/
theorem useOut_zero : ∀ {m m' : Modality}, UseOut m m' → m'.lower = .l0 := by
  intro m m' h
  obtain ⟨l, u⟩ := m
  cases u with
  | u0 => simp only [UseOut, Modality.use] at h; cases h
  | u1 =>
      simp only [UseOut, Modality.use, Option.some.injEq] at h
      subst h
      rfl
  | uomega =>
      simp only [UseOut, Modality.use, Option.some.injEq] at h
      subst h
      rfl

/-- A modality is its own leftover exactly when it is fully consumed but keeps its
    multiplicative `uomega` permission (`any`). -/
theorem useOut_self : ∀ {m : Modality}, UseOut m m ↔ m.lower = .l0 ∧ m.upper = .uomega := by
  intro m
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> (simp only [UseOut, Modality.use]; decide)

/-- Consumption only ever lowers the obligation level: the leftover's `lower` is below the
    original's. -/
theorem useOut_le : ∀ {m m' : Modality}, UseOut m m' → Lower.le m'.lower m.lower = true := by
  intro m m' h
  rw [useOut_zero h]
  cases m with
  | mk l u => cases l <;> rfl

/-- Chaining a consumption step on a leftover changes nothing: leftovers are fixed points of
    `use` whenever they are themselves usable. -/
theorem useOut_trans : ∀ {m m' m'' : Modality}, UseOut m m' → UseOut m' m'' → m'' = m' := by
  intro m m' m'' h1 h2
  obtain ⟨l, u⟩ := m
  cases u with
  | u0 => simp only [UseOut, Modality.use] at h1; cases h1
  | u1 =>
      simp only [UseOut, Modality.use, Option.some.injEq] at h1
      subst h1
      simp only [UseOut, Modality.use] at h2
      cases h2
  | uomega =>
      simp only [UseOut, Modality.use, Option.some.injEq] at h1
      subst h1
      simp only [UseOut, Modality.use, Option.some.injEq] at h2
      exact h2.symm

end Irinquia.Proofs

