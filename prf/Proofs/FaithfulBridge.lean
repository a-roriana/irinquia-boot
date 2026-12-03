import Init.Omega
import BridgeSpec
import Semantics
import Typing
import Proofs.TypingMeta
import Proofs.TypingMorph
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
  | algPass _ _ _ => intro k; rfl
  | algAct _ _ _ => intro k; rfl
  | val _ ih => intro k; exact ih k
  | letIn _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
  | split _ _ _ _ _ _ ih1 ih2 =>
      intro k; simp only [erase, contOcc, ih1 k, ih2 k]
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
  | algPass _ _ _ => intro _ S; trivial
  | algAct _ _ _ => intro _ S; trivial
  | val _ ih => intro hno S; exact ih (by simpa [erase, noLoc] using hno) S
  | letIn _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
  | split _ _ _ _ _ _ ih1 ih2 =>
      intro hno S
      simp only [erase, noLoc, Bool.and_eq_true] at hno
      exact ⟨ih1 hno.1 S, ih2 hno.2 S⟩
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

theorem extend_get_succ {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    (Ctx.extend b Γ).get z.succ = Γ.get z := rfl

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

/-! ## Usage linearity invariant (strengthened form of `usage_preserves_linearity`)

Pointwise on the context index, writing `qual(m)` for `m.lower = l1 ∧ m.upper ≤ u1`:

* **K1** a `qual` input entry leaves the rule as either a `qual` entry or a zeroed
  (`l0,u0`) entry;
* **K2** a `qual` input entry whose output still has `lower = l1` was never consumed;
* **K3** an input entry that is exactly `lin` and whose output dropped to `l0` was
  consumed exactly once;
* **K4** an input entry with `upper = u0` can never be used;
* **K5** a `dep` input entry stays `dep`;
* **K6** a `zero` input entry stays `zero`.

The six clauses are closed by every rule of a paired `Typing`/`SupportedFrag`
derivation and imply the catalogue statement (for an input that is exactly `lin`,
K1 puts the output in `qual ∪ {zero}`, so K2 and K3 apply). -/

def usageQual (m : Modality) : Prop :=
  m.lower = .l1 ∧ Upper.le m.upper .u1 = true

theorem Modality.eq_zero {m : Modality} (h : m.lower = .l0 ∧ m.upper = .u0) :
    m = Modality.zero := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

theorem Modality.eq_dep {m : Modality} (h : m.lower = .l1 ∧ m.upper = .u0) :
    m = Modality.dep := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

theorem Modality.dep_of_ne_l0 {m : Modality} (h0 : m.upper = .u0)
    (hl : m.lower ≠ .l0) : m = Modality.dep := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at hl h0
      have hlo : lo = Lower.l1 := by
        cases lo with
        | l0 => exact absurd rfl hl
        | l1 => rfl
      rw [hlo]
      exact Modality.eq_dep ⟨rfl, h0⟩

theorem Modality.dep_of_qual_ne_lin {m : Modality} (hq : usageQual m)
    (hne : m ≠ Modality.lin) : m = Modality.dep := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at hq hne
      have hlo : lo = Lower.l1 := hq.1
      rw [hlo] at hne ⊢
      cases up with
      | u0 => exact Modality.eq_dep ⟨rfl, rfl⟩
      | u1 => exact False.elim (hne rfl)
      | uomega => exact False.elim (absurd hq.2 (by simp [Upper.le]))

theorem Upper.le_trans3 {a b c : Upper} (h1 : Upper.le a b = true)
    (h2 : Upper.le b c = true) : Upper.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [Upper.le] at h1 h2 ⊢

theorem Modality.zero_of_le_zero {m : Modality} (h : Modality.le Modality.zero m = true) :
    m = Modality.zero := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at h
      simp only [Modality.le, Modality.zero, Upper.le, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩
      have hup : up = Upper.u0 := by
        cases up with
        | u0 => rfl
        | u1 => exact absurd h2 (by simp)
        | uomega => exact absurd h2 (by simp)
      subst hup
      have hlo : lo = Lower.l0 := by
        cases lo with
        | l0 => rfl
        | l1 =>
            have h' : (Lower.l0 == Lower.l1) = false := rfl
            have h'' : (Upper.u0 == Upper.uomega) = false := rfl
            rw [h', h''] at h1
            simp [Lower.le] at h1
      subst hlo
      rfl

theorem Modality.dep_of_le_dep {m : Modality} (h : Modality.le Modality.dep m = true) :
    m = Modality.dep := by
  cases hcm : m with
  | mk lo up =>
      rw [hcm] at h
      simp only [Modality.le, Modality.dep, Upper.le, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩
      have hup : up = Upper.u0 := by
        cases up with
        | u0 => rfl
        | u1 => exact absurd h2 (by simp)
        | uomega => exact absurd h2 (by simp)
      subst hup
      have hlo : lo = Lower.l1 := by
        cases lo with
        | l0 =>
            have h' : (Lower.l1 == Lower.l0) = false := rfl
            have h'' : (Upper.u0 == Upper.uomega) = false := rfl
            rw [h', h''] at h1
            simp [Lower.le] at h1
        | l1 => rfl
      subst hlo
      rfl

/-- The output entry of a closure capture is `qual` or `zero` when the input entry is
    `qual` (droppable/unlimited linear). -/
theorem closureEntry_out_qual_zero {tv d : Nat} {r : Reg d} {m : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r m bIn bBodyIn bBodyOut bOut)
    (hq : usageQual bIn.mod) :
    (bOut.mod = bIn.mod ∧ bBodyIn.mod = Modality.zero) ∨
      (bOut.mod = Modality.zero ∧ (bBodyIn.mod = bIn.mod ∨ bBodyIn.mod = Modality.zero)) := by
  obtain ⟨_, _, _, _, _, _, _, hcase⟩ := h
  rcases hcase with ⟨hzero, hout⟩ | ⟨_, hmu, hmatch⟩
  · exact Or.inl ⟨hout, hzero⟩
  · simp only [usageQual] at hq
    cases hc : m.upper with
    | u0 => exact False.elim (absurd hc hmu)
    | uomega =>
        cases hcm : m.lower with
        | l0 =>
            cases hbm : bIn.mod with
            | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hq
                cases up with
                | u0 => simp at hmatch
                | u1 => simp at hmatch
                | uomega => exact False.elim (absurd hq.2 (by simp [Upper.le]))
        | l1 =>
            cases hbm : bIn.mod with
            | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hq
                cases up with
                | u0 => simp at hmatch
                | u1 => simp at hmatch
                | uomega => exact False.elim (absurd hq.2 (by simp [Upper.le]))
    | u1 =>
        cases hcm : m.lower with
        | l0 =>
            cases hbm : bIn.mod with
            | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hq
                cases up with
                | u0 =>
                    have hl1 : lo = Lower.l1 := hq.1
                    rw [hl1] at hmatch
                    simp at hmatch
                | u1 =>
                    have hl1 : lo = Lower.l1 := hq.1
                    rw [hl1] at hmatch
                    simp at hmatch
                | uomega => exact False.elim (absurd hq.2 (by simp [Upper.le]))
        | l1 =>
            cases hbm : bIn.mod with
            | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hq
                cases up with
                | u0 => simp at hmatch
                | u1 =>
                    simp only at hmatch
                    rcases hmatch with ⟨hm1, hbo⟩
                    have hz : bOut.mod = Modality.zero := hbo
                    exact Or.inr ⟨hz, Or.inl hm1⟩
                | uomega => exact False.elim (absurd hq.2 (by simp [Upper.le]))

/-! ### The phantom protocol state of a type

The protocol state stored in a `contP` type (`Ty.contP r m g q`) is *phantom*: none of the
predicates of the fragment (`SupportedTy`, `SupportedCtx`, `tyMod`, `TyPlain`, `wfAt`,
`noPromptB`, `occTV`, `rtOfP`) inspects it.

`SupportedFrag.withAlgAct` nevertheless introduces its context entry with an *arbitrary*
state, so a fragment paired with a `Typing` derivation may disagree with it in exactly these
state ids.  `stripQ` erases them, and "the entry types agree modulo `stripQ`" is the invariant
the erasure induction carries (see `Proofs.EraseTyping`).

Note that `stripQ a = stripQ b` is an ordinary equality, so it is reflexive, symmetric and
transitive for free, and every constructor splits with `injection`. -/

/-- Erase the phantom protocol state of every `contP` occurring in a type. -/
def stripQ {tv d : Nat} : Ty tv d → Ty tv d
  | .var i              => .var i
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (stripQ a) (stripQ b)
  | .sum a b            => .sum (stripQ a) (stripQ b)
  | .mu body            => .mu (stripQ body)
  | .arrow r m a b      => .arrow r m (stripQ a) (stripQ b)
  | .forallTy k body    => .forallTy k (stripQ body)
  | .forallReg r m bd a => .forallReg r m bd (stripQ a)
  | .forallMod m1 m2 a  => .forallMod m1 m2 (stripQ a)
  | .forallSig s a      => .forallSig s (stripQ a)
  | .algPass r m s aid  => .algPass r m s aid
  | .algAct r m g b aid => .algAct r m g (stripQ b) aid
  | .dyn s b            => .dyn s (stripQ b)
  | .ref r m a          => .ref r m (stripQ a)
  | .contP r m g _      => .contP r m g 0
  | .contD r m g q b    => .contD r m g q (stripQ b)

@[simp] theorem stripQ_var {tv d : Nat} (i : Fin tv) : stripQ (.var i : Ty tv d) = .var i := rfl

@[simp] theorem stripQ_unit {tv d : Nat} : stripQ (.unit : Ty tv d) = .unit := rfl

@[simp] theorem stripQ_prod {tv d : Nat} (a b : Ty tv d) :
    stripQ (.prod a b) = .prod (stripQ a) (stripQ b) := rfl

@[simp] theorem stripQ_arrow {tv d : Nat} (r : Reg d) (m : Modality) (a b : Ty tv d) :
    stripQ (.arrow r m a b) = .arrow r m (stripQ a) (stripQ b) := rfl

@[simp] theorem stripQ_contP {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (q : StateId) :
    stripQ (.contP r m g q : Ty tv d) = .contP r m g 0 := rfl

@[simp] theorem stripQ_bot {tv d : Nat} : stripQ (.bot : Ty tv d) = .bot := rfl

@[simp] theorem stripQ_sum {tv d : Nat} (a b : Ty tv d) :
    stripQ (.sum a b) = .sum (stripQ a) (stripQ b) := rfl

@[simp] theorem stripQ_mu {tv d : Nat} (body : Ty (tv + 1) d) :
    stripQ (.mu body) = .mu (stripQ body) := rfl

@[simp] theorem stripQ_forallTy {tv d : Nat} (k : Kind) (body : Ty (tv + 1) d) :
    stripQ (.forallTy k body) = .forallTy k (stripQ body) := rfl

@[simp] theorem stripQ_forallReg {tv d : Nat} (r : Reg d) (m : Modality) (bd : Reg d) (a : Ty tv d) :
    stripQ (.forallReg r m bd a) = .forallReg r m bd (stripQ a) := rfl

@[simp] theorem stripQ_forallMod {tv d : Nat} (m1 m2 : Modality) (a : Ty tv d) :
    stripQ (.forallMod m1 m2 a) = .forallMod m1 m2 (stripQ a) := rfl

@[simp] theorem stripQ_forallSig {tv d : Nat} (s : SigId) (a : Ty tv d) :
    stripQ (.forallSig s a) = .forallSig s (stripQ a) := rfl

@[simp] theorem stripQ_algPass {tv d : Nat} (r : Reg d) (m : Modality) (s : SigId) (aid : AlgId) :
    stripQ (.algPass r m s aid : Ty tv d) = .algPass r m s aid := rfl

@[simp] theorem stripQ_algAct {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId)
    (b : Ty tv d) (aid : AlgId) :
    stripQ (.algAct r m g b aid) = .algAct r m g (stripQ b) aid := rfl

@[simp] theorem stripQ_dyn {tv d : Nat} (s : SigId) (b : Ty tv d) :
    stripQ (.dyn s b) = .dyn s (stripQ b) := rfl

@[simp] theorem stripQ_ref {tv d : Nat} (r : Reg d) (m : Modality) (a : Ty tv d) :
    stripQ (.ref r m a) = .ref r m (stripQ a) := rfl

@[simp] theorem stripQ_contD {tv d : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (q : StateId)
    (b : Ty tv d) :
    stripQ (.contD r m g q b) = .contD r m g q (stripQ b) := rfl

/-- `stripQ` commutes with the region shift. -/
theorem stripQ_shiftR {tv d : Nat} (a : Ty tv d) :
    stripQ a.shiftR = (stripQ a).shiftR := by
  induction a <;> simp_all [Ty.shiftR, Reg.shift]

/-- `stripQ`-congruence under the region shift. -/
theorem stripQ_shiftR_congr {tv d : Nat} {a b : Ty tv d} (h : stripQ a = stripQ b) :
    stripQ a.shiftR = stripQ b.shiftR := by
  rw [stripQ_shiftR, stripQ_shiftR, h]

/-- `tyMod(Δ, ·)` ignores the phantom protocol state. -/
theorem tyMod_stripQ {tv d : Nat} (Δ : TyEnv tv) :
    ∀ (a : Ty tv d), tyMod Δ (stripQ a) = tyMod Δ a := by
  intro a
  induction a with
  | mu body ih => simp only [stripQ_mu, tyMod, ih]
  | forallTy k body ih => simp only [stripQ_forallTy, tyMod, ih]
  | forallMod m1 m2 a ih => simp only [stripQ_forallMod, tyMod, ih]
  | forallSig s a ih => simp only [stripQ_forallSig, tyMod, ih]
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb => simp only [stripQ_prod, tyMod, iha, ihb]
  | sum a b iha ihb => simp only [stripQ_sum, tyMod, iha, ihb]
  | arrow r m a b iha ihb => rfl
  | forallReg r m bd a ih => rfl
  | algPass r m s aid => rfl
  | algAct r m g b aid ih => simp only [stripQ_algAct, tyMod]
  | dyn s b ih => simp only [stripQ_dyn, tyMod]
  | ref r m a ih => rfl
  | contP r m g q => rfl
  | contD r m g q b ih => simp only [stripQ_contD, tyMod]

theorem tyMod_congr {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (h : stripQ a = stripQ b) : tyMod Δ a = tyMod Δ b := by
  rw [← tyMod_stripQ Δ a, h, tyMod_stripQ Δ b]

set_option linter.unusedVariables false in
theorem usage_lin_gen {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (F_in : Ctx tv d n) (aF : Ty tv d), SupportedFrag Δ F_in t aF →
      ∀ z : Fin n, stripQ (F_in.get z).ty = stripQ (Γ_in.get z).ty →
        (usageQual (Γ_in.get z).mod →
          (((Γ_out.get z).mod.lower = .l1 ∧
              Upper.le (Γ_out.get z).mod.upper .u1 = true) ∨
            ((Γ_out.get z).mod.lower = .l0 ∧ (Γ_out.get z).mod.upper = .u0))) ∧
        (usageQual (Γ_in.get z).mod →
          ((Γ_out.get z).mod.lower = .l1 → oblCount (erase t) z = 0)) ∧
        ((Γ_in.get z).mod = Modality.lin →
          (tyMod Δ (Γ_in.get z).ty).lower = .l1 →
            ((Γ_out.get z).mod.lower = .l0 → oblCount (erase t) z = 1)) ∧
        ((Γ_in.get z).mod.upper = .u0 → oblCount (erase t) z = 0) ∧
        ((Γ_in.get z).mod = Modality.dep → (Γ_out.get z).mod = Modality.dep) ∧
        ((Γ_in.get z).mod = Modality.zero → (Γ_out.get z).mod = Modality.zero) := by
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ x m'
      intro F_in aF hfrag
      cases hfrag with
      | var x hg =>
          intro z hpt
          by_cases hx : z = x
          · rw [hx]
            have hmod : (Γ.setMod x m').get x = ⟨(Γ.get x).ty, m', (Γ.get x).loans⟩ :=
              ctx_setMod_get_self Γ x m'
            rw [hmod]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hq
              cases hcm : (Γ.get x).mod with
              | mk lo up =>
                  rw [hcm] at hq hu
                  cases up with
                  | u0 =>
                      have hnone : Modality.use ⟨lo, Upper.u0⟩ = none := rfl
                      rw [hnone] at hu
                      simp at hu
                  | u1 =>
                      have hsome : Modality.use ⟨lo, Upper.u1⟩
                        = some ⟨Lower.l0, Upper.u0⟩ := rfl
                      rw [hsome] at hu
                      injection hu with hmeq
                      subst hmeq
                      exact Or.inr (by simp)
                  | uomega => exact absurd hq (by simp [usageQual, Upper.le])
            · intro hq hout
              cases hcm : (Γ.get x).mod with
              | mk lo up =>
                  rw [hcm] at hq hu
                  cases up with
                  | u0 =>
                      have hnone : Modality.use ⟨lo, Upper.u0⟩ = none := rfl
                      rw [hnone] at hu
                      simp at hu
                  | u1 =>
                      have hsome : Modality.use ⟨lo, Upper.u1⟩
                        = some ⟨Lower.l0, Upper.u0⟩ := rfl
                      rw [hsome] at hu
                      injection hu with hmeq
                      subst hmeq
                      simp at hout
                  | uomega => exact absurd hq (by simp [usageQual, Upper.le])
            · intro hlin _hty hout
              have hsome : Modality.use Modality.lin
                = some ⟨Lower.l0, Upper.u0⟩ := rfl
              rw [hlin, hsome] at hu
              injection hu with hmeq
              subst hmeq
              -- `bit (x.val == x.val) = 1`: the `Nat` `BEq` reflexivity must come from the
              -- constructive `faithful_bit_self`, not from the classical `BEq.rfl` instance
              -- (`Nat`'s `ReflBEq` runs through `Std.LawfulBEqOrd`, hence `TransOrd`).
              simp only [oblCount, erase]
              exact faithful_bit_self _
            · intro h4
              exfalso
              cases hcm : (Γ.get x).mod with
              | mk lo up =>
                  rw [hcm] at h4 hu
                  cases up with
                  | u0 =>
                      have hnone : Modality.use ⟨lo, Upper.u0⟩ = none := rfl
                      rw [hnone] at hu
                      simp at hu
                  | u1 => simp at h4
                  | uomega => simp at h4
            · intro hdep
              exfalso
              cases hcm : (Γ.get x).mod with
              | mk lo up =>
                  rw [hcm] at hdep hu
                  cases up with
                  | u0 =>
                      have hnone : Modality.use ⟨lo, Upper.u0⟩ = none := rfl
                      rw [hnone] at hu
                      simp at hu
                  | u1 => simp [Modality.dep] at hdep
                  | uomega => simp [Modality.dep] at hdep
            · intro hzero
              exfalso
              cases hcm : (Γ.get x).mod with
              | mk lo up =>
                  rw [hcm] at hzero hu
                  cases up with
                  | u0 =>
                      have hnone : Modality.use ⟨lo, Upper.u0⟩ = none := rfl
                      rw [hnone] at hu
                      simp at hu
                  | u1 => simp [Modality.zero] at hzero
                  | uomega => simp [Modality.zero] at hzero
          · have hne : (Ctx.setMod Γ x m').get z = Γ.get z :=
              ctx_setMod_get_ne n Γ (fun hc => hx hc.symm) m'
            rw [hne]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hq
              exact Or.inl hq
            · intro _h _hout
              simp only [oblCount, erase]
              rw [bit_zero_iff]
              exact fun h => hx (Fin.ext h).symm
            · intro hlin _hty hout
              exfalso
              rw [hlin] at hout
              simp [Modality.lin] at hout
            · intro _h
              simp only [oblCount, erase]
              rw [bit_zero_iff]
              exact fun h => hx (Fin.ext h).symm
            · intro hdep
              rw [hdep]
            · intro hzero
              rw [hzero]
  | vUnit =>
      intro F_in aF hfrag
      cases hfrag with
      | unit hg =>
          intro z hpt
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine fun hq => Or.inl hq
          · refine fun _h _o => rfl
          · refine fun hlin _hty hout => absurd hout (by rw [hlin]; simp [Modality.lin])
          · refine fun _h => rfl
          · refine fun hdep => hdep
          · refine fun hzero => hzero
  | vPair h1 h2 =>
      rename_i d n Γ0 Γ1 Γ2 v1 v2 a1 a2 ih1 ih2
      intro F_in aF hfrag
      cases hfrag with
      | pair hf1 hf2 =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := ih1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := ih2 F_in _ hf2 z
            (hpt.trans (congrArg stripQ (typing_out_ty h1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            cases hc1 : c11 hq with
            | inl hq1 =>
                have e1 : oblCount (erase v1) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase v2) z = 0 := c22 hq1 hout
                simp only [erase, oblCount] at e1 e2 ⊢
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty h1 z]
              exact hty
            cases hc1 : c11 hq0 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase v1) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase v2) z = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount] at e1 e2 ⊢
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase v1) z = 1 :=
                  c13 hlin hty (by rw [h1z]; rfl)
                have e2 : oblCount (erase v2) z = 0 :=
                  c24 (by rw [h1z]; rfl)
                simp only [erase, oblCount] at e1 e2 ⊢
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [c16 h0z]; rfl)
              simp only [erase, oblCount] at e1 e2 ⊢
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [h1d]; rfl)
              simp only [erase, oblCount] at e1 e2 ⊢
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)

  | vInl _ hk =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | inl hf hs =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | vInr _ hk =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | inr hf hs =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | tVal _ =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | val hf =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | tFix REC =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | fix hf _ _ _ _ =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | tNew _ _ _ REC =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | new _ _ _ hf =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | tGet _ _ _ REC =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | get _ _ hf =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | vRoll REC =>
      rename_i IH
      intro F_in aF hfrag
      cases hfrag with
      | roll hf _ _ =>
          intro z hpt
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in _ hf z hpt
          simp only [erase, oblCount]
          exact ⟨c1, c2, c3, c4, c5, c6⟩
  | vAlgAct HK =>
      intro F_in aF hfrag
      cases hfrag with
      | algAct hm hg hs =>
          intro z hpt
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq; exact Or.inl hq
          · intro _h _o; exact rfl
          · intro hlin _hty hout
            exfalso
            rw [hlin] at hout
            simp [Modality.lin] at hout
          · intro _h; exact rfl
          · intro hdep; exact hdep
          · intro hzero; exact hzero
  | vAlgPass =>
      intro F_in aF hfrag
      cases hfrag with
      | algPass hm hg hs =>
          intro z hpt
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq; exact Or.inl hq
          · intro _h _o; exact rfl
          · intro hlin _hty hout
            exfalso
            rw [hlin] at hout
            simp [Modality.lin] at hout
          · intro _h; exact rfl
          · intro hdep; exact hdep
          · intro hzero; exact hzero

  | tAbsurd _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tBorrowLocal _ _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tBorrowOuter _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tReborrow _ _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tReborrowNested _ _ _ _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tToDyn _ =>
      intro F_in aF hfrag
      cases hfrag
  | tProjRefFst _ =>
      intro F_in aF hfrag
      cases hfrag
  | tProjRefSnd _ =>
      intro F_in aF hfrag
      cases hfrag
  | tSplitRef _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tCaseRef _ _ _ _ _ =>
      intro F_in aF hfrag
      cases hfrag
  | tReplace HK R1 R2 =>
      rename_i d n Γ0 Γ1 Γ2 r v1 v2 a IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | replace hf1 hf2 =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := IH2 F_in _ hf2 z
            (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase v1) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase v2) z = 0 := c22 hq1 hout
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase v1) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase v2) z = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase v1) z = 1 :=
                  c13 hlin hty (by rw [h1z]; rfl)
                have e2 : oblCount (erase v2) z = 0 :=
                  c24 (by rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)
  | tResume P IR DD OB HUP R1 R2 =>
      rename_i d n Γ0 Γ1 Γ2 r g proto qD beta qP mK vK v bRet IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | resume _ hf1 hf2 _ _ =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := IH2 F_in _ hf2 z
            (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase vK) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase v) z = 0 := c22 hq1 hout
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase vK) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase v) z = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase vK) z = 1 :=
                  c13 hlin hty (by rw [h1z]; rfl)
                have e2 : oblCount (erase v) z = 0 :=
                  c24 (by rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase vK) z = 0 := c14 h0
              have e2 : oblCount (erase v) z = 0 :=
                c24 (by rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase vK) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase v) z = 0 :=
                c24 (by rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)

  | tSub REC HCX =>
      rename_i d n Γ_in Γ_mid Γ_out t a IH
      intro F_in aF hfrag
      intro z hpt
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := IH F_in aF hfrag z hpt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hq
        cases h11 : c1 hq with
        | inl hq1 =>
            left
            obtain ⟨_, _, hlem⟩ := HCX z
            simp only [Modality.le, Bool.and_eq_true] at hlem
            rcases hlem with ⟨hA, hB⟩
            cases hc : (Γ_out.get z).mod.lower with
            | l0 =>
                exfalso
                rw [hq1.1, hc] at hA
                have h' : (Lower.l1 == Lower.l0) = false := rfl
                rw [h'] at hA
                simp [Lower.le] at hA
            | l1 =>
                exact ⟨rfl, Upper.le_trans3 hB hq1.2⟩
        | inr hq1 =>
            right
            have h1z : (Γ_mid.get z).mod = Modality.zero := Modality.eq_zero hq1
            obtain ⟨_, _, hlem⟩ := HCX z
            rw [h1z] at hlem
            have h2z := Modality.zero_of_le_zero hlem
            rw [h2z]
            simp [Modality.zero]
      · intro hq hout
        cases h11 : c1 hq with
        | inl hq1 => exact c2 hq hq1.1
        | inr hq1 =>
            exfalso
            have h1z : (Γ_mid.get z).mod = Modality.zero := Modality.eq_zero hq1
            obtain ⟨_, _, hlem⟩ := HCX z
            rw [h1z] at hlem
            have h2z := Modality.zero_of_le_zero hlem
            rw [h2z] at hout
            simp [Modality.zero] at hout
      · intro hlin hty hout
        have hq0 : usageQual (Γ_in.get z).mod := by
          rw [hlin]
          exact ⟨rfl, rfl⟩
        cases h11 : c1 hq0 with
        | inl hq1 =>
            by_cases hlin1 : (Γ_mid.get z).mod = Modality.lin
            · exfalso
              obtain ⟨_, _, hlem⟩ := HCX z
              simp only [Modality.le] at hlem
              rw [hlin1, hout] at hlem
              have h1' : (Modality.lin.lower == Lower.l0) = false := rfl
              have h2' : (Lower.le Modality.lin.lower Lower.l0) = false := rfl
              have h3' : (Modality.lin.upper == Upper.uomega) = false := rfl
              rw [h1', h2', h3'] at hlem
              simp at hlem
            · exfalso
              have h1d : (Γ_mid.get z).mod = Modality.dep :=
                Modality.dep_of_qual_ne_lin hq1 hlin1
              obtain ⟨_, _, hlem⟩ := HCX z
              rw [h1d] at hlem
              have h2z := Modality.dep_of_le_dep hlem
              rw [h2z] at hout
              simp [Modality.dep] at hout
        | inr hq1 =>
            have h1z : (Γ_mid.get z).mod = Modality.zero := Modality.eq_zero hq1
            exact c3 hlin hty (by rw [h1z]; rfl)
      · intro h0
        exact c4 h0
      · intro hdep
        have h1d := c5 hdep
        obtain ⟨_, _, hlem⟩ := HCX z
        rw [h1d] at hlem
        exact Modality.dep_of_le_dep hlem
      · intro hzero
        have h1z := c6 hzero
        obtain ⟨_, _, hlem⟩ := HCX z
        rw [h1z] at hlem
        exact Modality.zero_of_le_zero hlem
  | tApp R1 R2 HLE =>
      rename_i d n Γ0 Γ1 Γ2 v1 v2 r m a b IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | app hf1 hf2 =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := IH2 F_in _ hf2 z
            (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase v1) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase v2) z = 0 := c22 hq1 hout
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase v1) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase v2) z = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase v1) z = 1 :=
                  c13 hlin hty (by rw [h1z]; rfl)
                have e2 : oblCount (erase v2) z = 0 :=
                  c24 (by rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase v1) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase v2) z = 0 :=
                c24 (by rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)

  | tUnroll R1 R2 HDIS =>
      rename_i d n Γ0 Γ1 Γ2 v body e b m_out IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | unroll hf1 _ _ _ hf2 =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := IH2 _ _ hf2 z.succ
            (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase v) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase e) z.succ = 0 := c22 hq1 hout
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase v) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase e) z.succ = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d : (Γ2.get z).mod = Modality.dep := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase v) z = 1 :=
                  c13 hlin hty (by
                    show (Γ1.get z).mod.lower = Lower.l0
                    rw [h1z]; rfl)
                have e2 : oblCount (erase e) z.succ = 0 :=
                  c24 (by
                    show (Γ1.get z).mod.upper = Upper.u0
                    rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase v) z = 0 := c14 h0
              have e2 : oblCount (erase e) z.succ = 0 :=
                c24 (by
                  show (Γ1.get z).mod.upper = Upper.u0
                  rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase v) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase e) z.succ = 0 :=
                c24 (by
                  show (Γ1.get z).mod.upper = Upper.u0
                  rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)
  | tWithAlgPass R1 HLE R2 HDIS =>
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 sig aid vAlg e bRet m0_out IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | withAlgPass _ hf1 hf2 =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨c21, c22, c23, c24, c25, c26⟩ := IH2 _ _ hf2 z.succ
            (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 => exact c21 hq1
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := c26 h1z
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase vAlg) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase e) z.succ = 0 := c22 hq1 hout
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := c26 h1z
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase vAlg) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase e) z.succ = 1 := c23 hlin1 hty1 hout
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d : (Γ2.get z).mod = Modality.dep := c25 h1d
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase vAlg) z = 1 :=
                  c13 hlin hty (by
                    show (Γ1.get z).mod.lower = Lower.l0
                    rw [h1z]; rfl)
                have e2 : oblCount (erase e) z.succ = 0 :=
                  c24 (by
                    show (Γ1.get z).mod.upper = Upper.u0
                    rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase vAlg) z = 0 := c14 h0
              have e2 : oblCount (erase e) z.succ = 0 :=
                c24 (by
                  show (Γ1.get z).mod.upper = Upper.u0
                  rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase vAlg) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase e) z.succ = 0 :=
                c24 (by
                  show (Γ1.get z).mod.upper = Upper.u0
                  rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact c25 (c15 hdep)
          · intro hzero
            exact c26 (c16 hzero)

  | tLet R1 HK R2 HDIS HLS HSTR =>
      rename_i d n Γ0 Γ1 Γ2 e1 e2 a bBody b m_x_out ls_x_out IH1 IH2
      intro F_in aF hfrag
      cases hfrag with
      | letIn hf1 _ _ hf2 _ =>
          intro z hpt
          obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
          obtain ⟨d21, d22, d23, d24, d25, d26⟩ := IH2 _ _ hf2 z.succ (by
            rw [extend_get_succ, ctx_shiftR_get, extend_get_succ, ctx_shiftR_get, entryShiftR, entryShiftR]
            exact stripQ_shiftR_congr (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm))
          simp only [ctx_popLocal_get, entryPop]

          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hq
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                exact d21 (by
                  rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                  exact hq1)
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := d26 (by
                  rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                  exact h1z)
                rw [h2z]
                simp [Modality.zero]
          · intro hq hout
            have h11 := c11 hq
            cases h11 with
            | inl hq1 =>
                have e1 : oblCount (erase e1) z = 0 := c12 hq hq1.1
                have e2 : oblCount (erase e2) z.succ = 0 := d22
                  (by rw [extend_get_succ, ctx_shiftR_get, entryShiftR]; exact hq1)
                  (by rw [extend_get_succ]; exact hout)
                simp only [erase, oblCount]
                omega
            | inr hq1 =>
                exfalso
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have h2z : (Γ2.get z).mod = Modality.zero := d26 (by
                  rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                  exact h1z)
                rw [h2z] at hout
                simp [Modality.zero] at hout
          · intro hlin hty hout
            have hq0 : usageQual (Γ0.get z).mod := by
              rw [hlin]
              exact ⟨rfl, rfl⟩
            have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
              rw [typing_out_ty R1 z]
              exact hty
            have h11 := c11 hq0
            cases h11 with
            | inl hq1 =>
                by_cases hlin1 : (Γ1.get z).mod = Modality.lin
                · have e1 : oblCount (erase e1) z = 0 := c12 hq0 hq1.1
                  have e2 : oblCount (erase e2) z.succ = 1 := d23
                    (by rw [extend_get_succ, ctx_shiftR_get, entryShiftR]; exact hlin1)
                    (by
                      rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                      show (tyMod Δ ((Γ1.get z).ty.shiftR)).lower = Lower.l1
                      rw [tyMod_shiftR]
                      exact hty1)
                    (by rw [extend_get_succ]; exact hout)
                  simp only [erase, oblCount]
                  omega
                · exfalso
                  have h1d : (Γ1.get z).mod = Modality.dep :=
                    Modality.dep_of_qual_ne_lin hq1 hlin1
                  have h2d : (Γ2.get z).mod = Modality.dep := d25 (by
                    rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                    exact h1d)
                  rw [h2d] at hout
                  simp [Modality.dep] at hout
            | inr hq1 =>
                have h1z : (Γ1.get z).mod = Modality.zero :=
                  Modality.eq_zero hq1
                have e1 : oblCount (erase e1) z = 1 :=
                  c13 hlin hty (by rw [h1z]; rfl)
                have e2 : oblCount (erase e2) z.succ = 0 :=
                  d24 (by
                    rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                    rw [h1z]; rfl)
                simp only [erase, oblCount]
                omega
          · intro h0
            by_cases hl0 : (Γ0.get z).mod.lower = .l0
            · have h0z : (Γ0.get z).mod = Modality.zero :=
                Modality.eq_zero ⟨hl0, h0⟩
              have e1 : oblCount (erase e1) z = 0 := c14 h0
              have e2 : oblCount (erase e2) z.succ = 0 :=
                d24 (by
                  rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                  rw [c16 h0z]; rfl)
              simp only [erase, oblCount]
              omega
            · have h0d : (Γ0.get z).mod = Modality.dep :=
                Modality.dep_of_ne_l0 h0 hl0
              have e1 : oblCount (erase e1) z = 0 := c14 h0
              have h1d := c15 h0d
              have e2 : oblCount (erase e2) z.succ = 0 :=
                d24 (by
                  rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                  rw [h1d]; rfl)
              simp only [erase, oblCount]
              omega
          · intro hdep
            exact d25 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              exact c15 hdep)
          · intro hzero
            exact d26 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              exact c16 hzero)
  | vLam HK HCL REC HDIS HWA HWB =>
    rename_i d n Γ_in Γ_bodyIn Γ_bodyOut Γ_out r mC a b e m_arg_out IH
    intro F_in aF hfrag
    intro z hpt
    cases hfrag with
    | lam _ _ _ _ _ hf =>
      obtain ⟨hcl1, hcl2, hcl3, hl1, hl2, hl3, hdisz, hcase⟩ := HCL z
      obtain ⟨d21, d22, d23, d24, d25, d26⟩ := IH _ _ hf z.succ (by
        rw [extend_get_succ]; exact hpt.trans (congrArg stripQ hcl1).symm)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- clause 1
        intro hq
        rcases closureEntry_out_qual_zero (HCL z) hq with ⟨hout2, _⟩ | ⟨hz, _⟩
        · rw [hout2]
          exact Or.inl hq
        · rw [hz]
          simp [Modality.zero]
      · -- clause 2
        intro hq hout
        rcases closureEntry_out_qual_zero (HCL z) hq with ⟨_, hzero2⟩ | ⟨hz, _⟩
        · simp only [erase, oblCount]
          exact d24 (by rw [extend_get_succ]; rw [hzero2]; rfl)
        · rw [hz] at hout
          simp [Modality.zero] at hout
      · -- clause 3
        intro hlin hty hout
        have hq : usageQual (Γ_in.get z).mod := by rw [hlin]; exact ⟨rfl, rfl⟩
        rcases closureEntry_out_qual_zero (HCL z) hq with ⟨hout2, _⟩ | ⟨hz, bodydisj⟩
        · rw [hout2] at hout
          rw [hlin] at hout
          exact absurd hout (by simp [Modality.lin])
        · rw [hz] at hout
          rcases bodydisj with hm1 | hzero2
          · simp only [erase, oblCount]
            exact d23 (by rw [extend_get_succ]; rw [hm1]; exact hlin)
              (by rw [extend_get_succ]; rw [hcl1]; exact hty)
              (by
                rw [extend_get_succ]
                simp only [Modality.discharged] at hdisz
                exact lower_eq_of_beq hdisz)
          · exfalso
            rcases hcase with ⟨_, hout2⟩ | ⟨_, _, hmatch⟩
            · rw [hout2] at hz
              rw [hlin] at hz
              simp [Modality.lin, Modality.zero] at hz
            rw [hlin] at hmatch
            simp only [Modality.lin] at hmatch
            cases hc : mC.upper with
            | u0 =>
              cases hcm : mC.lower with
              | l0 =>
                rw [hc, hcm] at hmatch
                simp at hmatch
              | l1 =>
                rw [hc, hcm] at hmatch
                simp at hmatch
            | u1 =>
              cases hcm : mC.lower with
              | l0 =>
                rw [hc, hcm] at hmatch
                simp at hmatch
              | l1 =>
                rw [hc, hcm] at hmatch
                simp only at hmatch
                rcases hmatch with ⟨hm1, _⟩
                rw [hzero2] at hm1
                simp [Modality.zero] at hm1
            | uomega =>
              cases hcm : mC.lower with
              | l0 =>
                rw [hc, hcm] at hmatch
                simp at hmatch
              | l1 =>
                rw [hc, hcm] at hmatch
                simp at hmatch
      · -- clause 4
        intro hup
        rcases hcase with ⟨hzero, _⟩ | ⟨_, _, hmatch⟩
        · simp only [erase, oblCount]
          exact d24 (by rw [extend_get_succ]; rw [hzero]; rfl)
        · exfalso
          cases hc : mC.upper with
          | u0 =>
            cases hcm : mC.lower with
            | l0 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
            | l1 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
          | u1 =>
            cases hcm : mC.lower with
            | l0 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
            | l1 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
          | uomega =>
            cases hcm : mC.lower with
            | l0 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
            | l1 =>
              cases hbm : (Γ_in.get z).mod with
              | mk lo up =>
                rw [hc, hcm, hbm] at hmatch
                rw [hbm] at hup
                have hu : up = Upper.u0 := hup
                rw [hu] at hmatch
                simp at hmatch
      · -- clause 5
        intro hdep
        rcases hcase with ⟨_, hout2⟩ | ⟨_, _, hmatch⟩
        · rw [hout2]
          exact hdep
        · cases hc : mC.upper with
          | u0 =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hdep] at hmatch
              simp at hmatch
            | l1 =>
              rw [hc, hcm, hdep] at hmatch
              simp at hmatch
          | u1 =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hdep] at hmatch
              simp [Modality.dep] at hmatch
            | l1 =>
              rw [hc, hcm, hdep] at hmatch
              simp [Modality.dep] at hmatch
          | uomega =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hdep] at hmatch
              simp [Modality.dep] at hmatch
            | l1 =>
              rw [hc, hcm, hdep] at hmatch
              simp [Modality.dep] at hmatch
      · -- clause 6
        intro hzero
        rcases hcase with ⟨hzero2, hout2⟩ | ⟨_, _, hmatch⟩
        · rw [hout2]
          exact hzero
        · cases hc : mC.upper with
          | u0 =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hzero] at hmatch
              simp at hmatch
            | l1 =>
              rw [hc, hcm, hzero] at hmatch
              simp at hmatch
          | u1 =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hzero] at hmatch
              simp [Modality.zero] at hmatch
            | l1 =>
              rw [hc, hcm, hzero] at hmatch
              simp [Modality.zero] at hmatch
          | uomega =>
            cases hcm : mC.lower with
            | l0 =>
              rw [hc, hcm, hzero] at hmatch
              simp [Modality.zero] at hmatch
            | l1 =>
              rw [hc, hcm, hzero] at hmatch
              simp [Modality.zero] at hmatch

  | tSplit R1 R2 HDIS2 HDIS1 =>
    rename_i d n Γ0 Γ1 Γ2 v a1 a2 b e m1_out m2_out IH1 IH2
    intro F_in aF hfrag
    intro z hpt
    cases hfrag with
    | split hf1 _ _ _ _ hf =>
      obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
      obtain ⟨d21, d22, d23, d24, d25, d26⟩ :=
        IH2 _ _ hf z.succ.succ (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hq
        have h11 := c11 hq
        cases h11 with
        | inl hq1 => exact d21 hq1
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ2.get z).mod = Modality.zero := d26 h1z
          rw [h2z]
          simp [Modality.zero]
      · intro hq hout
        have h11 := c11 hq
        cases h11 with
        | inl hq1 =>
          have e1 : oblCount (erase v) z = 0 := c12 hq hq1.1
          have e2 : oblCount (erase e) z.succ.succ = 0 := d22 hq1
            (by rw [extend_get_succ, extend_get_succ]; exact hout)
          simp only [erase, oblCount]
          omega
        | inr hq1 =>
          exfalso
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ2.get z).mod = Modality.zero := d26 h1z
          rw [h2z] at hout
          simp [Modality.zero] at hout
      · intro hlin hty hout
        have hq0 : usageQual (Γ0.get z).mod := by rw [hlin]; exact ⟨rfl, rfl⟩
        have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
          rw [typing_out_ty R1 z]
          exact hty
        have h11 := c11 hq0
        cases h11 with
        | inl hq1 =>
          by_cases hlin1 : (Γ1.get z).mod = Modality.lin
          · have e1 : oblCount (erase v) z = 0 := c12 hq0 hq1.1
            have e2 : oblCount (erase e) z.succ.succ = 1 := d23 hlin1 hty1 hout
            simp only [erase, oblCount]
            omega
          · exfalso
            have h1d : (Γ1.get z).mod = Modality.dep :=
              Modality.dep_of_qual_ne_lin hq1 hlin1
            have h2d : (Γ2.get z).mod = Modality.dep := d25 h1d
            rw [h2d] at hout
            simp [Modality.dep] at hout
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have e1 : oblCount (erase v) z = 1 :=
            c13 hlin hty (by rw [h1z]; rfl)
          have e2 : oblCount (erase e) z.succ.succ = 0 :=
            d24 (by rw [extend_get_succ, extend_get_succ]; rw [h1z]; rfl)
          simp only [erase, oblCount]
          omega
      · intro h0
        by_cases hl0 : (Γ0.get z).mod.lower = .l0
        · have h0z : (Γ0.get z).mod = Modality.zero :=
            Modality.eq_zero ⟨hl0, h0⟩
          have e1 : oblCount (erase v) z = 0 := c14 h0
          have e2 : oblCount (erase e) z.succ.succ = 0 :=
            d24 (by rw [extend_get_succ, extend_get_succ]; rw [c16 h0z]; rfl)
          simp only [erase, oblCount]
          omega
        · have h0d : (Γ0.get z).mod = Modality.dep :=
            Modality.dep_of_ne_l0 h0 hl0
          have e1 : oblCount (erase v) z = 0 := c14 h0
          have h1d := c15 h0d
          have e2 : oblCount (erase e) z.succ.succ = 0 :=
            d24 (by rw [extend_get_succ, extend_get_succ]; rw [h1d]; rfl)
          simp only [erase, oblCount]
          omega
      · intro hdep
        exact d25 (c15 hdep)
      · intro hzero
        exact d26 (c16 hzero)

  | tCase R1 R2 R3 HDIS1 HDIS2 =>
    rename_i d n Γ0 Γ1 Γ_out v a1 a2 b e1 e2 m1_out m2_out IH1 IH2 IH3
    intro F_in aF hfrag
    intro z hpt
    cases hfrag with
    | case hf1 _ _ _ _ hf2 hf3 hflow huses =>
      obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
      obtain ⟨d21, d22, d23, d24, d25, d26⟩ :=
        IH2 _ _ hf2 z.succ (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
      obtain ⟨f21, f22, f23, f24, f25, f26⟩ :=
        IH3 _ _ hf3 z.succ (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hq
        have h11 := c11 hq
        cases h11 with
        | inl hq1 => exact d21 hq1
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ_out.get z).mod = Modality.zero := d26 h1z
          rw [h2z]
          simp [Modality.zero]
      · intro hq hout
        have h11 := c11 hq
        cases h11 with
        | inl hq1 =>
          have ev : oblCount (erase v) z = 0 := c12 hq hq1.1
          have ea : oblCount (erase e1) z.succ = 0 := d22 hq1
            (by rw [extend_get_succ]; exact hout)
          have eb : oblCount (erase e2) z.succ = 0 := f22 hq1
            (by rw [extend_get_succ]; exact hout)
          simp only [erase, oblCount]
          omega
        | inr hq1 =>
          exfalso
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ_out.get z).mod = Modality.zero := d26 h1z
          rw [h2z] at hout
          simp [Modality.zero] at hout
      · intro hlin hty hout
        have hq0 : usageQual (Γ0.get z).mod := by rw [hlin]; exact ⟨rfl, rfl⟩
        have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
          rw [typing_out_ty R1 z]
          exact hty
        have htyF : (tyMod Δ (F_in.get z).ty).lower = .l1 := by
          rw [tyMod_congr hpt]
          exact hty
        have huses0 : oblCount (erase e1) z.succ = 0 ∧ oblCount (erase e2) z.succ = 0 :=
          huses z htyF
        have h11 := c11 hq0
        cases h11 with
        | inl hq1 =>
          by_cases hlin1 : (Γ1.get z).mod = Modality.lin
          · have ev : oblCount (erase v) z = 0 := c12 hq0 hq1.1
            have ea : oblCount (erase e1) z.succ = 1 := d23 hlin1 hty1 hout
            have eb : oblCount (erase e2) z.succ = 1 := f23 hlin1 hty1 hout
            have hz1 := huses0.1
            have hz2 := huses0.2
            simp only [erase, oblCount]
            omega
          · exfalso
            have h1d : (Γ1.get z).mod = Modality.dep :=
              Modality.dep_of_qual_ne_lin hq1 hlin1
            have h2d : (Γ_out.get z).mod = Modality.dep := d25 h1d
            rw [h2d] at hout
            simp [Modality.dep] at hout
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have ev : oblCount (erase v) z = 1 :=
            c13 hlin hty (by rw [h1z]; rfl)
          have hz1 := huses0.1
          have hz2 := huses0.2
          simp only [erase, oblCount]
          omega
      · intro h0
        by_cases hl0 : (Γ0.get z).mod.lower = .l0
        · have h0z : (Γ0.get z).mod = Modality.zero :=
            Modality.eq_zero ⟨hl0, h0⟩
          have ev : oblCount (erase v) z = 0 := c14 h0
          have ea : oblCount (erase e1) z.succ = 0 :=
            d24 (by rw [extend_get_succ]; rw [c16 h0z]; rfl)
          have eb : oblCount (erase e2) z.succ = 0 :=
            f24 (by rw [extend_get_succ]; rw [c16 h0z]; rfl)
          simp only [erase, oblCount]
          omega
        · have h0d : (Γ0.get z).mod = Modality.dep :=
            Modality.dep_of_ne_l0 h0 hl0
          have ev : oblCount (erase v) z = 0 := c14 h0
          have h1d := c15 h0d
          have ea : oblCount (erase e1) z.succ = 0 :=
            d24 (by rw [extend_get_succ]; rw [h1d]; rfl)
          have eb : oblCount (erase e2) z.succ = 0 :=
            f24 (by rw [extend_get_succ]; rw [h1d]; rfl)
          simp only [erase, oblCount]
          omega
      · intro hdep
        exact d25 (c15 hdep)
      · intro hzero
        exact d26 (c16 hzero)

  | tWithAlgAct HP R1 HLE HUP R2 HDIS HLS HSTR =>
    rename_i d n Γ0 Γ1 Γ2 r rAlg m0 g proto aid vAlg e bBody bRet m0_out ls0_out IH1 IH2
    intro F_in aF hfrag
    intro z hpt
    cases hfrag with
    | withAlgAct _ hf1 hf2 _ =>
      obtain ⟨c11, c12, c13, c14, c15, c16⟩ := IH1 F_in _ hf1 z hpt
      obtain ⟨d21, d22, d23, d24, d25, d26⟩ :=
        IH2 _ _ hf2 z.succ (by
            rw [extend_get_succ, ctx_shiftR_get, extend_get_succ, ctx_shiftR_get, entryShiftR, entryShiftR]
            exact stripQ_shiftR_congr (hpt.trans (congrArg stripQ (typing_out_ty R1 z)).symm))
      simp only [ctx_popLocal_get, entryPop]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hq
        have h11 := c11 hq
        cases h11 with
        | inl hq1 =>
          exact d21 (by
            rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
            exact hq1)
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ2.get z).mod = Modality.zero := d26 (by
            rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
            exact h1z)
          rw [h2z]
          simp [Modality.zero]
      · intro hq hout
        have h11 := c11 hq
        cases h11 with
        | inl hq1 =>
          have ev : oblCount (erase vAlg) z = 0 := c12 hq hq1.1
          have eb : oblCount (erase e) z.succ = 0 := d22
            (by rw [extend_get_succ, ctx_shiftR_get, entryShiftR]; exact hq1)
            (by rw [extend_get_succ]; exact hout)
          simp only [erase, oblCount]
          omega
        | inr hq1 =>
          exfalso
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have h2z : (Γ2.get z).mod = Modality.zero := d26 (by
            rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
            exact h1z)
          rw [h2z] at hout
          simp [Modality.zero] at hout
      · intro hlin hty hout
        have hq0 : usageQual (Γ0.get z).mod := by
          rw [hlin]
          exact ⟨rfl, rfl⟩
        have hty1 : (tyMod Δ (Γ1.get z).ty).lower = .l1 := by
          rw [typing_out_ty R1 z]
          exact hty
        have h11 := c11 hq0
        cases h11 with
        | inl hq1 =>
          by_cases hlin1 : (Γ1.get z).mod = Modality.lin
          · have ev : oblCount (erase vAlg) z = 0 := c12 hq0 hq1.1
            have eb : oblCount (erase e) z.succ = 1 := d23
              (by rw [extend_get_succ, ctx_shiftR_get, entryShiftR]; exact hlin1)
              (by
                rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
                show (tyMod Δ ((Γ1.get z).ty.shiftR)).lower = Lower.l1
                rw [tyMod_shiftR]
                exact hty1)
              (by rw [extend_get_succ]; exact hout)
            simp only [erase, oblCount]
            omega
          · exfalso
            have h1d : (Γ1.get z).mod = Modality.dep :=
              Modality.dep_of_qual_ne_lin hq1 hlin1
            have h2d : (Γ2.get z).mod = Modality.dep := d25 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              exact h1d)
            rw [h2d] at hout
            simp [Modality.dep] at hout
        | inr hq1 =>
          have h1z : (Γ1.get z).mod = Modality.zero := Modality.eq_zero hq1
          have ev : oblCount (erase vAlg) z = 1 :=
            c13 hlin hty (by rw [h1z]; rfl)
          have eb : oblCount (erase e) z.succ = 0 :=
            d24 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              rw [h1z]; rfl)
          simp only [erase, oblCount]
          omega
      · intro h0
        by_cases hl0 : (Γ0.get z).mod.lower = .l0
        · have h0z : (Γ0.get z).mod = Modality.zero :=
            Modality.eq_zero ⟨hl0, h0⟩
          have ev : oblCount (erase vAlg) z = 0 := c14 h0
          have eb : oblCount (erase e) z.succ = 0 :=
            d24 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              rw [c16 h0z]; rfl)
          simp only [erase, oblCount]
          omega
        · have h0d : (Γ0.get z).mod = Modality.dep :=
            Modality.dep_of_ne_l0 h0 hl0
          have ev : oblCount (erase vAlg) z = 0 := c14 h0
          have h1d := c15 h0d
          have eb : oblCount (erase e) z.succ = 0 :=
            d24 (by
              rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
              rw [h1d]; rfl)
          simp only [erase, oblCount]
          omega
      · intro hdep
        exact d25 (by
          rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
          exact c15 hdep)
      · intro hzero
        exact d26 (by
          rw [extend_get_succ, ctx_shiftR_get, entryShiftR]
          exact c16 hzero)

/-! ## 4. Supported types under the region shift, and the binder side condition

`usage_preserves_binderOK` has to answer the machine's `BinderOK` premise from the *usage*
information of the paired `Typing`/`SupportedFrag` derivation.  The only residue of the
fragment it needs is that the binder type is a *supported* type: on supported types the erased
modality `(rtOfP σ a).modality.lower` and the intrinsic modality `(tyMod Δ a).lower` agree
(the single divergent constructor, `.contD`, is forced to `l1` by `SupportedTy`).

The three pieces below are independent of `Typing`:

* `supportedTy_shiftR` — `SupportedTy` is invariant under the region shift;
* `supportedFrag_get_supportedTy` — every entry of a fragment context has a supported type
  (the binder entry included, which is what `usage_preserves_binderOK` needs);
* `supportedTy_modality_lower` — the modality agreement on supported types.
-/

theorem reg_le_shift {d : Nat} (a b : Reg d) : Reg.le a.shift b.shift = Reg.le a b := by
  cases a <;> cases b <;> simp [Reg.shift, Reg.le] <;> omega

theorem reg_le_top_shift {d : Nat} (r : Reg d) : Reg.le .topReg r.shift = Reg.le .topReg r := by
  cases r <;> rfl

theorem reg_wfAt_shift {d : Nat} (r b : Reg d) : (r.shift).wfAt (b.shift) = r.wfAt b := by
  cases r <;> cases b <;> simp [Reg.shift, Reg.wfAt, Reg.le] <;> omega

theorem wfAt_shiftR {tv d : Nat} (r : Reg d) (a : Ty tv d) :
    (a.shiftR).wfAt r.shift = a.wfAt r := by
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod x y ihx ihy => simp only [Ty.shiftR, Ty.wfAt, ihx, ihy]
  | sum x y ihx ihy => simp only [Ty.shiftR, Ty.wfAt, ihx, ihy]
  | mu body ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | arrow r' m x y ihx ihy =>
      simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift, ihx, ihy]
  | forallTy k body ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | forallReg r' m bd a ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift, ih]
  | forallMod m1 m2 a ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | forallSig s a ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | algPass r' m s aid => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift]
  | algAct r' m g bd aid ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift, ih]
  | dyn s bd ih => simp only [Ty.shiftR, Ty.wfAt, ih]
  | ref r' m a ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift, ih]
  | contP r' m g q => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift]
  | contD r' m g q bd ih => simp only [Ty.shiftR, Ty.wfAt, reg_wfAt_shift, ih]

theorem tyPlain_shiftR {tv d : Nat} (a : Ty tv d) : TyPlain (a.shiftR) = TyPlain a := by
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod x y ihx ihy => simp only [Ty.shiftR, ihx, ihy, TyPlain]
  | sum x y ihx ihy => simp only [Ty.shiftR, ihx, ihy, TyPlain]
  | mu body ih => simp only [Ty.shiftR, ih, TyPlain]
  | arrow r m x y ihx ihy => simp only [Ty.shiftR, ihx, ihy, TyPlain]
  | forallTy k body ih => simp only [Ty.shiftR, ih, TyPlain]
  | forallReg r m bd a ih => simp only [Ty.shiftR, ih, TyPlain]
  | forallMod m1 m2 a ih => simp only [Ty.shiftR, ih, TyPlain]
  | forallSig s a ih => simp only [Ty.shiftR, ih, TyPlain]
  | algPass r m s aid => rfl
  | algAct r m g bd aid ih => simp only [Ty.shiftR, ih, TyPlain]
  | dyn s bd => rfl
  | ref r m a => rfl
  | contP r m g q => rfl
  | contD r m g q bd => rfl

theorem occTV_shiftR {tv d : Nat} (n : Nat) (a : Ty tv d) :
    Ty.occTV n (a.shiftR) = Ty.occTV n a := by
  induction a generalizing n with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod x y ihx ihy => simp only [Ty.shiftR, Ty.occTV, ihx, ihy]
  | sum x y ihx ihy => simp only [Ty.shiftR, Ty.occTV, ihx, ihy]
  | mu body ih => simp only [Ty.shiftR, Ty.occTV]; exact ih (n + 1)
  | arrow r m x y ihx ihy => simp only [Ty.shiftR, Ty.occTV, ihx, ihy]
  | forallTy k body ih => simp only [Ty.shiftR, Ty.occTV]; exact ih (n + 1)
  | forallReg r m bd a ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | forallMod m1 m2 a ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | forallSig s a ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | algPass r m s aid => rfl
  | algAct r m g bd aid ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | dyn s bd ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | ref r m a ih => simp only [Ty.shiftR, Ty.occTV, ih]
  | contP r m g q => rfl
  | contD r m g q bd ih => simp only [Ty.shiftR, Ty.occTV, ih]

theorem muFlat_shiftR {tv d : Nat} (body : Ty (tv + 1) d) :
    Ty.muFlat (body.shiftR) = Ty.muFlat body := by
  simp only [Ty.muFlat, occTV_shiftR]

/-- The supported-type predicate is invariant under the `+1` region shift. -/
theorem supportedTy_shiftR {tv d : Nat} : ∀ (Δ : TyEnv tv) (a : Ty tv d),
    SupportedTy Δ (a.shiftR) = SupportedTy Δ a := by
  intro Δ a
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod x y ihx ihy => simp only [Ty.shiftR, SupportedTy, ihx Δ, ihy Δ]
  | sum x y ihx ihy => simp only [Ty.shiftR, SupportedTy, ihx Δ, ihy Δ]
  | mu body ih => simp only [Ty.shiftR, SupportedTy, muFlat_shiftR]; rw [ih]
  | arrow r m x y ihx ihy =>
      simp only [Ty.shiftR, SupportedTy, wfAt_shiftR, reg_le_top_shift, tyPlain_shiftR,
        ihx Δ, ihy Δ]
  | forallTy k body ih => rfl
  | forallReg r m bd a ih => rfl
  | forallMod m1 m2 a ih => rfl
  | forallSig s a ih => rfl
  | algPass r m s aid => rfl
  | algAct r m g bd aid ih => simp only [Ty.shiftR, SupportedTy, ih Δ]
  | dyn s bd => rfl
  | ref r m a ih => simp only [Ty.shiftR, SupportedTy, wfAt_shiftR, ih Δ]
  | contP r m g q => rfl
  | contD r m g q bd ih => simp only [Ty.shiftR, SupportedTy, ih Δ]

theorem supportedTy_shiftR_inv {tv d : Nat} {Δ : TyEnv tv} {a : Ty tv d}
    (h : SupportedTy Δ (a.shiftR) = true) : SupportedTy Δ a = true := by
  rw [supportedTy_shiftR] at h
  exact h

/-- Every entry of a fragment context carries a supported type.  Each rule of the fragment
    either leaves the context alone, extends it with a supported binder type, or shifts it by
    one region (`letIn`, `withAlgAct`), which preserves the types;
    the leaves (`var`, `unit`, `algPass`, `algAct`, `lam`) carry `SupportedCtx` outright. -/
theorem supportedFrag_get_supportedTy {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hf : SupportedFrag Δ Γ t a) :
    ∀ x : Fin n, SupportedTy Δ (Γ.get x).ty = true := by
  induction hf with
  | var x hctx => exact fun y => (hctx y).1
  | unit hctx => exact fun y => (hctx y).1
  | pair h1 h2 ih1 ih2 => exact ih1
  | inl h1 hsty ih => exact ih
  | inr h1 hsty ih => exact ih
  | algPass hm hctx hsty => exact fun y => (hctx y).1
  | algAct hm hctx hsty => exact fun y => (hctx y).1
  | val h1 ih => exact ih
  | letIn h1 hsty hq h2 hstr ih1 ih2 => exact ih1
  | split h1 s1 s2 q1 q2 h2 ih1 ih2 => exact ih1
  | new hr hnp hsty h1 ih => exact ih
  | get hm hobl h1 ih => exact ih
  | replace h1 h2 ih1 ih2 => exact ih1
  | withAlgPass hm0 h1 h2 ih1 ih2 => exact ih1
  | withAlgAct hm0 h1 h2 hstr ih1 ih2 =>
      intro x
      have h := ih2 x.succ
      rwa [extend_get_succ, ctx_shiftR_get, entryShiftR_ty, supportedTy_shiftR] at h
  | lam hctx hsty h0 h1 hq hbody ih => exact fun y => (hctx y).1
  | app h1 h2 ih1 ih2 => exact ih1
  | case h1 s1 s2 q1 q2 h3 h4 hflow h0 ihv ihe1 ihe2 => exact ihv
  | roll h1 hmf hsty ih => exact ih
  | unroll h1 hmf hsty hq h2 ih1 ih2 => exact ih1
  | fix h1 hrec hwf hnp hobl ih => exact ih
  | resume hmK h1 h2 hb hp ih1 ih2 => exact ih1

theorem lower_eq_l1_of_beq {l : Lower} (h : (l == .l1) = true) : l = .l1 := by
  cases l
  · exact (Bool.false_ne_true h).elim
  · rfl

/-- On a *supported* type the intrinsic modality and the erased modality agree on the `l0`
    obligation.  The only constructor where `tyMod` and `rtOfP` can disagree is `.contD`, whose
    erasure is always the linear `.contD _ _`; `SupportedTy` forces such a handle to be
    `l1`/`u1`, so the agreement holds. -/
theorem supportedTy_modality_lower {tv d : Nat} : ∀ (Δ : TyEnv tv) (σ : Fin d → Nat)
    (a : Ty tv d), SupportedTy Δ a = true →
      (rtOfP σ a).modality.lower = (tyMod Δ a).lower := by
  intro Δ σ a
  induction a with
  | var i => intro h; simp [SupportedTy] at h
  | unit => intro _; rfl
  | bot => intro _; rfl
  | prod x y ihx ihy =>
      intro h
      simp only [SupportedTy, Bool.and_eq_true] at h
      simp only [rtOfP, RTy.modality, tyMod, Modality.meet, ihx Δ σ h.1, ihy Δ σ h.2]
  | sum x y ihx ihy =>
      intro h
      simp only [SupportedTy, Bool.and_eq_true] at h
      simp only [rtOfP, RTy.modality, tyMod, Modality.meet, ihx Δ σ h.1, ihy Δ σ h.2]
  | mu body ih =>
      intro h
      simp only [SupportedTy, Bool.and_eq_true] at h
      simp only [rtOfP, RTy.modality, tyMod]
      exact ih (Δ.extendTy .type) σ h.2
  | arrow r m x y ihx ihy =>
      intro _
      rcases m with ⟨lo, up⟩
      cases lo <;> rfl
  | forallTy k body ih => intro h; simp [SupportedTy] at h
  | forallReg r m bd a ih => intro h; simp [SupportedTy] at h
  | forallMod m1 m2 a ih => intro h; simp [SupportedTy] at h
  | forallSig s a ih => intro h; simp [SupportedTy] at h
  | algPass r m s aid =>
      intro _
      rcases m with ⟨lo, up⟩
      cases lo <;> rfl
  | algAct r m g bd aid ih =>
      intro _
      rcases m with ⟨lo, up⟩
      cases lo <;> rfl
  | dyn s bd ih => intro _; rfl
  | ref r m a ih =>
      intro _
      rcases m with ⟨lo, up⟩
      cases lo <;> rfl
  | contP r m g q =>
      intro _
      rcases m with ⟨lo, up⟩
      cases lo <;> rfl
  | contD r m g q bd ih =>
      intro h
      simp only [SupportedTy, Bool.and_eq_true] at h
      rcases m with ⟨lo, up⟩
      cases lo
      · exact absurd h.1.1 Bool.false_ne_true
      · rfl

/-- **The binder side condition from usage information.**  A binder of type `a` and modality
    `m` whose body `e` is typed-and-supported, whose output modality is discharged, and whose
    input modality matches the intrinsic modality of `a`, is a legitimate runtime binder:
    either the erasure of `a` is droppable, or the body consumes the binder exactly once. -/
theorem usage_preserves_binderOK {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {a b : Ty tv d} {m m_out : Modality}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b)
    (hdis : m_out.discharged = true)
    (haff : m.lower = .l1 → m.upper = .u1)
    (hmod : m.lower = (tyMod Δ a).lower) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := supportedFrag_get_supportedTy hfrag 0
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  cases hl : m.lower with
  | l0 => exact Or.inl (by rw [hlow, ← hmod, hl])
  | l1 =>
      refine Or.inr ?_
      -- the binder is `lin`, and the `Typing` output entry is discharged, so the body
      -- consumes it exactly once (clause K3 of the usage invariant).
      have hlin : m = Modality.lin := by
        have hu : m.upper = .u1 := haff hl
        rcases m with ⟨lo, up⟩
        simp only [Modality.lin]
        rw [show lo = Lower.l1 from hl, show up = Upper.u1 from hu]
      have htyl : (tyMod Δ a).lower = .l1 := by rw [← hmod, hl]
      have hdis' : m_out.lower = .l0 :=
        lower_eq_of_beq (by simpa [Modality.discharged] using hdis)
      have hkey : oblCount (erase e) (0 : Fin (n + 1)) = 1 :=
        (usage_lin_gen ht (Ctx.extend ⟨a, m, []⟩ Γ_in) b hfrag (0 : Fin (n + 1)) rfl).2.2.1
          hlin htyl hdis'
      have hce := oblCount_eq_usesLevel (sizeOf (erase e)) (N := n + 1) (erase e) rfl
        (0 : Fin (n + 1))
      exact hce.symm.trans hkey

/-! ## 5. Binder side conditions in the shapes the erasure induction needs

`usage_preserves_binderOK` is stated for the *exact* context shapes `⟨a, m, []⟩` on the way in
and `⟨a, m_out, []⟩` on the way out.  Two rules of the paired `Typing` derivation present
different shapes, and both are consumed by the bridge:

* **`tLet`** returns the binder entry with an arbitrary loan list
  `⟨a.shiftR, m_x_out, ls_x_out⟩` (`ls_x_out.filterMap Loan.strengthen = []`), so the empty-loan
  shape does not apply;
* **`vLam`** binds its body variable at modality `Modality.meet (tyMod Δ a) m`, so the `hmod`
  premise (`m.lower = (tyMod Δ a).lower`) is not available verbatim.

Both are recovered from `usage_preserves_binderOK`; neither needs new usage information — loans
are irrelevant to the occurrence count, and the `meet` shape is resolved by a case split on
`(tyMod Δ a).lower`. -/

/-- The binder side condition with an arbitrary loan list on the *output* entry (`tLet`). -/
theorem usage_binderOK_loans {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {a b : Ty tv d} {m m_out : Modality} {ls : List (Loan d)}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b (Ctx.extend ⟨a, m_out, ls⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b)
    (hdis : m_out.discharged = true)
    (haff : m.lower = .l1 → m.upper = .u1)
    (hmod : m.lower = (tyMod Δ a).lower) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := supportedFrag_get_supportedTy hfrag 0
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  cases hl : m.lower with
  | l0 => exact Or.inl (by rw [hlow, ← hmod, hl])
  | l1 =>
      refine Or.inr ?_
      have hlin : m = Modality.lin := by
        have hu : m.upper = .u1 := haff hl
        rcases m with ⟨lo, up⟩
        simp only [Modality.lin]
        rw [show lo = Lower.l1 from hl, show up = Upper.u1 from hu]
      have htyl : (tyMod Δ a).lower = .l1 := by rw [← hmod, hl]
      have hdis' : m_out.lower = .l0 :=
        lower_eq_of_beq (by simpa [Modality.discharged] using hdis)
      have hkey : oblCount (erase e) (0 : Fin (n + 1)) = 1 :=
        (usage_lin_gen ht (Ctx.extend ⟨a, m, []⟩ Γ_in) b hfrag (0 : Fin (n + 1)) rfl).2.2.1
          hlin htyl hdis'
      have hce := oblCount_eq_usesLevel (sizeOf (erase e)) (N := n + 1) (erase e) rfl
        (0 : Fin (n + 1))
      exact hce.symm.trans hkey

/-- The binder side condition for `vLam`'s body: the bound variable's modality is
    `Modality.meet (tyMod Δ a) m`.  On a *supported* `a` the `meet` either keeps the `l0`
    obligation (so the affine branch of `BinderOK` applies) or collapses to `lin`, where the
    `hmod` premise of `usage_preserves_binderOK` holds definitionally. -/
theorem usage_binderOK_meet {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {a b : Ty tv d} {m m_out : Modality}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_in) e b
      (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_in) e b)
    (hdis : m_out.discharged = true)
    (haff : (Modality.meet (tyMod Δ a) m).lower = .l1 →
      (Modality.meet (tyMod Δ a) m).upper = .u1) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := supportedFrag_get_supportedTy hfrag 0
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  cases hl : (tyMod Δ a).lower with
  | l0 => exact Or.inl (by rw [hlow, hl])
  | l1 =>
      -- `meet` then has `lower = l1`, so its `upper = u1` by `haff`: the binder is exactly `lin`,
      -- and `lin.lower = l1 = (tyMod Δ a).lower` discharges `hmod`.
      have hbl : (Modality.meet (tyMod Δ a) m).lower = .l1 := by
        show Lower.add (tyMod Δ a).lower m.lower = .l1
        rw [hl]
        rfl
      refine usage_preserves_binderOK ht hfrag hdis haff ?_
      rw [hbl, hl]

end Irinquia.Proofs
