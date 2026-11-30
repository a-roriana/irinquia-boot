import Usage
import Proofs.Modality

/-!
# Layer 0 — leftover-context and modality-subtraction metatheory

The redesigned `Usage.lean` is the input–output leftover-context discipline: `CtxLe` orders
leftover contexts pointwise through `Modality.le`, and `Modality.use` performs a single
subtraction step whose result is discharged whenever it exists.  This module proves the
order facts of that discipline (reflexivity and transitivity of `Modality.le` and of
`CtxLe`) and the `use`/`discharged` bridge.  No `instance`, `notation` or other global
declaration is introduced here.
-/

namespace Irinquia.Proofs

/-- `Modality.le` is reflexive: both components are ordered trivially. -/
theorem modality_le_refl (m : Modality) :
    Modality.le m m = true := by
  cases m with
  | mk l u => cases l <;> cases u <;> rfl

/-- `Modality.le` is transitive; each component order is transitive, and the `uomega`
    escape clause of the lower component cannot chain into a strict lower increase. -/
theorem modality_le_trans (a b c : Modality) :
    Modality.le a b = true → Modality.le b c = true → Modality.le a c = true := by
  cases a with
  | mk al au =>
    cases b with
    | mk bl bu =>
      cases c with
      | mk cl cu =>
        cases al <;> cases bl <;> cases cl <;> cases au <;> cases bu <;> cases cu <;> decide

/-- A successful `Modality.use` always lands on a discharged leftover modality
    (`use` maps to `lower = l0` in every productive case). -/
theorem modality_use_discharged {m m' : Modality} :
    Modality.use m = some m' → m'.discharged = true := by
  intro h
  cases m with
  | mk l u =>
    cases u with
    | u0 => simp [Modality.use] at h
    | u1 => simp [Modality.use] at h; subst m'; rfl
    | uomega => simp [Modality.use] at h; subst m'; rfl

/-- `CtxLe` is reflexive: every entry keeps its type and loans, and its modality is
    `Modality.le`-reflexive. -/
theorem ctx_le_refl {tv d n : Nat} (Γ : Ctx tv d n) :
    CtxLe Γ Γ := by
  exact fun x => ⟨rfl, rfl, modality_le_refl _⟩

/-- `CtxLe` is transitive: type and loan equalities chain, and the modality component
    chains through `modality_le_trans`. -/
theorem ctx_le_trans {tv d n : Nat} {Γ1 Γ2 Γ3 : Ctx tv d n} :
    CtxLe Γ1 Γ2 → CtxLe Γ2 Γ3 → CtxLe Γ1 Γ3 := by
  intro h1 h2
  exact fun x =>
    let ⟨t12, l12, m12⟩ := h1 x
    let ⟨t23, l23, m23⟩ := h2 x
    ⟨t23.trans t12, l23.trans l12, modality_le_trans _ _ _ m12 m23⟩

end Irinquia.Proofs
