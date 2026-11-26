import Usage
import Proofs.Modality

namespace Irinquia.Proofs

private theorem foldl_add_u0 {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => Upper.add acc .u0) .u0 = .u0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => exact ih

private theorem kflat_zero {d n : Nat} (x : Fin n) :
    Usage.kflat (Usage.zero (d := d)) x = .u0 := by
  simp [Usage.kflat, Usage.zero, foldl_add_u0]

theorem checkBinder_zero {d n : Nat} (x : Fin n) (m : Modality) :
    m.lower = .l0 → Usage.checkBinder x m (Usage.zero (d := d)) = true := by
  intro hm
  simp only [Usage.checkBinder]
  rw [kflat_zero]
  cases m with
  | mk l u =>
    simp only at hm
    subst hm
    cases u <;> rfl

theorem usage_le_refl {d n : Nat} (Ω : Usage d n) :
    Usage.Le Ω Ω := by
  refine ⟨fun z => modality_sat_refl (Ω.U z), ?_, ?_, ⟨fun _ h => h, fun _ h => h⟩⟩
  · intro z r
    cases Ω.K z r <;> rfl
  · intro z
    cases Ω.B z <;> rfl

end Irinquia.Proofs
