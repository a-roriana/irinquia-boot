import Modality

namespace Irinquia.Proofs

theorem upper_add_comm (a b : Upper) :
    Upper.add a b = Upper.add b a := by
  cases a <;> cases b <;> rfl

theorem upper_add_assoc (a b c : Upper) :
    Upper.add (Upper.add a b) c = Upper.add a (Upper.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem upper_mul_assoc (a b c : Upper) :
    Upper.mul (Upper.mul a b) c = Upper.mul a (Upper.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem upper_mul_distrib_left (a b c : Upper) :
    Upper.mul a (Upper.add b c) = Upper.add (Upper.mul a b) (Upper.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem upper_mul_distrib_right (a b c : Upper) :
    Upper.mul (Upper.add a b) c = Upper.add (Upper.mul a c) (Upper.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lower_le_trans (a b c : Lower)
    (h1 : Lower.le a b = true) (h2 : Lower.le b c = true) : Lower.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [Lower.le] at h1 h2 ⊢

theorem upper_le_trans (a b c : Upper)
    (h1 : Upper.le a b = true) (h2 : Upper.le b c = true) : Upper.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [Upper.le] at h1 h2 ⊢

theorem lower_le_antisymm (a b : Lower)
    (h1 : Lower.le a b = true) (h2 : Lower.le b a = true) : a = b := by
  cases a <;> cases b <;> simp [Lower.le] at h1 h2 ⊢

theorem upper_le_antisymm (a b : Upper)
    (h1 : Upper.le a b = true) (h2 : Upper.le b a = true) : a = b := by
  cases a <;> cases b <;> simp [Upper.le] at h1 h2 ⊢

theorem modality_sat_refl (m : Modality) :
    Modality.sat m m = true := by
  cases m with
  | mk l u => cases l <;> cases u <;> rfl

theorem modality_sat_trans (a b c : Modality) :
    Modality.sat a b = true → Modality.sat b c = true → Modality.sat a c = true := by
  rcases a with ⟨la, ua⟩
  rcases b with ⟨lb, ub⟩
  rcases c with ⟨lc, uc⟩
  intro h1 h2
  simp [Modality.sat] at h1 h2 ⊢
  exact ⟨lower_le_trans _ _ _ h2.1 h1.1, upper_le_trans _ _ _ h1.2 h2.2⟩

theorem modality_sat_antisymm (a b : Modality) :
    Modality.sat a b = true → Modality.sat b a = true → a = b := by
  rcases a with ⟨la, ua⟩
  rcases b with ⟨lb, ub⟩
  intro h1 h2
  simp [Modality.sat] at h1 h2
  have hl : la = lb := lower_le_antisymm _ _ h2.1 h1.1
  have hu : ua = ub := upper_le_antisymm _ _ h1.2 h2.2
  subst hl
  subst hu
  rfl

end Irinquia.Proofs
