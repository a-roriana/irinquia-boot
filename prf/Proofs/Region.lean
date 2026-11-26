import Region

namespace Irinquia.Proofs

theorem reg_le_refl {d : Nat} (r : Reg d) :
    Reg.le r r = true := by
  cases r <;> simp [Reg.le]

theorem reg_le_trans {d : Nat} (a b c : Reg d) :
    Reg.le a b = true → Reg.le b c = true → Reg.le a c = true := by
  intro h1 h2
  cases a <;> cases b <;> cases c <;> simp [Reg.le] at h1 h2 ⊢ <;> exact Nat.le_trans h1 h2

theorem reg_strengthen_shift {d : Nat} (r : Reg d) :
    r.shift.strengthen = some r := by
  cases r <;> rfl

end Irinquia.Proofs
