import Types
import Proofs.Region

namespace Irinquia.Proofs

theorem ty_strengthen_shiftR {tv d : Nat} (a : Ty tv d) :
    a.shiftR.strengthen = some a := by
  induction a <;> simp_all [Ty.shiftR, Ty.strengthen, reg_strengthen_shift]

end Irinquia.Proofs
