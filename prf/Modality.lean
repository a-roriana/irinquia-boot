namespace Irinquia

/-- Lower consumption obligation: `l0` (droppable) < `l1` (must be consumed). -/
inductive Lower where
  | l0
  | l1
  deriving DecidableEq, Repr, BEq

/-- Upper permission bound: `u0` < `ueps` < `u1` < `uomega`. -/
inductive Upper where
  | u0
  | ueps
  | u1
  | uomega
  deriving DecidableEq, Repr, BEq

/-- 2 x 4 = 8-element modality contract lattice `Lower × Upper`. -/
structure Modality where
  lower : Lower
  upper : Upper
  deriving DecidableEq, Repr, BEq

/-- Exact borrow provenance kind (`formal.typ` Section 6.1): only shared (`u_ε`) or exclusive (`u_1`). -/
inductive BorrowKind where
  | shared
  | excl
  deriving DecidableEq, Repr, BEq

def BorrowKind.toUpper : BorrowKind → Upper
  | .shared => .ueps
  | .excl   => .u1

def BorrowKind.toRefMod : BorrowKind → Modality
  | .shared => ⟨.l0, .uomega⟩  -- `Ref r any T`
  | .excl   => ⟨.l0, .u1⟩      -- `Ref r aff T`

namespace Lower

def le : Lower → Lower → Bool
  | .l0, _ => true
  | .l1, .l1 => true
  | .l1, .l0 => false

def add : Lower → Lower → Lower
  | .l0, .l0 => .l0
  | _, _ => .l1

def mul : Lower → Lower → Lower
  | .l1, .l1 => .l1
  | _, _ => .l0

def meet : Lower → Lower → Lower
  | .l1, .l1 => .l1
  | _, _ => .l0

end Lower

namespace Upper

def le : Upper → Upper → Bool
  | .u0, _ => true
  | .ueps, .u0 => false
  | .ueps, _ => true
  | .u1, .u1 => true
  | .u1, .uomega => true
  | .u1, _ => false
  | .uomega, .uomega => true
  | .uomega, _ => false

/-- Sequential accumulation `+_U`: `ueps + ueps = ueps`, `ueps + u1 = uomega`. -/
def add : Upper → Upper → Upper
  | .u0, u => u
  | u, .u0 => u
  | .ueps, .ueps => .ueps
  | _, _ => .uomega

/-- Multiplicative scaling `·_U`: associative, distributive over `+_U`, id `u1`, annihilator `u0`. -/
def mul : Upper → Upper → Upper
  | .u0, _ => .u0
  | _, .u0 => .u0
  | .u1, u => u
  | .ueps, _ => .ueps
  | .uomega, .ueps => .ueps
  | .uomega, _ => .uomega

/-- Least upper bound in `u0 < ueps < u1 < uomega`. -/
def join : Upper → Upper → Upper
  | .u0, u => u
  | u, .u0 => u
  | .ueps, u => u
  | u, .ueps => u
  | .u1, .u1 => .u1
  | _, _ => .uomega

/-- Greatest lower bound in `u0 < ueps < u1 < uomega`. -/
def meet : Upper → Upper → Upper
  | .u0, _ => .u0
  | _, .u0 => .u0
  | .ueps, _ => .ueps
  | _, .ueps => .ueps
  | .u1, _ => .u1
  | _, .u1 => .u1
  | .uomega, .uomega => .uomega

end Upper

namespace Modality

def zero : Modality := ⟨.l0, .u0⟩
def bor  : Modality := ⟨.l0, .ueps⟩
def aff  : Modality := ⟨.l0, .u1⟩
def any  : Modality := ⟨.l0, .uomega⟩
def dep  : Modality := ⟨.l1, .u0⟩
def deg  : Modality := ⟨.l1, .ueps⟩
def lin  : Modality := ⟨.l1, .u1⟩
def rel  : Modality := ⟨.l1, .uomega⟩

def add (m1 m2 : Modality) : Modality :=
  ⟨Lower.add m1.lower m2.lower, Upper.add m1.upper m2.upper⟩

def mul (m1 m2 : Modality) : Modality :=
  ⟨Lower.mul m1.lower m2.lower, Upper.mul m1.upper m2.upper⟩

def join (m1 m2 : Modality) : Modality :=
  ⟨Lower.meet m1.lower m2.lower, Upper.join m1.upper m2.upper⟩

def meet (m1 m2 : Modality) : Modality :=
  ⟨Lower.add m1.lower m2.lower, Upper.meet m1.upper m2.upper⟩

/-- Satisfaction preorder `m1 ⊑ m2 ↔ (m2.lower ≤ m1.lower) ∧ (m1.upper ≤ m2.upper)`. -/
def sat (m1 m2 : Modality) : Bool :=
  Lower.le m2.lower m1.lower && Upper.le m1.upper m2.upper

/-- Vacuous divergence `vac(m) = (l1, m.upper)`. -/
def vac (m : Modality) : Modality :=
  ⟨.l1, m.upper⟩

end Modality

end Irinquia
