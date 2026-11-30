namespace Irinquia

/-- Lower consumption obligation: `l0` (droppable) < `l1` (must be consumed). -/
inductive Lower where
  | l0
  | l1
  deriving DecidableEq, Repr, BEq

/-- Upper permission bound: pure QTT `{0, 1, ω}` (`u0 < u1 < uomega`). -/
inductive Upper where
  | u0
  | u1
  | uomega
  deriving DecidableEq, Repr, BEq

/-- 2 × 3 = 6-element modality contract lattice `Lower × Upper`. -/
structure Modality where
  lower : Lower
  upper : Upper
  deriving DecidableEq, Repr, BEq

/-- Exact borrow provenance kind (`formal.typ` Section 6.1): shared (`Ref r any T`) or exclusive (`Ref r aff T`). -/
inductive BorrowKind where
  | shared
  | excl
  deriving DecidableEq, Repr, BEq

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

def join : Lower → Lower → Lower
  | .l0, .l0 => .l0
  | _, _ => .l1

end Lower

namespace Upper

def le : Upper → Upper → Bool
  | .u0, _ => true
  | .u1, .u1 => true
  | .u1, .uomega => true
  | .u1, .u0 => false
  | .uomega, .uomega => true
  | .uomega, _ => false

/-- Sequential accumulation `+_U`: `u0` is identity, anything non-`u0` + non-`u0` is `uomega`. -/
def add : Upper → Upper → Upper
  | .u0, u => u
  | u, .u0 => u
  | _, _ => .uomega

/-- Multiplicative scaling `·_U`: associative, distributive over `+_U`, id `u1`, annihilator `u0`. -/
def mul : Upper → Upper → Upper
  | .u0, _ => .u0
  | _, .u0 => .u0
  | .u1, u => u
  | u, .u1 => u
  | .uomega, .uomega => .uomega

/-- Least upper bound in `u0 < u1 < uomega`. -/
def join : Upper → Upper → Upper
  | .u0, u => u
  | u, .u0 => u
  | .u1, .u1 => .u1
  | _, _ => .uomega

/-- Greatest lower bound in `u0 < u1 < uomega`. -/
def meet : Upper → Upper → Upper
  | .u0, _ => .u0
  | _, .u0 => .u0
  | .u1, _ => .u1
  | _, .u1 => .u1
  | .uomega, .uomega => .uomega

end Upper

namespace Modality

def zero : Modality := ⟨.l0, .u0⟩
def aff  : Modality := ⟨.l0, .u1⟩
def any  : Modality := ⟨.l0, .uomega⟩
def dep  : Modality := ⟨.l1, .u0⟩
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

/-- Leftover-modality subsumption preorder `m1 ≤_ctx m2`:
    `m1` has at least the remaining permissions of `m2` (`m2.upper ≤ m1.upper`) and
    preserves `l1` obligations (`l0 ⇝ l1` only when `m1.upper = .uomega`, never dropping `l1`). -/
def le (m1 m2 : Modality) : Bool :=
  (m1.lower == m2.lower || (Lower.le m1.lower m2.lower && m1.upper == .uomega)) &&
  Upper.le m2.upper m1.upper

/-- Consume a variable once in leftover-context subtraction:
    `⟨l1, u1⟩ ↦ some ⟨l0, u0⟩`, `⟨l0, u1⟩ ↦ some ⟨l0, u0⟩`,
    `⟨l1, uomega⟩ ↦ some ⟨l0, uomega⟩`, `⟨l0, uomega⟩ ↦ some ⟨l0, uomega⟩`,
    `⟨_, u0⟩ ↦ none`. -/
def use : Modality → Option Modality
  | ⟨_, .u0⟩     => none
  | ⟨_, .u1⟩     => some ⟨.l0, .u0⟩
  | ⟨_, .uomega⟩ => some ⟨.l0, .uomega⟩

/-- Whether a variable's consumption obligation is satisfied (`lower = l0`). -/
def discharged (m : Modality) : Bool :=
  m.lower == .l0

/-- Whether a declared modality permits zero runtime uses (`upper = u0`). -/
def isErased (m : Modality) : Bool :=
  m.upper == .u0

/-- Vacuous divergence `vac(m) = (l1, m.upper)`. -/
def vac (m : Modality) : Modality :=
  ⟨.l1, m.upper⟩

end Modality

end Irinquia
