import Modality
import Region
import Types

namespace Irinquia

/-- Active borrow provenance `(reg, kind)` at region depth `d` (`shared` or `excl`). -/
structure Loan (d : Nat) where
  reg  : Reg d
  kind : BorrowKind
  deriving DecidableEq, Repr, BEq

namespace Loan

def shiftR {d : Nat} (l : Loan d) : Loan (d + 1) :=
  ⟨l.reg.shift, l.kind⟩

def renR {d d' : Nat} (ρ : Fin d → Fin d') (l : Loan d) : Loan d' :=
  ⟨l.reg.ren ρ, l.kind⟩

def strengthen {d : Nat} (l : Loan (d + 1)) : Option (Loan d) :=
  l.reg.strengthen.map (fun r' => ⟨r', l.kind⟩)

def survivesCut {d : Nat} (k : Fin d) (l : Loan d) : Bool :=
  l.reg.survivesCut k

end Loan

/-- Context entry `x : (ty, mod, loans)` at type-var depth `tv` and region depth `d`,
    holding the variable's type, remaining modality, and active borrow tags. -/
structure CtxEntry (tv d : Nat) where
  ty    : Ty tv d
  mod   : Modality
  loans : List (Loan d)
  deriving DecidableEq, Repr, BEq

/-- Alias kept for specification readability. -/
abbrev Binding := CtxEntry

/-- Intrinsically length-indexed value context `Γ` with `n` variables at `(tv, d)`.
    Inductive representation avoids `Classical.choice` during dependent elimination on `Typing`. -/
inductive Ctx : (tv d n : Nat) → Type where
  | empty  {tv d : Nat} : Ctx tv d 0
  | extend {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) : Ctx tv d (n + 1)

namespace Ctx

/-- Variable lookup `Γ(x)`. -/
def get {tv d n : Nat} : Ctx tv d n → Fin n → CtxEntry tv d
  | .extend b _, ⟨0, _⟩ => b
  | .extend _ Γ, ⟨k + 1, hk⟩ => get Γ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  | .empty, x => Fin.elim0 x

/-- Update the remaining modality of binding `x`, preserving type and active loans. -/
def setMod {tv d n : Nat} : Ctx tv d n → Fin n → Modality → Ctx tv d n
  | .empty, x, _ => Fin.elim0 x
  | .extend b Γ, x, m =>
      Fin.cases (.extend { b with mod := m } Γ)
        (fun k => .extend b (setMod Γ k m)) x

/-- Record a loan on the binding of `x`. -/
def addLoan {tv d n : Nat} : Ctx tv d n → (x : Fin n) → Loan d → Ctx tv d n
  | .empty, x, _ => Fin.elim0 x
  | .extend b Γ, x, l =>
      Fin.cases (.extend { b with loans := l :: b.loans } Γ)
        (fun k => .extend b (addLoan Γ k l)) x

/-- Lexical region lifting (`d ↦ d + 1`). -/
def shiftR {tv d n : Nat} : Ctx tv d n → Ctx tv (d + 1) n
  | .empty => .empty
  | .extend b Γ =>
      .extend ⟨b.ty.shiftR, b.mod, b.loans.map Loan.shiftR⟩ (shiftR Γ)

/-- Lexical region renaming along `ρ : Fin d → Fin d'`. -/
def renR {tv d d' n : Nat} (ρ : Fin d → Fin d') : Ctx tv d n → Ctx tv d' n
  | .empty => .empty
  | .extend b Γ =>
      .extend ⟨b.ty.renR ρ, b.mod, b.loans.map (Loan.renR ρ)⟩ (renR ρ Γ)

/-- Region-0 exit (`d + 1 ↦ d`): strengthens binding types and pops depth-0 loans
    while lowering outer loans `local (k + 1) ↦ local k`. -/
def popLocal {tv d n : Nat} : Ctx tv (d + 1) n → Ctx tv d n
  | .empty => .empty
  | .extend b Γ =>
      .extend
        { ty    := b.ty.strengthen.getD .unit
        , mod   := b.mod
        , loans := b.loans.filterMap Loan.strengthen }
        (popLocal Γ)

/-- Computable `CutEnv(k, Γ)` for `end-reg_k`: disables bindings mentioning `≤ k`,
    and strips released loans `≤ k` from surviving hosts. -/
def cut {tv d n : Nat} : (k : Fin d) → Ctx tv d n → Ctx tv d n
  | _, .empty => .empty
  | k, .extend b Γ =>
      .extend (if b.ty.survivesCut k then
                 { ty    := b.ty
                 , mod   := b.mod
                 , loans := b.loans.filter (Loan.survivesCut k) }
               else
                 { ty    := b.ty
                 , mod   := ⟨b.mod.lower, .u0⟩
                 , loans := [] })
        (cut k Γ)

end Ctx

/-- Borrow eligibility check on a binding's remaining modality and active loans:
    both `.excl` and `.shared` require `mod.upper ≠ .u0`;
    `.excl` requires no active loans at all; `.shared` requires no `.excl` loan. -/
def canBorrow {d : Nat} (bk : BorrowKind) (m : Modality) (ls : List (Loan d)) : Bool :=
  (m.upper != .u0) &&
  match bk with
  | .excl   => ls.isEmpty
  | .shared => ls.all (fun l => l.kind != .excl)

/-- Structural context agreement: identical types and active loans at every index. -/
def CtxSameShape {tv d n : Nat} (Γ1 Γ2 : Ctx tv d n) : Prop :=
  ∀ x : Fin n,
    (Γ2.get x).ty = (Γ1.get x).ty ∧
    (Γ2.get x).loans = (Γ1.get x).loans

/-- Leftover-context subsumption `Γ1 ≤_ctx Γ2`: same types and active loans, and each entry's
    remaining modality weakens via `Modality.le`. -/
def CtxLe {tv d n : Nat} (Γ1 Γ2 : Ctx tv d n) : Prop :=
  ∀ x : Fin n,
    (Γ2.get x).ty = (Γ1.get x).ty ∧
    (Γ2.get x).loans = (Γ1.get x).loans ∧
    Modality.le (Γ1.get x).mod (Γ2.get x).mod = true

/-- Per-variable closure capture and leftover accounting for a closure of region `r` and modality `m`. -/
def ClosureEntry {tv d : Nat} (r : Reg d) (m : Modality)
    (bIn bBodyIn bBodyOut bOut : CtxEntry tv d) : Prop :=
  bBodyIn.ty = bIn.ty ∧ bBodyOut.ty = bIn.ty ∧ bOut.ty = bIn.ty ∧
  bBodyIn.loans = bIn.loans ∧ bBodyOut.loans = bIn.loans ∧ bOut.loans = bIn.loans ∧
  bBodyOut.mod.discharged = true ∧
  ( -- Case 1: uncaptured variable (unavailable inside closure, preserved in `Γ_out`)
    (bBodyIn.mod = Modality.zero ∧ bOut.mod = bIn.mod) ∨
    -- Case 2: captured variable (requires `wfAt r`, non-erased closure, and modality-compatible split)
    (bIn.ty.wfAt r = true ∧ m.upper ≠ .u0 ∧
     match m.upper, m.lower, bIn.mod with
     | .uomega, .l0, ⟨l, .uomega⟩ =>
         bBodyIn.mod = ⟨.l0, .uomega⟩ ∧ bOut.mod = ⟨l, .uomega⟩
     | .uomega, .l1, ⟨l, .uomega⟩ =>
         bBodyIn.mod = ⟨l, .uomega⟩ ∧ bOut.mod = ⟨.l0, .uomega⟩
     | .u1, .l0, ⟨.l0, .u1⟩ =>
         bBodyIn.mod = ⟨.l0, .u1⟩ ∧ bOut.mod = ⟨.l0, .u0⟩
     | .u1, .l0, ⟨l, .uomega⟩ =>
         bBodyIn.mod = ⟨.l0, .uomega⟩ ∧ bOut.mod = ⟨l, .uomega⟩
     | .u1, .l1, ⟨_, .u1⟩ =>
         bBodyIn.mod = bIn.mod ∧ bOut.mod = ⟨.l0, .u0⟩
     | .u1, .l1, ⟨_, .uomega⟩ =>
         bBodyIn.mod = bIn.mod ∧ bOut.mod = ⟨.l0, .uomega⟩
     | _, _, _ => False) )

/-- Pointwise closure capture and leftover accounting across a context `Γ_in`. -/
def ClosureCtx {tv d n : Nat} (r : Reg d) (m : Modality)
    (Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n) : Prop :=
  ∀ x : Fin n, ClosureEntry r m (Γ_in.get x) (Γ_bodyIn.get x) (Γ_bodyOut.get x) (Γ_out.get x)

end Irinquia
