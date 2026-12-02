namespace Irinquia

/-- Intrinsically bounded de Bruijn lexical region at nesting depth `d`:
    `local 0` is the innermost `let`/`borrow_0` frame; `topReg` is the static lifetime `∞`. -/
inductive Reg (d : Nat) where
  | local (idx : Fin d)
  | topReg
  deriving DecidableEq, Repr, BEq

namespace Reg

/-- Region inclusion `r_in ≤_F r_out` (`local i ≤ local j ↔ i ≤ j`, everything `≤ topReg`). -/
def le {d : Nat} : Reg d → Reg d → Bool
  | _, .topReg => true
  | .topReg, .local _ => false
  | .local i, .local j => decide (i.val ≤ j.val)

/-- Region lattice meet `min(r1, r2)`. -/
def min {d : Nat} : Reg d → Reg d → Reg d
  | .topReg, r => r
  | r, .topReg => r
  | .local i, .local j => if i.val ≤ j.val then .local i else .local j

/-- `+1` region-index lifting `shift_R : Reg d → Reg (d + 1)`. -/
def shift {d : Nat} : Reg d → Reg (d + 1)
  | .local i => .local i.succ
  | .topReg => .topReg

/-- Region-index renaming along `ρ : Fin d → Fin d'`. -/
def ren {d d' : Nat} (ρ : Fin d → Fin d') : Reg d → Reg d'
  | .local i => .local (ρ i)
  | .topReg => .topReg

/-- Lift a region renaming under one lexical region binder (`local 0` stays `local 0`). -/
def liftRen {d d' : Nat} (ρ : Fin d → Fin d') : Fin (d + 1) → Fin (d' + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Strengthening on region-0 exit: rejects `local 0` and lowers `local (i + 1) ↦ local i`. -/
def strengthen {d : Nat} : Reg (d + 1) → Option (Reg d)
  | .local i => Fin.cases none (fun j => some (.local j)) i
  | .topReg => some .topReg

/-- Whether `r` survives an `end-reg_k` cut (`i > k` or `topReg`). -/
def survivesCut {d : Nat} (k : Fin d) : Reg d → Bool
  | .topReg => true
  | .local i => decide (k.val < i.val)

/-- Whether `r` is well-formed inside a closure captured at region `bound` (`r ≥ bound`).
    The receiver of dot notation is `r` (the region being checked), so that `r.wfAt bound`
    elaborates to `le bound r`; with the parameters in the other order Lean bound the
    receiver to `bound` and silently computed the inverted `le r bound`. -/
def wfAt {d : Nat} (r : Reg d) (bound : Reg d) : Bool :=
  le bound r

end Reg

/-- Finite cut-region sets `C = (C_may, C_must)` over `Fin d` for `end-reg_k`. -/
structure Cut (d : Nat) where
  may  : Fin d → Bool
  must : Fin d → Bool

namespace Cut

def empty {d : Nat} : Cut d :=
  ⟨fun _ => false, fun _ => false⟩

/-- Divergent `bot` cut `(∅, Fin d)`. -/
def bot {d : Nat} : Cut d :=
  ⟨fun _ => false, fun _ => true⟩

def seq {d : Nat} (c1 c2 : Cut d) : Cut d :=
  ⟨fun i => c1.may i || c2.may i, fun i => c1.must i || c2.must i⟩

def join {d : Nat} (c1 c2 : Cut d) : Cut d :=
  ⟨fun i => c1.may i || c2.may i, fun i => c1.must i && c2.must i⟩

/-- Region exit shift `shiftCut : Cut (d + 1) → Cut d`. -/
def shift {d : Nat} (c : Cut (d + 1)) : Cut d :=
  ⟨fun i => c.may i.succ, fun i => c.must i.succ⟩

/-- Mark all regions `≤ k` as cut on normal fall-through of `end-reg_k`. -/
def cutUpTo {d : Nat} (k : Fin d) (c : Cut d) : Cut d :=
  ⟨fun i => c.may i || decide (i.val ≤ k.val),
   fun i => c.must i || decide (i.val ≤ k.val)⟩

/-- `C_may = ∅` as a clean `Prop` universal quantifier (no `finRange.all = true`). -/
def NoMayCut {d : Nat} (c : Cut d) : Prop :=
  ∀ i : Fin d, c.may i = false

/-- Subsumption order on cuts: `c1 ≤ c2` (fewer may-cuts, at least as many must-cuts). -/
def Le {d : Nat} (c1 c2 : Cut d) : Prop :=
  (∀ i : Fin d, c1.may i = true → c2.may i = true) ∧
  (∀ i : Fin d, c2.must i = true → c1.must i = true)

end Cut

end Irinquia
