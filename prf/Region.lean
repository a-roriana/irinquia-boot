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

/-- Whether `r` is well-formed inside a closure captured at region `bound` (`r ≥ bound`).
    The receiver of dot notation is `r` (the region being checked), so that `r.wfAt bound`
    elaborates to `le bound r`; with the parameters in the other order Lean bound the
    receiver to `bound` and silently computed the inverted `le r bound`. -/
def wfAt {d : Nat} (r : Reg d) (bound : Reg d) : Bool :=
  le bound r

end Reg

end Irinquia
