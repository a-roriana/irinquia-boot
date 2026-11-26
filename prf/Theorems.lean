import Modality
import Region
import Protocol
import Types
import Usage
import Syntax
import Typing
import Semantics
import Runtime
import ModalityRuntime
import Proofs.Modality
import Proofs.Region
import Proofs.Types
import Proofs.Usage
import Proofs.Metatheory
import Proofs.Soundness
import Proofs.Bridge
import Proofs.ModalitySoundness

/-!
# Top-Level Human-Readable Theorem Catalog

All definitions live cleanly in `prf/*.lean` (zero proof clutter).
All proof implementations and helper lemmas live in `prf/Proofs/*.lean`.
This file exposes every audited theorem statement in one readable place.
-/

namespace Irinquia

-- 1. Modality Contract Semiring & Lattice Laws
theorem upper_add_comm (a b : Upper) :
    Upper.add a b = Upper.add b a :=
  Proofs.upper_add_comm a b

theorem upper_add_assoc (a b c : Upper) :
    Upper.add (Upper.add a b) c = Upper.add a (Upper.add b c) :=
  Proofs.upper_add_assoc a b c

theorem upper_mul_assoc (a b c : Upper) :
    Upper.mul (Upper.mul a b) c = Upper.mul a (Upper.mul b c) :=
  Proofs.upper_mul_assoc a b c

theorem upper_mul_distrib_left (a b c : Upper) :
    Upper.mul a (Upper.add b c) = Upper.add (Upper.mul a b) (Upper.mul a c) :=
  Proofs.upper_mul_distrib_left a b c

theorem upper_mul_distrib_right (a b c : Upper) :
    Upper.mul (Upper.add a b) c = Upper.add (Upper.mul a c) (Upper.mul b c) :=
  Proofs.upper_mul_distrib_right a b c

theorem modality_sat_refl (m : Modality) :
    Modality.sat m m = true :=
  Proofs.modality_sat_refl m

theorem modality_sat_trans (a b c : Modality) :
    Modality.sat a b = true → Modality.sat b c = true → Modality.sat a c = true :=
  Proofs.modality_sat_trans a b c

theorem modality_sat_antisymm (a b : Modality) :
    Modality.sat a b = true → Modality.sat b a = true → a = b :=
  Proofs.modality_sat_antisymm a b

-- 2. Region & Type Strengthening Soundness
theorem reg_le_refl {d : Nat} (r : Reg d) :
    Reg.le r r = true :=
  Proofs.reg_le_refl r

theorem reg_le_trans {d : Nat} (a b c : Reg d) :
    Reg.le a b = true → Reg.le b c = true → Reg.le a c = true :=
  Proofs.reg_le_trans a b c

theorem reg_strengthen_shift {d : Nat} (r : Reg d) :
    r.shift.strengthen = some r :=
  Proofs.reg_strengthen_shift r

theorem ty_strengthen_shiftR {tv d : Nat} (a : Ty tv d) :
    a.shiftR.strengthen = some a :=
  Proofs.ty_strengthen_shiftR a

-- 3. Usage & Cut-Region Invariants
theorem checkBinder_zero {d n : Nat} (x : Fin n) (m : Modality) :
    m.lower = .l0 → Usage.checkBinder x m (Usage.zero (d := d)) = true :=
  Proofs.checkBinder_zero x m

theorem usage_le_refl {d n : Nat} (Ω : Usage d n) :
    Usage.Le Ω Ω :=
  Proofs.usage_le_refl Ω

-- 4. Erasure & CEK Safety Guarantees
theorem erasure_endReg {tv d n : Nat} (k : Fin d) (e : Expr tv d n) :
    erase (.endReg k e) = erase e :=
  Proofs.erasure_endReg k e

theorem erasure_reborrow {tv d n : Nat} (r : Reg d) (m : Modality) (v : Val tv d n) :
    erase (.reborrow r m v) = .val (erase v) :=
  Proofs.erasure_reborrow r m v

theorem erasure_reborrowNested {tv d n : Nat} (r : Reg d) (m : Modality) (v : Val tv d n) :
    erase (.reborrowNested r m v) = .val (erase v) :=
  Proofs.erasure_reborrowNested r m v

theorem no_dangled_on_well_typed {e : Expr 0 0 0} {a : Ty 0 0} {Ω : Usage 0 0} :
    Typing TyEnv.empty Ctx.empty e a Ω →
    ¬ Step (.running (erase e) [] [] []) (.trapped .dangled) :=
  Proofs.no_dangled_on_well_typed

-- 5. CEK Runtime Preservation, Progress & Multi-Step Type Safety
theorem step_preservation {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → Step st st' → ConfigTyping st' b :=
  Proofs.step_preservation

theorem stepStar_preservation {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → StepStar st st' → ConfigTyping st' b :=
  Proofs.stepStar_preservation

theorem progress {st : MachineState} {b : RTy} :
    ConfigTyping st b → st.isFinal ∨ ∃ st', Step st st' :=
  Proofs.progress

theorem type_safety_no_trap {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → StepStar st st' → ¬ st'.isTrapped :=
  Proofs.type_safety_no_trap

-- 6. Layer 2 → Layer 1 Erasure Bridge (reference-free fragment)

/-- The erased source type is well-formed at runtime bound `0`. -/
theorem rtOf_wf_zero {tv d : Nat} (a : Ty tv d) : (rtOf a).wf 0 :=
  Proofs.rtOf_wf_zero a

/-- Region lifting is invisible to the runtime translation. -/
theorem rtOf_shiftR {tv d : Nat} (a : Ty tv d) : rtOf a.shiftR = rtOf a :=
  Proofs.rtOf_shiftR a

/-- Type strengthening is invisible to the runtime translation. -/
theorem rtOf_strengthen {tv d : Nat} {a : Ty tv (d + 1)} {b : Ty tv d} :
    a.strengthen = some b → rtOf b = rtOf a :=
  Proofs.rtOf_strengthen

/-- **Bridge**: a source typing of a fragment term erases to a runtime typing of the
    erased term (at runtime store `[]`, bound `0`). -/
theorem typing_erase_rtping {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Ω : Usage d n}
    (h : Typing Δ Γ t a Ω) (hno : noRef t = true) :
    RTyping [] 0 (rtCtx Γ) (erase t) (rtOf a) :=
  Proofs.typing_erase_rtping h hno

/-- **End-to-end type safety**: a well-typed closed program (in the bridged fragment)
    never reaches a trapped machine state. -/
theorem erase_no_trap {e : Expr 0 0 0} {a : Ty 0 0} {Ω : Usage 0 0}
    (h : Typing TyEnv.empty Ctx.empty e a Ω) (hno : noRef e = true) :
    ¬ ∃ st', StepStar (.running (erase e) [] [] []) st' ∧ st'.isTrapped :=
  Proofs.erase_no_trap h hno

-- 7. Layer 1.5 Modality, Linearity & Single-Shot Protocol Soundness

theorem modality_step_preservation {st st' : LState} {b : LTy} :
    LConfigTyping st b → LStep st st' → LConfigTyping st' b :=
  Proofs.modality_step_preservation

theorem modality_stepStar_preservation {st st' : LState} {b : LTy} :
    LConfigTyping st b → LStepStar st st' → LConfigTyping st' b :=
  Proofs.modality_stepStar_preservation

theorem modality_progress {st : LState} {b : LTy} :
    LConfigTyping st b → st.isFinal ∨ ∃ st', LStep st st' :=
  Proofs.modality_progress

/-- Rules out all three runtime trap kinds (`.dangled`, `.leaked`, `.reentered`). -/
theorem modality_safety_no_trap {st st' : LState} {b : LTy} :
    LConfigTyping st b → LStepStar st st' → ¬ st'.isTrapped :=
  Proofs.modality_safety_no_trap

end Irinquia
