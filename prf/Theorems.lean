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
import Proofs.ModalityWitness
import Proofs.LinAccounting
import Proofs.RValOblig
import Proofs.CellsMono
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

-- 8. Layer 1.5 Non-Vacuity Witnesses (the no-trap layer is inhabited)

/-- A concrete well-typed Layer 1.5 configuration (the sequential unit program). -/
theorem modality_witness_typed :
    LConfigTyping (.running (.seq (.val .unit) (.val .unit)) [] [] []) .unit :=
  Proofs.lconfig_seq_unit

/-- That program runs to a final state in two steps. -/
theorem modality_witness_runs :
    LStepStar (.running (.seq (.val .unit) (.val .unit)) [] [] [])
      (.running (.val .unit) [] [] []) :=
  Proofs.lseq_star

/-- And it never reaches a trapped state (`.dangled` / `.leaked` / `.reentered`). -/
theorem modality_witness_no_trap :
    ¬ ∃ st', LStepStar (.running (.seq (.val .unit) (.val .unit)) [] [] []) st' ∧
      st'.isTrapped :=
  Proofs.lseq_no_trap

-- 9. Single-shot continuation trap (`.reentered`) is covered by the no-trap theorem

/-- Re-entry into an already-used continuation handle is a real Layer 1 transition. -/
theorem reentered_step_witness :
    Step (.running (.resume (.contD 0) 0 (.unit : EVal 0)) [] [] [⟨true, []⟩])
      (.trapped .reentered) :=
  Proofs.reentered_step_witness

/-- The `ConfigTyping` fresh-cell invariant rules the re-entry trap out. -/
theorem reentered_untypable (k : ContId) {cell : ContCell} {K : List ContCell}
    (hk : K[k]? = some cell) (hused : cell.used = true) : ¬ FreshK K :=
  Proofs.reentered_untypable_aux k hk hused

-- 10. Linear-resource trap (`.leaked`) is covered by the no-trap theorem

/-- Exiting a region that still holds an undischarged linear cell traps with `.leaked`. -/
theorem leaked_step_witness :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [Proofs.linCellWitness]] [])
      (.trapped .leaked) :=
  Proofs.leaked_step_witness

/-- A well-typed configuration holds no unconsumed linear cell. -/
theorem leaked_untypable {S : Store} [LinFresh S] {j : Nat} {cells : List RCell}
    (hj : S[j]? = some (.active cells)) : hasUnconsumedLinR cells = false :=
  Proofs.leaked_untypable hj

-- 11. Linear resource lifecycle: allocation / consumption / ownership accounting

/-- Allocate a linear cell in region `r` (adds one unconsumed `l1` obligation). -/
theorem lin_alloc_creates_obligation {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) :
    Proofs.IsUnconsumedLinR (Proofs.storeAllocLinear S r) ⟨r, cells.length⟩ :=
  Proofs.allocLinear_unconsumed hs

/-- Consuming a linear cell discharges exactly that obligation. -/
theorem lin_consume_discharges {S : Store} {l : Loc} {cells : List RCell} {cell : RCell}
    (hs : S[l.regId]? = some (.active cells)) (hc : cells[l.cellId]? = some cell) :
    ¬ Proofs.IsUnconsumedLinR (Proofs.storeConsumeLinear S l) l :=
  Proofs.consumeLinear_not_unconsumed hs hc

/-- Leaving the region right after allocating a linear cell leaks it (program-driven
    `.leaked`, not just an empty-store degeneration). -/
theorem lin_alloc_then_exit_leaks :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [Proofs.linCell]] [])
      (.trapped .leaked) :=
  Proofs.alloc_then_exit_leaks

/-- Allocating and then consuming the linear cell makes the region leak-free. -/
theorem lin_consume_region_leak_free :
    hasUnconsumedLinR [{ Proofs.linCell with consumed := true }] = false :=
  Proofs.consume_then_exit_leak_free

/-- ... and the region-exit step then proceeds (no trap). -/
theorem lin_consume_then_exit_ok :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [{ Proofs.linCell with consumed := true }]] [])
      (.running (.val (.unit : EVal 0)) []
        (storeFree [RegionState.active [{ Proofs.linCell with consumed := true }]] 0) []) :=
  Proofs.consume_then_exit_ok

-- 12. Ownership exclusion: the route-B crux lemma for the linear-leak guarantee

/-- If the ownership list `O` holds no location of region `i`, region `i` is leak-free. -/
theorem lin_ownership_region_clean {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O)
    {i : Nat} (hno : ∀ l ∈ O, l.regId ≠ i) {cells : List RCell}
    (hs : S[i]? = some (.active cells)) : hasUnconsumedLinR cells = false :=
  Proofs.linAccounting_region_clean h hno hs

/-- A consumed linear cell is no longer owned. -/
theorem lin_consumed_not_owned {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O)
    {l : Loc} {cells : List RCell} {cell : RCell} (hs : S[l.regId]? = some (.active cells))
    (hc : cells[l.cellId]? = some cell) (hcons : cell.consumed = true) : l ∉ O :=
  Proofs.linAccounting_not_mem_of_consumed h hs hc hcons

-- 13. Discharge ⇒ leak-free (the progress-side of the ownership discipline)

/-- If every linear cell of a region is already consumed, the region is leak-free. -/
theorem lin_region_clean_of_discharged {cells : List RCell}
    (h : ∀ (c : Nat) (cell : RCell), cells[c]? = some cell → cell.mod.lower = .l1 →
      cell.consumed = true) : hasUnconsumedLinR cells = false :=
  Proofs.hasUnconsumedLinR_false_of_discharged h

-- 14. Ownership accounting is stable under the store-changing steps

/-- Pushing a fresh region keeps the ownership accounting. -/
theorem lin_ownership_append_region {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O) :
    Proofs.LinAccounting (S ++ [RegionState.active []]) O :=
  Proofs.linAccounting_append_region h

/-- Freeing a region that owns no obligation keeps the ownership accounting. -/
theorem lin_ownership_free {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O) {i : Nat}
    (hno : ∀ l ∈ O, l.regId ≠ i) : Proofs.LinAccounting (storeFree S i) O :=
  Proofs.linAccounting_free h hno

-- 15. Value-level linear obligations (route B: orthogonal to `RTyping`)

/-- The value-level obligation judgment is conservative: it refines `RTyping`. -/
theorem rvalO_rtyping {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy}
    {O : List Loc} (h : Proofs.RValO ST bound Γ v a O) : RTyping ST bound Γ v a :=
  Proofs.rvalO_rtyping h

/-- Every typeable value admits an obligation list (`progress` picks the control
    term's obligations with it). -/
theorem rtyping_val_rvalO {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy}
    (h : RTyping ST bound Γ v a) : ∃ O, Proofs.RValO ST bound Γ v a O :=
  Proofs.rtyping_val_rvalO h

/-- Every linear obligation owned by a value lies in a region below the current bound. -/
theorem rvalO_oblig_lt {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy}
    {O : List Loc} (h : Proofs.RValO ST bound Γ v a O) : ∀ l ∈ O, l.regId < bound :=
  Proofs.rvalO_oblig_lt h

-- 16. Linear-resource lifecycle chain on the machine (allocate / consume / exit)

/-- The allocation of one linear cell into region `0`. -/
theorem lin_chain_store : hasUnconsumedLinR [Proofs.linCell] = true :=
  Proofs.linStoreAlloc_dirty

/-- Path 1: allocate then leave the region without consuming -> `.leaked`. -/
theorem lin_chain_leak :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0] Proofs.linStoreAlloc [])
      (.trapped .leaked) :=
  Proofs.lin_chain_leak

/-- Path 2: allocate, consume, then leave the region -> the exit step is taken. -/
theorem lin_chain_ok :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        (Proofs.storeConsumeLinear Proofs.linStoreAlloc ⟨0, 0⟩) [])
      (.running (.val (.unit : EVal 0)) []
        (storeFree (Proofs.storeConsumeLinear Proofs.linStoreAlloc ⟨0, 0⟩) 0) []) :=
  Proofs.lin_chain_ok

/-- Consuming removes the leak: the exit-only leak premise is no longer satisfiable. -/
theorem lin_chain_consumed_clean :
    ¬ ∃ cells, (Proofs.storeConsumeLinear Proofs.linStoreAlloc ⟨0, 0⟩)[0]? = some (.active cells) ∧
      hasUnconsumedLinR cells = true :=
  Proofs.lin_chain_consumed_clean

/-- The two runs differ exactly on the consumption step. -/
theorem lin_chain_dichotomy :
    (∃ st', Step (.running (.val (.unit : EVal 0)) [.letMark 0] Proofs.linStoreAlloc []) st' ∧
        st'.isTrapped) ∧
      ¬ ∃ cells, (Proofs.storeConsumeLinear Proofs.linStoreAlloc ⟨0, 0⟩)[0]? =
          some (.active cells) ∧ hasUnconsumedLinR cells = true :=
  Proofs.lin_chain_dichotomy

-- 17. Cell-level store-typing variance (transport for the linear-allocation step)

/-- Cell-level extension is reflexive. -/
theorem stCellsLe_refl (ST : StoreTy) : STCellsLe ST ST := Proofs.stCellsLe_refl ST

/-- Cell-level extension is transitive. -/
theorem stCellsLe_trans {ST1 ST2 ST3 : StoreTy} (h12 : STCellsLe ST1 ST2)
    (h23 : STCellsLe ST2 ST3) : STCellsLe ST1 ST3 :=
  Proofs.stCellsLe_trans h12 h23

/-- A freed region stays freed under cell-level extension. -/
theorem stCellsLe_freed {ST ST' : StoreTy} (h : STCellsLe ST ST') {j : Nat}
    (hj : j < ST.length) : ST[j]? = some RegTy.freed → ST'[j]? = some RegTy.freed :=
  Proofs.stCellsLe_freed h hj

/-- Old cell types are a prefix of the new ones. -/
theorem stCellsLe_active {ST ST' : StoreTy} (h : STCellsLe ST ST') {j : Nat}
    (hj : j < ST.length) {tys tys' : List RTy}
    (h1 : ST[j]? = some (RegTy.active tys)) (h2 : ST'[j]? = some (RegTy.active tys')) :
    tys.length ≤ tys'.length ∧ ∀ i, i < tys.length → tys'[i]? = tys[i]? :=
  Proofs.stCellsLe_active h hj h1 h2

/-- `FreedRange` is preserved by cell-level extension. -/
theorem freedRange_cells_mono {lo hi : Nat} {ST ST' : StoreTy} (h : STCellsLe ST ST')
    (hlohi : hi ≤ ST.length) (hfr : FreedRange lo hi ST) : FreedRange lo hi ST' :=
  Proofs.freedRange_cells_mono h hlohi hfr

-- 18. Cell-level monotonicity of the runtime typing judgments

/-- A value/expression typing is invariant under cell-level extension of the store typing. -/
theorem rtyping_cells_mono {ST ST' : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy} (hmono : STCellsLeBelow bound ST ST')
    (h : RTyping ST bound Γ t a) : RTyping ST' bound Γ t a :=
  Proofs.rtyping_cells_mono hmono h

/-- The same for the evaluation stack. -/
theorem stackTyping_cells_mono {ST ST' : StoreTy} {bound : Nat} {F : List Frame}
    {a b : RTy} (hmono : STCellsLeBelow bound ST ST') (hlen : ST.length = ST'.length)
    (h : StackTyping ST bound F a b) : StackTyping ST' bound F a b :=
  Proofs.stackTyping_cells_mono hmono hlen h

/-- Appending one cell type to a region yields a cell-level extension. -/
theorem stCellsLe_appendCell (ST : StoreTy) (r : Nat) (ty : RTy) :
    STCellsLe ST (storeTyAppendCell ST r ty) :=
  Proofs.stCellsLe_appendCell ST r ty

/-- The truncated relation is transitive. -/
theorem stCellsLeBelow_trans {bound : Nat} {ST1 ST2 ST3 : StoreTy}
    (h12 : STCellsLeBelow bound ST1 ST2) (h23 : STCellsLeBelow bound ST2 ST3) :
    STCellsLeBelow bound ST1 ST3 :=
  Proofs.stCellsLeBelow_trans h12 h23

/-- Pointwise agreement below the bound gives the truncated cell-level relation. -/
theorem stCellsLeBelow_of_agreeBelow {bound : Nat} {ST ST' : StoreTy}
    (h : ∀ j, j < bound → ST[j]? = ST'[j]?) : STCellsLeBelow bound ST ST' :=
  Proofs.stCellsLeBelow_of_agreeBelow h

-- 19. The linear-capability type and its well-formedness

/-- A capability type only mentions regions below the bound. -/
theorem linRes_wfB {bound r : Nat} : (RTy.linRes r).wfB bound = decide (r < bound) := rfl

/-- Capability types are monotone in the bound. -/
theorem linRes_wf_mono {b1 b2 r : Nat} (hle : b1 ≤ b2) (h : (RTy.linRes r).wf b1) :
    (RTy.linRes r).wf b2 :=
  Proofs.rty_wf_mono hle h

/-- Appending a cell type keeps the store-typing length. -/
theorem storeTyAppendCell_length (ST : StoreTy) (r : Nat) (ty : RTy) :
    (storeTyAppendCell ST r ty).length = ST.length :=
  Proofs.storeTyAppendCell_length ST r ty

/-- Appending a cell type to an active region lands in that region. -/
theorem storeTyAppendCell_getElem?_self {ST : StoreTy} {r : Nat} {tys : List RTy} {ty : RTy}
    (hst : ST[r]? = some (RegTy.active tys)) :
    (storeTyAppendCell ST r ty)[r]? = some (RegTy.active (tys ++ [ty])) :=
  Proofs.storeTyAppendCell_getElem?_self hst

-- 20. Linear allocation/consumption keep the store and its accounting well-typed

/-- Allocating one linear cell keeps `StoreOk` (store and store typing grow together). -/
theorem storeOk_allocLinear {ST : StoreTy} {S : Store} (h : StoreOk ST S)
    {r : Nat} {tys : List RTy} {cells : List RCell}
    (hst : ST[r]? = some (RegTy.active tys))
    (hs : S[r]? = some (RegionState.active cells))
    (hlen : cells.length = tys.length) :
    StoreOk (storeTyAppendCell ST r .unit) (storeAllocLinear S r) :=
  Proofs.storeOk_allocLinear h hst hs hlen

/-- Allocation extends the ownership list by the fresh location. -/
theorem linAccounting_alloc {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O)
    {r : Nat} {cells : List RCell} (hs : S[r]? = some (RegionState.active cells)) :
    Proofs.LinAccounting (storeAllocLinear S r) (O ++ [⟨r, cells.length⟩]) :=
  Proofs.linAccounting_alloc h hs

/-- Consumption drops exactly the consumed location from the ownership list. -/
theorem linAccounting_consume {S : Store} {O : List Loc} (h : Proofs.LinAccounting S O)
    {l : Loc} {cells : List RCell} {cell : RCell}
    (hs : S[l.regId]? = some (RegionState.active cells)) (hc : cells[l.cellId]? = some cell) :
    Proofs.LinAccounting (storeConsumeLinear S l)
      (O.filter (fun x => decide (x ≠ l))) :=
  Proofs.linAccounting_consume h hs hc

end Irinquia
