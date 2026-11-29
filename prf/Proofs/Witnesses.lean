import Typing
import Semantics
import Runtime
import Proofs.MainSoundness
import Proofs.Bridge

/-!
# Four representative end-to-end witnesses

Every witness is a *closed* source program, typed in Layer 2 (`Typing`), erased to Layer 1 and
run to its final state, so that the Layer-1 no-trap theorem of `Proofs.MainSoundness` (and, for
the Layer 2 fragment, the bridge of `Proofs.Bridge`) is seen to be non-vacuous.

1. **Linear capability lifecycle** — `let x = allocLin 0 in consumeLin x`: the capability is
   allocated, bound, consumed and its region left again, with an exact obligation count at every
   step (`lc_*`).
2. **Mutable reference and fixed point** — `let x = refNew #() in get x` runs the reference
   lifecycle (`rf_*`), and `fix (λx. #())` unfolds through `Step.fixBeta` (`fix_*`).
3. **Single-shot delimited continuation** — `capture → promptReturn → letBind → resumeContD →
   letExit → letExit`: the captured slice `let x = #() in x` is spliced back exactly once and
   the cell is marked used, so no `.reentered` trap is reachable (`cap_*`).
4. **Unified Layer 2 fragment** — one closed program using a closure, an application, an active
   algebra scope, a mutable reference, the `roll`/`unroll` round trip and `replace`
   (`xProg`).  It is typed in Layer 2 (`xProgDeriv`), lies in `BridgeFrag` (`xProg_frag`), is
   covered-typable through the unified bridge (`xProg_init_typed`), runs its eighteen-step
   chain (`xProg_star`) and never traps (`xProg_no_trap`).
-/

namespace Irinquia.Proofs

/-! ## 1. Linear capability lifecycle: `let x = allocLin 0 in consumeLin x` -/

/-! ### 11.17 A positive lifecycle witness: `let x = allocLin 0 in consumeLin x`

The linear-resource lifecycle is now fully typeable on the dynamic-accounting layer:
`Step.allocLinOk` gives the capability, `Step.letBind` binds it, `Step.consumeLinOk`
discharges it, and `Step.letExit` leaves the now-empty region.  This section records that
the resulting chain of `ConfigTypingLinCov` states is inhabited and that no reachable state
is trapped, so the no-trap theorem is non-vacuous about the linear lifecycle.
-/

/-- Store typing of the lifecycle witness: one empty active region. -/
def lcST : StoreTy := [RegTy.active []]

/-- Store of the lifecycle witness: one empty active region. -/
def lcS : Store := [RegionState.active []]

/-- The lifecycle program `let x = allocLin 0 in consumeLin x`. -/
def lcProg : EExpr 0 := .letReg (.allocLin 0) (.consumeLin (.var 0))

/-- The initial machine state of the lifecycle witness. -/
def lcInit : MachineState := .running lcProg [] lcS []

/-- The store after allocating the capability. -/
def lcS1 : Store := storeAllocLinear lcS 0

/-- The store after entering the `let` region (the capability is bound). -/
def lcS2 : Store := lcS1 ++ [RegionState.active []]

/-- The store after consuming the capability. -/
def lcS3 : Store := storeConsumeLinear lcS2 ⟨0, 0⟩

/-- The final state: the capability is discharged and the region has been left. -/
def lcFinal : MachineState := .running (.val (.unit : EVal 0)) [] (storeFree lcS3 lcS1.length) []

theorem lc_storeOk : StoreOk lcST lcS :=
  storeOk_append_active (ST := []) (S := []) linStoreOk_nil

theorem lc_storeLin : StoreLin lcST lcS :=
  storeLin_append_region (ST := []) (S := []) linStoreLin_nil

theorem lc_storeUnlocked : StoreUnlocked lcS :=
  storeUnlocked_append_region linStoreUnlocked_nil

theorem lc_activeBelow : ActiveBelow 1 lcST :=
  activeBelow_append_active (b := 0) (ST := []) linActiveBelow_nil (by omega)

theorem lc_accounting : LinAccounting lcS ([] : List Loc) := by
  refine ⟨List.nodup_nil, fun l => ⟨fun h => ?_, fun h => by simp at h⟩⟩
  obtain ⟨cells, cell, hs, hc, -, -⟩ := h
  cases hr : l.regId with
  | zero =>
      simp only [lcS, hr, List.getElem?_cons_zero, Option.some.injEq,
        RegionState.active.injEq] at hs
      subst hs
      simp only [List.getElem?_nil] at hc
      cases hc
  | succ j =>
      simp only [lcS, hr, List.getElem?_cons_succ, List.getElem?_nil] at hs
      cases hs

theorem lc_typing : RTyping lcST 1 RCtx.empty lcProg .unit := by
  refine RTyping.rLetReg (a := .linRes 0) (b := .unit)
    (.rAllocLin (by decide) (ST := lcST) rfl)
    (by simp [RTy.wf, RTy.wfB]) (by simp [RTy.wf, RTy.wfB]) ?_ ?_
  · exact .rConsumeLin (.rVar (by rfl) (by simp [RTy.wf, RTy.wfB]))
  · exact Or.inr (by decide)

theorem lc_init_typed : ConfigTypingLinCov lcInit .unit := by
  haveI : FreshK ([] : List ContCell) := ⟨fun k cell hk => by simp at hk⟩
  refine ConfigTypingLinCov.mk (ST := lcST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [lcST]) lc_activeBelow lc_storeOk lc_storeLin
    lc_storeUnlocked ?_ .sNil ?_ ⟨trivial, trivial⟩ trivial ?_
    (by
      refine ContAccounting.mk (fun k => ?_)
      have h0 : contOcc k lcProg = 0 := rfl
      simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0])
  · exact lc_typing
  · exact lc_accounting
  · intro j c cells cell hj hc
    cases j with
    | zero => simp only [lcS, List.getElem?_cons_zero, Option.some.injEq,
        RegionState.active.injEq] at hj; subst hj; simp at hc
    | succ j => simp only [lcS, List.getElem?_cons_succ, List.getElem?_nil] at hj; cases hj

/-- The five-step lifecycle chain: push the `let`, allocate, bind, consume, exit. -/
theorem lc_star : StepStar lcInit lcFinal := by
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail (Step.allocLinOk (r := 0) (cells := ([] : List RCell)) (S := lcS)
    (by rfl)) ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail (Step.consumeLinOk (l := ⟨0, 0⟩)) ?_
  exact StepStar.tail Step.letExit (StepStar.refl _)

theorem lc_final_typed : ConfigTypingLinCov lcFinal .unit :=
  stepStar_preservation_lin_cov lc_init_typed lc_star

theorem lc_final_isFinal : lcFinal.isFinal := trivial

/-- **No reachable state of the lifecycle is trapped.** -/
theorem lc_no_trap : ¬ ∃ st', StepStar lcInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov lc_init_typed hstar htrap


/-! ## 2. Mutable reference and fixed point -/

/-! ### 11.18 Positive lifecycle witnesses for `refNew` / `get` / `replace` and for `fix`

The mutable-reference lifecycle is typeable on the dynamic-accounting layer: `Step.refNewOk`
allocates a droppable cell in region `0`, `Step.letBind` binds the location, `Step.getOk` /
`Step.replaceOk` read and write through it, and `Step.letExit` leaves the `let` region.  The
recursive fixed point is typeable as well: `Step.fixBeta` unfolds `fix (λx. e)` into the
recursive closure `recLam e`.  These sections record inhabited chains of
`ConfigTypingLinCov` states, so the no-trap theorem is non-vacuous about both lifecycles.
-/

/-- Store typing of the reference witness: the same single empty active region as the
    capability witness. -/
def rfST : StoreTy := lcST

/-- Store of the reference witness. -/
def rfS : Store := lcS

/-- **Mutable-reference program** `let x = refNew #() in get x`: allocate a `l0` cell holding
    `()` and read it straight back. -/
def rfProg : EExpr 0 := .letReg (.refNew (.unit : EVal 0)) (.get (.var 0))

/-- The initial state of the reference witness. -/
def rfInit : MachineState := .running rfProg [] rfS []

/-- The store after the allocation (region `0` holds the fresh cell). -/
def rfS1 : Store := storeAllocRef rfS 0 .unit

/-- The store typing after the allocation. -/
def rfST1 : StoreTy := storeTyAppendCell rfST 0 .unit

/-- The store after entering the `let` region (the location is bound). -/
def rfS2 : Store := rfS1 ++ [RegionState.active []]

/-- The final state of the reference witness: the value was read and the region left. -/
def rfFinal : MachineState := .running (.val (.unit : EVal 0)) [] (storeFree rfS2 1) []

theorem rf_storeOk : StoreOk rfST rfS :=
  storeOk_append_active (ST := []) (S := []) linStoreOk_nil

theorem rf_storeLin : StoreLin rfST rfS :=
  storeLin_append_region (ST := []) (S := []) linStoreLin_nil

theorem rf_storeUnlocked : StoreUnlocked rfS :=
  storeUnlocked_append_region linStoreUnlocked_nil

theorem rf_activeBelow : ActiveBelow 1 rfST :=
  activeBelow_append_active (b := 0) (ST := []) linActiveBelow_nil (by omega)

theorem rf_accounting : LinAccounting rfS ([] : List Loc) := lc_accounting

theorem rf_storeCover : StoreCoverAll rfS := by
  intro j c cells cell hj hc
  cases j with
  | zero =>
      simp only [rfS, lcS, List.getElem?_cons_zero, Option.some.injEq,
        RegionState.active.injEq] at hj
      subst hj
      simp at hc
  | succ j => simp only [rfS, lcS, List.getElem?_cons_succ, List.getElem?_nil] at hj; cases hj

/-- The reference program is typable: `rRefNew` types the allocation at `.ref 0 unit` and
    `rGet` reads the cell back at `unit`. -/
theorem rf_typing : RTyping rfST 1 RCtx.empty rfProg .unit := by
  refine RTyping.rLetReg (a := .ref 0 .unit) (b := .unit)
    (.rRefNew (by decide) (ST := rfST) rfl rfl
      (by simp [RTy.wf, RTy.wfB]) (.rUnit)) ?_ ?_ ?_ ?_
  · simp [RTy.wf, RTy.wfB]
  · simp [RTy.wf, RTy.wfB]
  · exact .rGet (.rVar (by rfl) (by simp [RTy.wf, RTy.wfB]))
  · exact Or.inl rfl

theorem rf_init_typed : ConfigTypingLinCov rfInit .unit := by
  haveI : FreshK ([] : List ContCell) := ⟨fun k cell hk => by simp at hk⟩
  refine ConfigTypingLinCov.mk (ST := rfST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [rfST, lcST]) rf_activeBelow rf_storeOk rf_storeLin rf_storeUnlocked rf_typing
    .sNil rf_accounting ⟨trivial, trivial⟩ trivial rf_storeCover
    (by
      refine ContAccounting.mk (fun k => ?_)
      have h0 : contOcc k rfProg = 0 := rfl
      simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0])

/-- The five-step reference chain: push the `let`, allocate, bind, read, exit. -/
theorem rf_star : StepStar rfInit rfFinal := by
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail (Step.refNewOk (S := rfS) (cells := ([] : List RCell))
    (v := (.unit : EVal 0)) (by rfl)) ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail (Step.getOk (l := ⟨0, 0⟩) (S := rfS2) (v := (.unit : EVal 0))
    (by rfl)) ?_
  exact StepStar.tail Step.letExit (StepStar.refl _)

theorem rf_final_typed : ConfigTypingLinCov rfFinal .unit :=
  stepStar_preservation_lin_cov rf_init_typed rf_star

theorem rf_final_isFinal : rfFinal.isFinal := trivial

/-- **No reachable state of the reference lifecycle is trapped.** -/
theorem rf_no_trap : ¬ ∃ st', StepStar rfInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov rf_init_typed hstar htrap

/-- **Recursive fixed-point program** `fix (λx. #())`: one unfolding to `()`. -/
def fixProg : EExpr 0 := .fix (.lam (.val (.unit : EVal 1)))

/-- The initial state of the fixed-point witness (empty store, bound `0`). -/
def fixInit : MachineState := .running fixProg [] ([] : Store) []

/-- The fixed point is typable: `rFix` types it at `unit`, the `recOk` type of `rLam`'s
    self-arrow, and `rRecLam` supplies the unfolding value. -/
theorem fix_typing : RTyping ([] : StoreTy) 0 RCtx.empty fixProg .unit :=
  .rFix rfl (.rLam (Nat.zero_le 0) (by simp [RTy.wf, RTy.wfB])
    (by simp [RTy.wf, RTy.wfB]) (.rVal .rUnit) (Or.inl rfl))

theorem fix_init_typed : ConfigTypingLinCov fixInit .unit := by
  haveI : FreshK ([] : List ContCell) := ⟨fun k cell hk => by simp at hk⟩
  exact ConfigTypingLinCov.mk (ST := []) (bound := 0) (a := .unit) (b := .unit)
    (Nat.zero_le _) linActiveBelow_nil linStoreOk_nil linStoreLin_nil linStoreUnlocked_nil
    fix_typing .sNil linAccounting_empty trivial trivial (by intro j c cells cell hj _; simp at hj)
    (by
      refine ContAccounting.mk (fun k => ?_)
      have h0 : contOcc k fixProg = 0 := rfl
      simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0])

/-- The single unfolding step: `fix (λx. #())` steps to `#()` because the body ignores the
    recursive closure. -/
theorem fix_step : Step fixInit (.running (.val (.unit : EVal 0)) [] ([] : Store) []) :=
  Step.fixBeta

theorem fix_final_typed : ConfigTypingLinCov (.running (.val (.unit : EVal 0)) [] ([] : Store) [])
    .unit :=
  step_preservation_lin_cov fix_init_typed fix_step

theorem fix_final_isFinal : (MachineState.running (.val (.unit : EVal 0)) [] ([] : Store) []).isFinal :=
  trivial

/-- **No reachable state of the fixed-point program is trapped.** -/
theorem fix_no_trap :
    ¬ ∃ st', StepStar fixInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov fix_init_typed hstar htrap


/-! ## 3. Single-shot delimited continuation: `capture → promptReturn → letBind → resumeContD → letExit`

The cell below holds the captured slice `let x = #() in x` (a `unit`-context); resuming it
splices the slice back in front of the current stack and flips the cell's `used` flag, after
which the spliced slice runs to a final state.  The single-shot bookkeeping is the `used` field
plus `ContAccounting`, so re-entry into a used cell would be an accounting violation rather than
a machine trap — here the chain is fully inhabited.
-/

/-- The captured slice: `let x = #() in x`, a `unit`-context. -/
def ccSlice : List Frame := [.letCont (.val (.var 0))]

/-- Store typing of the capture witness: two empty active regions. -/
def capST : StoreTy := lcST ++ [RegTy.active []]

/-- Store of the capture witness. -/
def capS : Store := lcS ++ [RegionState.active []]

/-- The resume body stored below the prompt: `resume x 0 #()`. -/
def capEResume : EExpr 1 := .resume (.var 0) 0 (.unit : EVal 1)

/-- The capture stack: the canonical slice above prompt `1`, the resume binder below it. -/
def capF : List Frame := [.letCont (.val (.var 0)), .prompt 1, .letCont capEResume]

/-- The initial configuration, poised at `capture`. -/
def capInit : MachineState := .running (.capture) capF capS []

/-- The fresh cell allocated by capture. -/
def capK1 : List ContCell := contAlloc [] ccSlice

/-- The stack below the prompt after capture. -/
def capRest : List Frame := [.prompt 1, .letCont capEResume]

/-- After `captureOk`: the handle `cont_D 0` is returned and the cell is allocated. -/
def capS1 : MachineState := .running (.val (.contD 0)) capRest capS capK1

/-- After `promptReturn`: region `1` is freed and the handle reaches the resume binder. -/
def capS2 : MachineState :=
  .running (.val (.contD 0)) [.letCont capEResume] (storeFree capS 1) capK1

/-- The resume program substituted for the bound handle. -/
def capResumeProg : EExpr 0 := .resume (.contD 0) 0 (.unit : EVal 0)

/-- After `letBind`: the handle is bound and a fresh let-region is entered. -/
def capS3 : MachineState :=
  .running capResumeProg [.letMark (storeFree capS 1).length]
    ((storeFree capS 1) ++ [RegionState.active []]) capK1

/-- After `resumeContD`: the captured slice is spliced back and the cell is marked used. -/
def capS4 : MachineState :=
  .running (.val (.unit : EVal 0)) (ccSlice ++ [.letMark (storeFree capS 1).length])
    ((storeFree capS 1) ++ [RegionState.active []]) (contMarkUsed capK1 0)

/-- After the spliced `let` is bound: two pending let-regions. -/
def capS5 : MachineState :=
  .running (.val (.unit : EVal 0))
    [.letMark ((storeFree capS 1) ++ [RegionState.active []]).length,
      .letMark (storeFree capS 1).length]
    (((storeFree capS 1) ++ [RegionState.active []]) ++ [RegionState.active []])
    (contMarkUsed capK1 0)

/-- After leaving the inner spliced let-region. -/
def capS6 : MachineState :=
  .running (.val (.unit : EVal 0)) [.letMark (storeFree capS 1).length]
    (storeFree (((storeFree capS 1) ++ [RegionState.active []]) ++ [RegionState.active []])
      (((storeFree capS 1) ++ [RegionState.active []]).length))
    (contMarkUsed capK1 0)

/-- The final state after leaving both let-regions. -/
def capFinal : MachineState :=
  .running (.val (.unit : EVal 0)) []
    (storeFree (storeFree (((storeFree capS 1) ++ [RegionState.active []]) ++ [RegionState.active []])
      (((storeFree capS 1) ++ [RegionState.active []]).length)) ((storeFree capS 1).length))
    (contMarkUsed capK1 0)

theorem cap_storeOk : StoreOk capST capS :=
  storeOk_append_active (ST := lcST) (S := lcS) lc_storeOk

theorem cap_storeLin : StoreLin capST capS :=
  storeLin_append_region (ST := lcST) (S := lcS) lc_storeLin

theorem cap_storeUnlocked : StoreUnlocked capS :=
  storeUnlocked_append_region lc_storeUnlocked

theorem cap_activeBelow : ActiveBelow 2 capST := by
  have h := activeBelow_append_active (b := 1) (ST := lcST) lc_activeBelow (by simp [lcST])
  simpa [capST, lcST] using h

theorem cap_accounting : LinAccounting capS ([] : List Loc) :=
  linAccounting_append_region (S := lcS) (O := []) lc_accounting

theorem cap_storeCover : StoreCoverAll capS :=
  storeCoverAll_append_region rf_storeCover

/-- The below-prompt stack shape: `let h = #() in resume h 0 #()`, a `unit` binder. -/
theorem cap_stackTyping :
    StackTyping capST 2 capRest (.contD 0 .unit) .unit := by
  refine StackTyping.sPrompt (outerBound := 1) (p := 1) (F := [.letCont capEResume])
    (a := (.contD 0 .unit)) (b := .unit) (by decide) (by decide) ?_
    (by simp [RTy.wf, RTy.wfB]) ?_
  · intro j cells hj1 hj2
    omega
  · refine StackTyping.sLetCont (a := (.contD 0 .unit)) (b1 := .unit)
      (e2 := capEResume) ?_ ?_ ?_ ?_ StackTyping.sNil
    · simp [RTy.wf, RTy.wfB]
    · simp [RTy.wf, RTy.wfB]
    · exact .rResume (.rVar (by rfl) (by simp [RTy.wf, RTy.wfB])) .rUnit
    · exact Or.inr (by rfl)

theorem cap_init_typed : ConfigTypingLinCov capInit .unit := by
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  refine ConfigTypingLinCov.captureMk (ST := capST) (bound := 2) (b := .unit)
    (F := capF) (S := capS) (K := []) ?_ cap_activeBelow cap_storeOk cap_storeLin
    cap_storeUnlocked (by decide) ?_ ?_ ?_ ?_ cap_storeCover ?_
  · simp [capST, lcST]
  · have hsplit : (contSplit capF).2 = capRest := by simp [capF, capRest, contSplit]
    rw [hsplit]
    exact cap_stackTyping
  · refine ⟨contSliceCtx_letCont_val_var, ?_, ?_⟩
    · intro S
      exact ⟨trivial, trivial⟩
    · intro S
      rfl
  · have h0 : stackObligs capS capF = [] := rfl
    rw [h0]
    exact cap_accounting
  · simp [capF, capEResume, StackCoverAll, CoverAll]
  · refine ContAccounting.mk (fun k => ?_)
    have h0 : contOcc k (.capture : EExpr 0) = 0 := rfl
    have hs : stackContOcc k capF = 0 := by
      simp [capF, capEResume, stackContOcc, contOcc]
    simp [contOccCfg, cellsContOcc, contUsedFlag, h0, hs]

theorem subst0_contD_resume_unit (k : ContId) (beta : ActionId) :
    subst0 (.contD k) (.resume (.var 0) beta (.unit : EVal 1)) =
      .resume (.contD k) beta (.unit : EVal 0) := rfl

theorem cap_step1 : Step capInit capS1 := Step.captureOk

theorem cap_step2 : Step capS1 capS2 := Step.promptReturn

theorem cap_step3 : Step capS2 capS3 := by
  simpa [capS2, capS3, capEResume, capResumeProg, subst0_contD_resume_unit] using
    (Step.letBind (v := (.contD 0 : EVal 0)) (e2 := capEResume)
      (F := ([] : List Frame)) (S := storeFree capS 1) (K := capK1))

theorem cap_step4 : Step capS3 capS4 := by
  simpa [capS3, capS4, capK1, ccSlice, contSliceOf, contAlloc, capResumeProg] using
    (Step.resumeContD (k := 0) (beta := 0) (v := (.unit : EVal 0))
      (F := [.letMark (storeFree capS 1).length])
      (S := (storeFree capS 1) ++ [RegionState.active []]) (K := capK1)
      (cell := ⟨false, ccSlice⟩) (by rfl) (by rfl))

theorem cap_step5 : Step capS4 capS5 := by
  simpa [capS4, capS5, ccSlice, subst0, subETerm] using
    (Step.letBind (v := (.unit : EVal 0)) (e2 := .val (.var 0))
      (F := [.letMark (storeFree capS 1).length])
      (S := (storeFree capS 1) ++ [RegionState.active []]) (K := contMarkUsed capK1 0))

theorem cap_step6 : Step capS5 capS6 := Step.letExit

theorem cap_step7 : Step capS6 capFinal := Step.letExit

theorem cap_star : StepStar capInit capFinal := by
  exact StepStar.tail cap_step1
    (StepStar.tail cap_step2
      (StepStar.tail cap_step3
        (StepStar.tail cap_step4
          (StepStar.tail cap_step5
            (StepStar.tail cap_step6
              (StepStar.tail cap_step7 (StepStar.refl _))))))) 

theorem cap_final_typed : ConfigTypingLinCov capFinal .unit :=
  stepStar_preservation_lin_cov cap_init_typed cap_star

theorem cap_final_isFinal : capFinal.isFinal := trivial

theorem cap_no_trap : ¬ ∃ st', StepStar capInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov cap_init_typed hstar htrap

theorem cap_cell_used : (contMarkUsed capK1 0)[0]? = some ⟨true, ccSlice⟩ := rfl


/-! ## 4. The unified Layer 2 fragment: closure, application, active algebra, references, `roll`/`unroll`

One closed program exercising every construct that the unified bridge adds:

```
let f = (λu. u) in                                -- closure + application (`vLam` / `tApp`)
withAlgAct (algAct .topReg aff 0 unit 0) in
  let x = refNew #() in                           -- mutable-reference allocation (`tNew`)
  let c = f #() in                                -- application of the closure
  let b = unroll (roll c) (w => w) in             -- iso-recursive `roll`/`unroll` round trip
  replace x b                                     -- write through the reference (`tReplace`)
```
-/

/-- A one-state, action-free protocol schema: the witness only needs `Δ.protos g = some proto`. -/
def wProto : ProtoSchema (Ty 0 0) where
  nP := 1
  nD := 1
  q0 := 0
  nActP := fun _ => 0
  nActD := fun _ => 0
  deltaP := fun _ k => nomatch k
  deltaD := fun _ k => nomatch k
  obligP := fun _ => .droppable
  obligD := fun _ => .droppable
  payloadP := fun _ k => nomatch k
  payloadD := fun _ k => nomatch k
  exitTy := fun _ k => nomatch k
  isResuming := fun _ => false
  onCycle := fun _ => false

/-- The type environment of the witness: every protocol id denotes `wProto`. -/
def wEnv : TyEnv 0 := { TyEnv.empty with protos := fun _ => some wProto }

/-! ## 9. A unified Layer 2 witness: `withAlgAct` + closure/application + `roll`/`unroll` +
`refNew`/`replace`

One closed program exercising every construct the unified fragment adds on top of the
reference lifecycle of witness 2:

```
let f = (λu. u) in                                -- closure + application (`vLam` / `tApp`)
withAlgAct (algAct .topReg aff 0 unit 0) in
  let x = refNew #() in                           -- mutable-reference allocation (`tNew`)
  let c = f #() in                                -- application of the closure
  let b = unroll (roll c) (w => w) in             -- iso-recursive `roll`/`unroll` round trip
  replace x b                                     -- write through the reference (`tReplace`)
```
-/

/-- The witness program. -/
def xProg : Expr 0 0 0 :=
  .letIn (.val (.lam .topReg Modality.any (.unit : Ty 0 0) (.val (.var 0))))
    (.withAlgAct .topReg (.algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
      (.letIn (.refNew .topReg (.unit : Val 0 2 2))
        (.letIn (.app (.var 2) (.unit : Val 0 3 3))
          (.letIn (.unroll (.roll (.var 0)) (.val (.unit : Val 0 4 5)))
            (.replace (.var 2) (.var 0))))))

/-- The usage of a body transported back across its binder: `shiftUsage (popVar Ω)`. -/
def Usage.scope {d n : Nat} (Ω : Usage (d + 1) (n + 1)) : Usage d n :=
  Usage.shiftUsage (Usage.popVar Ω)

/-- Usage of `replace x b` at `(d, n) = (5, 5)` (`x` is `var 2`, `b` is `var 0`). -/
def xU5 : Usage 5 5 := Usage.seq (Usage.singleVar 2) (Usage.singleVar 0)

/-- Usage of `unroll (roll c) (w => w)` at `(d, n) = (4, 4)`. -/
def xU4e : Usage 4 4 :=
  Usage.seq (Usage.singleVar 0)
    (Usage.popVar (d := 4) (n := 4) (Usage.zero (d := 4) (n := 5)))

/-- Usage of the `b`-let at `(d, n) = (4, 4)`. -/
def xU4 : Usage 4 4 := Usage.seq xU4e (Usage.scope (d := 4) (n := 4) xU5)

/-- Usage of `app f #()` at `(d, n) = (3, 3)` (`f` is `var 2`). -/
def xU3e : Usage 3 3 := Usage.seq (Usage.singleVar 2) Usage.zero

/-- Usage of the `c`-let at `(d, n) = (3, 3)`. -/
def xU3 : Usage 3 3 := Usage.seq xU3e (Usage.scope (d := 3) (n := 3) xU4)

/-- Usage of the `x`-let at `(d, n) = (2, 2)`. -/
def xU2 : Usage 2 2 := Usage.seq Usage.zero (Usage.scope (d := 2) (n := 2) xU3)

/-- Usage of the `withAlgAct` scope at `(d, n) = (1, 1)`. -/
def xU1 : Usage 1 1 := Usage.seq Usage.zero (Usage.scope (d := 1) (n := 1) xU2)

/-- Usage of the closure value `λu. u` at `(d, n) = (0, 0)`. -/
def xLamU : Usage 0 0 := Usage.closeUsage .topReg Modality.any
  (Usage.popVar (d := 0) (n := 0) (Usage.singleVar (d := 0) (n := 1) 0))

/-- Usage of the whole program. -/
def xU0 : Usage 0 0 := Usage.seq xLamU (Usage.scope (d := 0) (n := 0) xU1)

theorem xU1_checkBinder : Usage.checkBinder 0 Modality.any xU1 = true := by decide

theorem xU2_checkBinder : Usage.checkBinder 0 Modality.aff xU2 = true := by decide

theorem xU3_checkBinder : Usage.checkBinder 0 Modality.aff xU3 = true := by decide

theorem xU4_checkBinder : Usage.checkBinder 0 Modality.any xU4 = true := by decide

theorem xU5_checkBinder : Usage.checkBinder 0 Modality.any xU5 = true := by decide

theorem xU5_seqGuard {tv : Nat} {Γ : Ctx tv 5 5} :
    Usage.SeqGuard Γ (Usage.singleVar 2) (Usage.singleVar 0) := by
  have hB : ∀ z : Fin 5, (Usage.singleVar (d := 5) (n := 5) (0 : Fin 5)).B z = Upper.u0 :=
    fun _ => rfl
  have hC : ∀ k : Fin 5, (Usage.singleVar (d := 5) (n := 5) (2 : Fin 5)).C.may k = false :=
    fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU4e_seqGuard {tv : Nat} {Γ : Ctx tv 4 4} :
    Usage.SeqGuard Γ (Usage.singleVar 0)
      (Usage.popVar (d := 4) (n := 4) (Usage.zero (d := 4) (n := 5))) := by
  have hB : ∀ z : Fin 4,
      (Usage.popVar (d := 4) (n := 4) (Usage.zero (d := 4) (n := 5))).B z
        = Upper.u0 := fun _ => rfl
  have hC : ∀ k : Fin 4, (Usage.singleVar (d := 4) (n := 4) (0 : Fin 4)).C.may k = false :=
    fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU4_seqGuard {tv : Nat} {Γ : Ctx tv 4 4} :
    Usage.SeqGuard Γ xU4e (Usage.scope (d := 4) (n := 4) xU5) := by
  have hB : ∀ z : Fin 4, (Usage.scope (d := 4) (n := 4) xU5).B z = Upper.u0 := by decide
  have hC : ∀ k : Fin 4, xU4e.C.may k = false := fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU3e_seqGuard {tv : Nat} {Γ : Ctx tv 3 3} :
    Usage.SeqGuard Γ (Usage.singleVar 2) Usage.zero := by
  have hB : ∀ z : Fin 3, (Usage.zero (d := 3) (n := 3)).B z = Upper.u0 := fun _ => rfl
  have hC : ∀ k : Fin 3, (Usage.singleVar (d := 3) (n := 3) (2 : Fin 3)).C.may k = false :=
    fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU3_seqGuard {tv : Nat} {Γ : Ctx tv 3 3} :
    Usage.SeqGuard Γ xU3e (Usage.scope (d := 3) (n := 3) xU4) := by
  have hB : ∀ z : Fin 3, (Usage.scope (d := 3) (n := 3) xU4).B z = Upper.u0 := by decide
  have hC : ∀ k : Fin 3, xU3e.C.may k = false := fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU2_seqGuard {tv : Nat} {Γ : Ctx tv 2 2} :
    Usage.SeqGuard Γ Usage.zero (Usage.scope (d := 2) (n := 2) xU3) := by
  have hB : ∀ z : Fin 2, (Usage.scope (d := 2) (n := 2) xU3).B z = Upper.u0 := by decide
  have hC : ∀ k : Fin 2, (Usage.zero (d := 2) (n := 2)).C.may k = false := fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xU1_seqGuard {tv : Nat} {Γ : Ctx tv 1 1} :
    Usage.SeqGuard Γ Usage.zero (Usage.scope (d := 1) (n := 1) xU2) := by
  have hB : ∀ z : Fin 1, (Usage.scope (d := 1) (n := 1) xU2).B z = Upper.u0 := by decide
  have hC : ∀ k : Fin 1, (Usage.zero (d := 1) (n := 1)).C.may k = false := fun _ => rfl
  exact ⟨fun z hz => absurd (hB z) hz, fun k hk => by rw [hC k] at hk; cases hk⟩

theorem xLam_checkBinder :
    Usage.checkBinder (d := 0) (n := 1) 0 Modality.any
      (Usage.singleVar (d := 0) (n := 1) 0) = true := by decide

theorem xLam_noMayCut :
    Cut.NoMayCut (Usage.popVar (d := 0) (n := 0)
      (Usage.singleVar (d := 0) (n := 1) 0)).C := by
  intro i
  exact Fin.elim0 i

theorem xLam_capturesWf :
    Usage.CapturesWf .topReg (Ctx.empty (tv := 0) (d := 0))
      (Usage.closeUsage .topReg Modality.any
        (Usage.popVar (d := 0) (n := 0) (Usage.singleVar (d := 0) (n := 1) 0))) := by
  intro z
  exact Fin.elim0 z

theorem xU0_seqGuard :
    Usage.SeqGuard (Ctx.empty (tv := 0) (d := 0)) xLamU
      (Usage.scope (d := 0) (n := 0) xU1) :=
  ⟨fun z => Fin.elim0 z, fun k => Fin.elim0 k⟩

set_option linter.defProp false in
/-- **The unified witness is typable in Layer 2**, with an explicit derivation (every usage side
    condition discharged). -/
def xProgDeriv : Typing wEnv Ctx.empty xProg (.unit : Ty 0 0) xU0 := by
  refine .tLet (a := .arrow .topReg Modality.any (.unit : Ty 0 0) (.unit : Ty 0 0))
    (bBody := (.unit : Ty 0 1)) (b := (.unit : Ty 0 0))
    (Ω1 := xLamU) (Ω2 := xU1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact .tVal (.vLam (a := (.unit : Ty 0 0)) (m := Modality.any) Kinding.unit
      (.tVal (.vVar (x := 0) rfl)) xLam_noMayCut xLam_checkBinder xLam_capturesWf rfl rfl)
  · exact .arrow Kinding.unit Kinding.unit
  · refine .tWithAlgAct (proto := wProto) (g := 0) (aid := 0) (bRet := (.unit : Ty 0 1))
      (bBody := (.unit : Ty 0 2)) (r := .topReg) (rAlg := .topReg) (m0 := Modality.aff)
      (vAlg := .algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0) (Ωf := Usage.zero)
      (Ωb := xU2) rfl ?_ rfl rfl ?_ ?_ ?_ ?_
    · exact .vAlgAct (Kinding.unit)
    · refine .tLet (a := .ref .topReg Modality.aff (.unit : Ty 0 2))
        (bBody := (.unit : Ty 0 3)) (b := (.unit : Ty 0 2)) (Ω1 := Usage.zero) (Ω2 := xU3)
        ?_ ?_ ?_ ?_ ?_ ?_
      · exact .tNew (a := (.unit : Ty 0 2)) rfl Kinding.unit .vUnit
      · exact .ref (Kinding.sub Kinding.unit)
      · refine .tLet (a := (.unit : Ty 0 3)) (bBody := (.unit : Ty 0 4)) (b := (.unit : Ty 0 3))
          (Ω1 := xU3e) (Ω2 := xU4) ?_ ?_ ?_ ?_ ?_ ?_
        · exact .tApp (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 3))
            (b := (.unit : Ty 0 3)) (Ω1 := Usage.singleVar 2) (Ω2 := Usage.zero)
            (.vVar rfl) .vUnit rfl xU3e_seqGuard
        · exact Kinding.unit
        · refine .tLet (a := (.unit : Ty 0 4)) (bBody := (.unit : Ty 0 5))
            (b := (.unit : Ty 0 4)) (Ω1 := xU4e) (Ω2 := xU5) ?_ ?_ ?_ ?_ ?_ ?_
          · refine .tUnroll (Δ := wEnv) (body := (.unit : Ty 1 4)) (b := (.unit : Ty 0 4))
              (Ω1 := Usage.singleVar 0) (Ω2 := Usage.zero (d := 4) (n := 5)) ?_ ?_ ?_ ?_
            · exact .vRoll (body := (.unit : Ty 1 4)) (.vVar rfl)
            · exact .tVal .vUnit
            · decide
            · exact xU4e_seqGuard
          · exact Kinding.unit
          · exact .tReplace (a := (.unit : Ty 0 5)) (r := .topReg)
              (Ω1 := Usage.singleVar 2) (Ω2 := Usage.singleVar 0) Kinding.unit (.vVar rfl)
              (.vVar rfl) xU5_seqGuard
          · exact xU5_checkBinder
          · simp [Ty.strengthen]
          · exact xU4_seqGuard
        · exact xU4_checkBinder
        · simp [Ty.strengthen]
        · exact xU3_seqGuard
      · exact xU3_checkBinder
      · simp [Ty.strengthen]
      · exact xU2_seqGuard
    · exact xU2_checkBinder
    · simp [Ty.strengthen]
    · exact xU1_seqGuard
  · exact xU1_checkBinder
  · simp [Ty.strengthen]
  · exact xU0_seqGuard


/-- The closure body `#()` erases to a covered, handle-free term. -/
theorem xLam_body_cover : ∀ S : Store, Proofs.CoverAll S (erase (.val (.var 0) : Expr 0 0 1)) := by
  intro S
  exact trivial

theorem xLam_body_cont : ∀ k : ContId, Proofs.contOcc k (erase (.val (.var 0) : Expr 0 0 1)) = 0 := by
  intro k
  rfl

/-- **The unified witness lies in the unified fragment** (`withAlgAct` + closure + application +
    `roll`/`unroll` + `refNew`/`replace`). -/
theorem xProg_pfrag : BridgeFrag (Ctx.empty (tv := 0) (d := 0)) xProg (.unit : Ty 0 0) := by
  refine BridgeFrag.letIn (a := .arrow .topReg Modality.any (.unit : Ty 0 0) (.unit : Ty 0 0))
    (bBody := (.unit : Ty 0 1)) (b := (.unit : Ty 0 0)) (m := Modality.any) ?_ ?_
    (by simp [Ty.strengthen])
  · refine BridgeFrag.val (BridgeFrag.lam (Δ := wEnv) (Ω := Usage.singleVar (d := 0) (n := 1) 0)
      (hbody := .tVal (.vVar (x := 0) rfl))
      (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 0))
      (b := (.unit : Ty 0 0)) (Γ := Ctx.empty) ?_ (by decide) xLam_body_cover
      xLam_body_cont)
    exact fun z => Fin.elim0 z
  · refine BridgeFrag.withAlgAct (r := .topReg) (rAlg := .topReg) (m0 := Modality.aff) (g := 0)
      (q := wProto.q0.val) (aid := 0) (vAlg := .algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
      (bBody := (.unit : Ty 0 2)) (bRet := (.unit : Ty 0 1)) BridgeFrag.algAct ?_
      (by simp [Ty.strengthen])
    refine BridgeFrag.letIn (a := .ref .topReg Modality.aff (.unit : Ty 0 2))
      (bBody := (.unit : Ty 0 3)) (b := (.unit : Ty 0 2)) (m := Modality.any) ?_ ?_
      (by simp [Ty.strengthen])
    · exact BridgeFrag.new (r := .topReg) (a := (.unit : Ty 0 2)) BridgeFrag.unit (by decide)
    · refine BridgeFrag.letIn (a := (.unit : Ty 0 3)) (bBody := (.unit : Ty 0 4))
        (b := (.unit : Ty 0 3)) (m := Modality.any) ?_ ?_ (by simp [Ty.strengthen])
      · refine BridgeFrag.app (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 3))
          (b := (.unit : Ty 0 3)) (BridgeFrag.var (Γ := _) 2) BridgeFrag.unit (by decide) (by decide)
      · refine BridgeFrag.letIn (a := (.unit : Ty 0 4)) (bBody := (.unit : Ty 0 5))
          (b := (.unit : Ty 0 4)) (m := Modality.any) ?_ ?_ (by simp [Ty.strengthen])
        · refine BridgeFrag.unroll (body := (.unit : Ty 1 4)) (m := Modality.any)
            (BridgeFrag.roll (r := .topReg) (BridgeFrag.var (Γ := _) 0) (by decide)) (BridgeFrag.val BridgeFrag.unit) (by decide)
        · refine BridgeFrag.replace (r := .topReg) (a := (.unit : Ty 0 5))
            (BridgeFrag.var (Γ := _) 2) (BridgeFrag.var (Γ := _) 0) (by decide)


theorem xProg_typing :
    ∃ Ω : Usage 0 0, Typing wEnv Ctx.empty xProg (.unit : Ty 0 0) Ω :=
  ⟨xU0, xProgDeriv⟩

/-- **The unified witness is covered-typable**, through the unified bridge. -/
theorem xProg_init_typed :
    ConfigTypingLinCov (.running (erase xProg) [] srcS []) (.unit : RTy) := by
  have hrt : RTyping srcST 1 RCtx.empty (erase xProg)
      (rtOfP (fun i => Fin.elim0 i) (.unit : Ty 0 0)) := by
    have hb := bridge_erase_rtping xProg_pfrag srcST 1 (fun i => Fin.elim0 i) (by omega)
      (fun i => Fin.elim0 i) ⟨[], rfl⟩
    rwa [rtCtxP_empty] at hb
  have hobl : LinAccounting srcS
      (exprObligs srcS (erase xProg) ++ stackObligs srcS ([] : List Frame)) := by
    rw [exprObligs_nil_of_emptyCells srcS_emptyCells,
      stackObligs_nil_of_emptyCells srcS_emptyCells, List.nil_append]
    exact src_accounting
  refine ConfigTypingLinCov.mk (ST := srcST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [srcST]) src_activeBelow src_storeOk src_storeLin src_storeUnlocked hrt .sNil hobl
    ?_ trivial src_storeCover ?_
  · exact bridge_coverAll xProg_pfrag srcS
  · refine ContAccounting.mk (fun k => ?_)
    have hz : contOcc k (erase xProg) = 0 := bridge_contOcc xProg_pfrag k
    simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, hz]

theorem xProg_no_trap :
    ¬ ∃ st', StepStar (.running (erase xProg) [] srcS []) st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov xProg_init_typed hstar htrap

/-! ### 9.1 The run: `letPush`/`letBind` → `withAlgActEnter` → `refNewOk` → `appBeta` →
`unrollRoll` → `replaceOk` → region exits → `promptReturn` -/

def yS1 : Store := Proofs.srcS ++ [RegionState.active []]
def yS2 : Store := yS1 ++ [RegionState.active []]
def yS3 : Store := storeAllocRef yS2 0 (.unit : EVal 0)
def yS4 : Store := yS3 ++ [RegionState.active []]
def yS5 : Store := yS4 ++ [RegionState.active []]
def yS6 : Store := yS5 ++ [RegionState.active []]
def yS7 : Store := storeUpdate yS6 ⟨0, 0⟩ (.unit : EVal 0)
def yS8 : Store := storeFree yS7 yS5.length
def yS9 : Store := storeFree yS8 yS4.length
def yS10 : Store := storeFree yS9 yS3.length
def yS11 : Store := storeFree yS10 yS1.length
def yS12 : Store := storeFree yS11 Proofs.srcS.length

/-- The final state of the unified witness run. -/
def yFinal : MachineState := .running (.val (.unit : EVal 0)) [] yS12 []

/-- **The unified witness runs to its final state**: closure binding, prompt entry, allocation,
application β, the `roll`/`unroll` round trip, the write, three region exits, the prompt return
and the closure's region exit. -/
theorem xProg_star : StepStar (.running (erase xProg) [] Proofs.srcS []) yFinal := by
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail Step.withAlgActEnter ?_
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail (Step.refNewOk (S := yS2) (cells := []) rfl) ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail Step.appBeta ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail Step.unrollRoll ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail
    (Step.replaceOk (S := yS6) (l := ⟨0, 0⟩) (vOld := (.unit : EVal 0))
      (vNew := (.unit : EVal 0)) rfl) ?_
  refine StepStar.tail Step.letExit ?_
  refine StepStar.tail Step.letExit ?_
  refine StepStar.tail Step.letExit ?_
  refine StepStar.tail Step.promptReturn ?_
  exact StepStar.tail Step.letExit (StepStar.refl _)

theorem xProg_final : yFinal.isFinal := trivial

/-- Preservation carries the covered configuration typing along the whole run. -/
theorem xProg_final_typed : ConfigTypingLinCov yFinal (.unit : RTy) :=
  stepStar_preservation_lin_cov xProg_init_typed xProg_star

end Irinquia.Proofs
