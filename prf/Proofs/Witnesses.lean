import WitnessSpec
import Typing
import Semantics
import Runtime
import Proofs.MainSoundness
import Proofs.Bridge

/-!
# Four representative end-to-end witnesses (derivations)

The concrete programs, stores and machine configurations of the four witnesses are *data*
living in `WitnessSpec.lean` (part of the trusted computing base).  This module contains
only their derivations — typing, `BridgeFrag`, `StepStar` and no-trap.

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

/-! ## Store type of the linear-capability lifecycle -/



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
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  refine ConfigTypingLinCov.mk (ST := lcST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [lcST]) lc_activeBelow lc_storeOk lc_storeLin
    lc_storeUnlocked lc_typing .sNil lc_accounting ⟨trivial, trivial⟩ trivial ?_
    ⟨trivial, trivial⟩ trivial ?_
  · intro j c cells cell hj hc
    cases j with
    | zero => simp only [lcS, List.getElem?_cons_zero, Option.some.injEq,
        RegionState.active.injEq] at hj; subst hj; simp at hc
    | succ j => simp only [lcS, List.getElem?_cons_succ, List.getElem?_nil] at hj; cases hj
  · refine ContAccounting.mk (fun k => ?_)
    have h0 : contOcc k lcProg = 0 := rfl
    simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0]

/-- A region that is empty in the store is leak-free: the `letExit`/`promptReturn` premise. -/
theorem letExit_free {S : Store} {i : Nat} (hS : S[i]? = some (.active ([] : List RCell))) :
    ∀ cells, S[i]? = some (.active cells) → hasUnconsumedLinR cells = false := by
  intro cells h
  rw [hS] at h
  cases h
  rfl

/-- The five-step lifecycle chain: push the `let`, allocate, bind, consume, exit. -/
theorem lc_star : StepStar lcInit lcFinal := by
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail (Step.allocLinOk (r := 0) (cells := ([] : List RCell)) (S := lcS)
    (by rfl)) ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail (Step.consumeLinOk (l := ⟨0, 0⟩) (S := lcS2) (cells := [linCell])
    (c := linCell) (by rfl) (by rfl) (by rfl) (by rfl)) ?_
  exact StepStar.tail (Step.letExit (letExit_free (S := lcS3) (i := 1) rfl)) (StepStar.refl _)

theorem lc_final_typed : ConfigTypingLinCov lcFinal .unit :=
  stepStar_preservation_lin_cov lc_init_typed lc_star

theorem lc_final_isFinal : lcFinal.isFinal := trivial

/-- **No reachable state of the lifecycle is trapped.** -/
theorem lc_no_trap : ¬ ∃ st', StepStar lcInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov lc_init_typed hstar htrap

/-! ## Store types of the reference lifecycle -/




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



/-- The store typing after the allocation. -/
def rfST1 : StoreTy := storeTyAppendCell rfST 0 .unit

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
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  refine ConfigTypingLinCov.mk (ST := rfST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [rfST, lcST]) rf_activeBelow rf_storeOk rf_storeLin rf_storeUnlocked rf_typing
    .sNil rf_accounting ⟨trivial, trivial⟩ trivial rf_storeCover
    ⟨trivial, trivial⟩ trivial ?_
  refine ContAccounting.mk (fun k => ?_)
  have h0 : contOcc k rfProg = 0 := rfl
  simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0]

/-- The five-step reference chain: push the `let`, allocate, bind, read, exit. -/
theorem rf_star : StepStar rfInit rfFinal := by
  refine StepStar.tail Step.letPush ?_
  refine StepStar.tail (Step.refNewOk (S := rfS) (cells := ([] : List RCell))
    (v := (.unit : EVal 0)) (by rfl)) ?_
  refine StepStar.tail Step.letBind ?_
  refine StepStar.tail (Step.getOk (l := ⟨0, 0⟩) (S := rfS2) (v := (.unit : EVal 0))
    (by rfl)) ?_
  exact StepStar.tail (Step.letExit (letExit_free (S := rfS2) (i := 1) rfl)) (StepStar.refl _)

theorem rf_final_typed : ConfigTypingLinCov rfFinal .unit :=
  stepStar_preservation_lin_cov rf_init_typed rf_star

theorem rf_final_isFinal : rfFinal.isFinal := trivial

/-- **No reachable state of the reference lifecycle is trapped.** -/
theorem rf_no_trap : ¬ ∃ st', StepStar rfInit st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov rf_init_typed hstar htrap

/-- The fixed point is typable: `rFix` types it at `unit`, the `recOk` type of `rLam`'s
    self-arrow, and `rRecLam` supplies the unfolding value. -/
theorem fix_typing : RTyping ([] : StoreTy) 0 RCtx.empty fixProg .unit :=
  .rFix rfl (.rLam (Nat.zero_le 0) (by simp [RTy.wf, RTy.wfB])
    (by simp [RTy.wf, RTy.wfB]) (.rVal .rUnit) (Or.inl rfl))

theorem fix_init_typed : ConfigTypingLinCov fixInit .unit := by
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  exact ConfigTypingLinCov.mk (ST := []) (bound := 0) (a := .unit) (b := .unit)
    (Nat.zero_le _) linActiveBelow_nil linStoreOk_nil linStoreLin_nil linStoreUnlocked_nil
    fix_typing .sNil linAccounting_empty trivial trivial
    (by intro j c cells cell hj _; simp at hj) trivial trivial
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

/-! ## Intermediate states of the capture chain -/



/-- Store typing of the capture witness: two empty active regions. -/
def capST : StoreTy := lcST ++ [RegTy.active []]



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
    (F := capF) (S := capS) (K := []) (by simp [capST, lcST]) cap_activeBelow cap_storeOk
    cap_storeLin cap_storeUnlocked (by decide) ?_ ?_ ?_ ?_ cap_storeCover ?_ ?_
  · have hsplit : (contSplit capF).2 = capRest := by simp [capF, capRest, contSplit]
    rw [hsplit]
    exact cap_stackTyping
  · exact ⟨contSliceCtx_letCont_val_var, (fun S => ⟨trivial, trivial⟩),
      (fun S => rfl), (fun S => by simp [capF, contSplit, StackNoConsumedLoc, NoConsumedLoc]),
      rfl⟩
  · have h0 : stackObligs capS capF = [] := rfl
    rw [h0]
    exact cap_accounting
  · simp [capF, capEResume, StackCoverAll, CoverAll]
  · simp [capF, capEResume, StackNoConsumedLoc, NoConsumedLoc]
  · refine ContAccounting.mk (fun k => ?_)
    have h0 : contOcc k (.capture : EExpr 0) = 0 := rfl
    have hs : stackContOcc k capF = 0 := by
      simp [capF, capEResume, stackContOcc, contOcc]
    simp [contOccCfg, cellsContOcc, contUsedFlag, h0, hs]

theorem subst0_contD_resume_unit (k : ContId) (beta : ActionId) :
    subst0 (.contD k) (.resume (.var 0) beta (.unit : EVal 1)) =
      .resume (.contD k) beta (.unit : EVal 0) := rfl

theorem cap_step1 : Step capInit capS1 := Step.captureOk

theorem cap_step2 : Step capS1 capS2 :=
  Step.promptReturn (v := (.contD 0 : EVal 0)) (p := 1) (F := [.letCont capEResume])
    (S := capS) (K := capK1) (fun cells h => by
      have h' : capS[1]? = some (RegionState.active ([] : List RCell)) := rfl
      rw [h'] at h
      cases h
      rfl)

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

theorem cap_step6 : Step capS5 capS6 :=
  Step.letExit (v := (.unit : EVal 0)) (fun cells h => by
    have h' : (((storeFree capS 1) ++ [RegionState.active []]) ++
        [RegionState.active []])[((storeFree capS 1) ++ [RegionState.active []]).length]?
        = some (.active ([] : List RCell)) := rfl
    rw [h'] at h
    cases h
    rfl)

theorem cap_step7 : Step capS6 capFinal :=
  Step.letExit (v := (.unit : EVal 0)) (fun cells h => by
    have h' : (storeFree (((storeFree capS 1) ++ [RegionState.active []]) ++
        [RegionState.active []])
        (((storeFree capS 1) ++ [RegionState.active []]).length))[(storeFree capS 1).length]?
        = some (.active ([] : List RCell)) := rfl
    rw [h'] at h
    cases h
    rfl)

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

/-! ## 4. The closure body of the unified witness -/

theorem xLam_body_cover : ∀ S : Store, CoverAll S (erase (.val (.var 0) : Expr 0 0 1)) := by
  intro S
  exact trivial

theorem xLam_body_cont : ∀ k : ContId, contOcc k (erase (.val (.var 0) : Expr 0 0 1)) = 0 := by
  intro k
  rfl

/-- Region `0` is the single address space: the runtime context of the (empty) source context
    is empty at every prompt environment, so the closure body sees only its own binder. -/
theorem xLam_body_rtping (a b : Ty 0 0) (hrt : rtOf a = .unit) (hrt' : rtOf b = .unit) :
    ∀ (σ : Fin 0 → Nat) (ST : StoreTy),
      RTyping ST 0 (RCtx.extend (rtOf a) (RCtx.filterWf 0 (rtCtxP σ (Ctx.empty (tv := 0) (d := 0)))))
        (erase (.val (.var 0) : Expr 0 0 1)) (rtOf b) := by
  intro σ ST
  rw [hrt, hrt']
  exact .rVal (.rVar (by rfl) (by rfl))

/-- The witness contexts, one per binder, written out so that the fragment derivation only has
    to discharge side conditions. -/
abbrev xLamT : Ty 0 0 := .arrow .topReg Modality.any (.unit : Ty 0 0) (.unit : Ty 0 0)

abbrev xG1 : Ctx 0 1 1 := Ctx.extend ⟨xLamT.shiftR, Modality.any, []⟩ (Ctx.empty (tv := 0) (d := 1))

abbrev xContT : Ty 0 2 := .contP (.local 0) Modality.aff 0 wProto.q0.val

abbrev xG2 : Ctx 0 2 2 := Ctx.extend ⟨xContT, Modality.aff, []⟩ xG1.shiftR

abbrev xRefT : Ty 0 2 := .ref .topReg Modality.aff (.unit : Ty 0 2)

abbrev xG3 : Ctx 0 3 3 := Ctx.extend ⟨xRefT.shiftR, Modality.any, []⟩ xG2.shiftR

abbrev xG4 : Ctx 0 4 4 := Ctx.extend ⟨(.unit : Ty 0 4), Modality.any, []⟩ xG3.shiftR

abbrev xG5 : Ctx 0 5 5 := Ctx.extend ⟨(.unit : Ty 0 5), Modality.any, []⟩ xG4.shiftR

/-- The innermost `replace x b`. -/
theorem xFrag_replace : BridgeFrag xG5 (.replace (.var 2) (.var 0)) (.unit : Ty 0 5) :=
  BridgeFrag.replace (r := .topReg) (a := (.unit : Ty 0 5)) (hg := by decide)
    (BridgeFrag.var (Γ := xG5) 2 (by decide)) (BridgeFrag.var (Γ := xG5) 0 (by decide))
    (by decide)

/-- The `b`-let: `unroll (roll c) (w => w)`. -/
theorem xFrag_b : BridgeFrag xG4 (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
    (.replace (.var 2) (.var 0))) (.unit : Ty 0 4) :=
  BridgeFrag.letIn (a := (.unit : Ty 0 4)) (bBody := (.unit : Ty 0 5)) (b := (.unit : Ty 0 4))
    (m := Modality.any) ⟨by decide, fun σ => rfl⟩ (by decide)
    (BridgeFrag.unroll (body := (.unit : Ty 1 4)) (m := Modality.any)
      ⟨by decide, fun σ => rfl⟩ (by decide)
      (BridgeFrag.roll (r := .topReg) (hg := by decide)
        (BridgeFrag.var (Γ := xG4) 0 (by decide)) (by decide))
      (BridgeFrag.val (hg := by decide) (BridgeFrag.unit (hg := by decide)))
      (by decide))
    xFrag_replace
    (by simp [Ty.strengthen])

/-- The `c`-let: `f #()`. -/
theorem xFrag_c : BridgeFrag xG3
    (.letIn (.app (.var 2) (.unit : Val 0 3 3))
      (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
        (.replace (.var 2) (.var 0)))) (.unit : Ty 0 3) :=
  BridgeFrag.letIn (a := (.unit : Ty 0 3)) (bBody := (.unit : Ty 0 4)) (b := (.unit : Ty 0 3))
    (m := Modality.any) ⟨by decide, fun σ => rfl⟩ (by decide)
    (BridgeFrag.app (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 3))
      (b := (.unit : Ty 0 3)) (hg := by decide)
      (BridgeFrag.var (Γ := xG3) 2 (by decide)) (BridgeFrag.unit (hg := by decide))
      (by decide) (by decide))
    xFrag_b
    (by simp [Ty.strengthen])

/-- The `x`-let: `refNew #()`. -/
theorem xFrag_x : BridgeFrag xG2
    (.letIn (.refNew .topReg (.unit : Val 0 2 2))
      (.letIn (.app (.var 2) (.unit : Val 0 3 3))
        (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
          (.replace (.var 2) (.var 0))))) (.unit : Ty 0 2) :=
  BridgeFrag.letIn (a := xRefT) (bBody := (.unit : Ty 0 3)) (b := (.unit : Ty 0 2))
    (m := Modality.any) ⟨by decide, fun σ => rfl⟩ (by decide)
    (BridgeFrag.new (r := .topReg) (a := (.unit : Ty 0 2)) (hg := by decide)
      (BridgeFrag.unit (hg := by decide)) rfl (by decide) (by decide) (by decide))
    xFrag_c
    (by simp [Ty.strengthen])

/-- **The unified witness lies in the unified fragment** (`withAlgAct` + closure + application +
    `roll`/`unroll` + `refNew`/`replace`), with every erasure-certificate side condition of
    `BridgeFrag` discharged. -/
theorem xProg_pfrag : BridgeFrag (Ctx.empty (tv := 0) (d := 0)) xProg (.unit : Ty 0 0) := by
  refine BridgeFrag.letIn (a := xLamT) (bBody := (.unit : Ty 0 1)) (b := (.unit : Ty 0 0))
    (m := Modality.any) ⟨by decide, fun σ => rfl⟩ (by decide) ?_ ?_ (by simp [Ty.strengthen])
  · refine BridgeFrag.val (hg := by decide) (BridgeFrag.lam (Δ := wEnv)
      (hbody := .tVal (.vVar (x := 0) (m' := ⟨.l0, .uomega⟩) rfl rfl))
      (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 0)) (b := (.unit : Ty 0 0))
      (e := (.val (.var 0) : Expr 0 0 1)) (Γ := Ctx.empty)
      (hg := by decide) rfl (by decide) (by decide) (fun z => Fin.elim0 z) rfl
      (xLam_body_rtping (.unit : Ty 0 0) (.unit : Ty 0 0) rfl rfl)
      xLam_body_cover xLam_body_cont)
  · refine BridgeFrag.withAlgAct (r := .topReg) (rAlg := .topReg) (m0 := Modality.aff) (g := 0)
      (q := wProto.q0.val) (aid := 0)
      (vAlg := .algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
      (bBody := (.unit : Ty 0 2)) (bRet := (.unit : Ty 0 1)) (hg := by decide)
      (BridgeFrag.algAct (m := Modality.aff) rfl (by decide)) ?_ (by simp [Ty.strengthen]) rfl
    exact xFrag_x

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
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  refine ConfigTypingLinCov.mk (ST := srcST) (bound := 1) (a := .unit) (b := .unit)
    (by simp [srcST]) src_activeBelow src_storeOk src_storeLin src_storeUnlocked hrt .sNil hobl
    ?_ trivial src_storeCover ?_ trivial ?_
  · exact bridge_coverAll xProg_pfrag srcS
  · exact noConsumedLoc_of_emptyCells srcS_emptyCells (erase xProg)
  · refine ContAccounting.mk (fun k => ?_)
    have hz : contOcc k (erase xProg) = 0 := bridge_contOcc xProg_pfrag k
    simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, hz]

theorem xProg_no_trap :
    ¬ ∃ st', StepStar (.running (erase xProg) [] srcS []) st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov xProg_init_typed hstar htrap

/-- **The unified witness runs to its final state**: closure binding, prompt entry, allocation,
application β, the `roll`/`unroll` round trip, the write, three region exits, the prompt return
and the closure's region exit. -/
theorem xProg_star : StepStar (.running (erase xProg) [] srcS []) yFinal := by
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
  refine StepStar.tail (Step.letExit (letExit_free rfl)) ?_
  refine StepStar.tail (Step.letExit (letExit_free rfl)) ?_
  refine StepStar.tail (Step.letExit (letExit_free rfl)) ?_
  refine StepStar.tail (Step.promptReturn (v := (.unit : EVal 0)) (letExit_free rfl)) ?_
  exact StepStar.tail (Step.letExit (letExit_free rfl)) (StepStar.refl _)

theorem xProg_final : yFinal.isFinal := trivial

/-- Preservation carries the covered configuration typing along the whole run. -/
theorem xProg_final_typed : ConfigTypingLinCov yFinal (.unit : RTy) :=
  stepStar_preservation_lin_cov xProg_init_typed xProg_star


/-! ## 5. The unified Layer-2 witness is typable in the leftover-context `Typing` judgment -/

attribute [local semireducible] Ty.strengthen

abbrev gB0 : Ctx 0 1 1 :=
  Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 1) (.unit : Ty 0 1)), Modality.any, []⟩
    (Ctx.empty (tv := 0) (d := 1))

abbrev gCin : Ctx 0 2 2 :=
  Ctx.extend ⟨(.contP (.local 0) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩ (Ctx.shiftR gB0)

abbrev gDin : Ctx 0 3 3 :=
  Ctx.extend ⟨(.ref .topReg Modality.aff (.unit : Ty 0 3)), Modality.aff, []⟩ (Ctx.shiftR gCin)

abbrev gE : Ctx 0 4 4 :=
  Ctx.extend ⟨(.unit : Ty 0 4), Modality.any, []⟩ (Ctx.shiftR gDin)

abbrev gF : Ctx 0 5 5 :=
  Ctx.extend ⟨(.unit : Ty 0 5), Modality.any, []⟩ (Ctx.shiftR gE)

-- the `Γ₂` tails of the nested lets
abbrev gE2 : Ctx 0 (4+1) 4 :=
  Ctx.extend ⟨(.unit : Ty 0 5), Modality.any, []⟩
    (Ctx.extend ⟨(.ref .topReg Modality.aff (.unit : Ty 0 5)), Modality.zero, []⟩
      (Ctx.extend ⟨(.contP (.local 3) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩
        (Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 5) (.unit : Ty 0 5)),
          Modality.any, []⟩ (Ctx.empty (tv := 0) (d := 5)))))

abbrev gD2 : Ctx 0 (3+1) 3 :=
  Ctx.extend ⟨(.ref .topReg Modality.aff (.unit : Ty 0 4)), Modality.zero, []⟩
    (Ctx.extend ⟨(.contP (.local 2) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩
      (Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 4) (.unit : Ty 0 4)),
        Modality.any, []⟩ (Ctx.empty (tv := 0) (d := 4))))

abbrev gC2 : Ctx 0 (2+1) 2 :=
  Ctx.extend ⟨(.contP (.local 1) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩
    (Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 3) (.unit : Ty 0 3)),
      Modality.any, []⟩ (Ctx.empty (tv := 0) (d := 3)))

abbrev gB2 : Ctx 0 (1+1) 1 :=
  Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 2) (.unit : Ty 0 2)), Modality.any, []⟩
    (Ctx.empty (tv := 0) (d := 2))

abbrev gX : Ctx 0 (0+1) 0 := Ctx.empty (tv := 0) (d := 1)

example : (Ctx.setMod (Ctx.setMod gF 2 Modality.zero) 0 Modality.zero)
    = Ctx.extend ⟨(.unit : Ty 0 5), Modality.zero, []⟩ gE2 := rfl
example : Ctx.popLocal gE2
    = Ctx.extend ⟨(.unit : Ty 0 4), Modality.any, []⟩ gD2 := rfl
example : Ctx.popLocal gD2
    = Ctx.extend ⟨(.ref .topReg Modality.aff (.unit : Ty 0 3)), Modality.zero, []⟩ gC2 := rfl
example : Ctx.popLocal gC2
    = Ctx.extend ⟨(.contP (.local 0) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩ gB2 := rfl
example : Ctx.popLocal gB2
    = Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 1) (.unit : Ty 0 1)),
        Modality.any, []⟩ gX := rfl
example : Ctx.popLocal gX = Ctx.empty (tv := 0) (d := 0) := rfl


-- keep the context abbreviations above; now the derivation
theorem xProg_typable :
    ∃ Γ_out : Ctx 0 0 0, Typing wEnv (Ctx.empty (tv := 0) (d := 0)) xProg (.unit : Ty 0 0) Γ_out := by
  -- the innermost `replace`
  have hRep : Typing wEnv gF (.replace (.var 2) (.var 0)) (.unit : Ty 0 5)
      (Ctx.extend ⟨(.unit : Ty 0 5), Modality.any, []⟩ gE2) := by
    have h1 : Typing wEnv gF (.var 2) (.ref .topReg Modality.aff (.unit : Ty 0 5))
        (Ctx.setMod gF 2 Modality.zero) :=
      Typing.vVar (x := 2) (m' := Modality.zero) rfl rfl
    have h2 : Typing wEnv (Ctx.setMod gF 2 Modality.zero) (.var 0) (.unit : Ty 0 5)
        (Ctx.extend ⟨(.unit : Ty 0 5), Modality.any, []⟩ gE2) :=
      Typing.vVar (x := 0) (m' := Modality.any) rfl rfl
    exact Typing.tReplace (a := (.unit : Ty 0 5)) Kinding.unit h1 h2
  -- the `unroll (roll w) (λw. #())` premise of `E`
  have hU : Typing wEnv gE (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
      (.unit : Ty 0 4) gE := by
    have hVar : Typing wEnv gE (.var 0) ((.unit : Ty 1 4).instTV (.mu (.unit : Ty 1 4))) gE :=
      Typing.vVar (x := 0) (m' := Modality.any) rfl rfl
    have hRoll : Typing wEnv gE (.roll (.unit : Ty 1 4) (.var 0)) (.mu (.unit : Ty 1 4)) gE := Typing.vRoll hVar
    have hBody : Typing wEnv
        (Ctx.extend ⟨(.unit : Ty 1 4).instTV (.mu (.unit : Ty 1 4)), Modality.any, []⟩ gE)
        (.val (.unit : Val 0 4 5)) (.unit : Ty 0 4)
        (Ctx.extend ⟨(.unit : Ty 1 4).instTV (.mu (.unit : Ty 1 4)), Modality.any, []⟩ gE) :=
      Typing.tVal (Typing.vUnit (Δ := wEnv) (Γ := Ctx.extend ⟨(.unit : Ty 1 4).instTV
        (.mu (.unit : Ty 1 4)), Modality.any, []⟩ gE))
    exact Typing.tUnroll (body := (.unit : Ty 1 4)) hRoll hBody rfl
  -- `E` (the innermost `let`)
  have hE : Typing wEnv gE
      (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
        (.replace (.var 2) (.var 0))) (.unit : Ty 0 4)
      (Ctx.extend ⟨(.unit : Ty 0 4), Modality.any, []⟩ gD2) :=
    Typing.tLet (a := (.unit : Ty 0 4)) (bBody := (.unit : Ty 0 5)) (b := (.unit : Ty 0 4))
      (m_x_out := Modality.any) (ls_x_out := []) hU Kinding.unit hRep rfl rfl rfl
  -- the application `f #()` of `D`
  have hApp : Typing wEnv gDin (.app (.var 2) (.unit : Val 0 3 3)) (.unit : Ty 0 3) gDin := by
    have h1 : Typing wEnv gDin (.var 2)
        (.arrow .topReg Modality.any (.unit : Ty 0 3) (.unit : Ty 0 3)) gDin :=
      Typing.vVar (x := 2) (m' := Modality.any) rfl rfl
    have h2 : Typing wEnv gDin (.unit : Val 0 3 3) (.unit : Ty 0 3) gDin := Typing.vUnit
    exact Typing.tApp h1 h2 rfl
  -- `D`
  have hD : Typing wEnv gDin
      (.letIn (.app (.var 2) (.unit : Val 0 3 3))
        (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
          (.replace (.var 2) (.var 0)))) (.unit : Ty 0 3)
      (Ctx.extend ⟨(.ref .topReg Modality.aff (.unit : Ty 0 3)), Modality.zero, []⟩ gC2) :=
    Typing.tLet (a := (.unit : Ty 0 3)) (bBody := (.unit : Ty 0 4)) (b := (.unit : Ty 0 3))
      (m_x_out := Modality.any) (ls_x_out := []) hApp Kinding.unit hE rfl rfl rfl
  -- the allocation `refNew #()` of `C`
  have hNew : Typing wEnv gCin (.refNew .topReg (.unit : Val 0 2 2))
      (.ref .topReg Modality.aff (.unit : Ty 0 2)) gCin :=
    Typing.tNew (r := .topReg) (a := (.unit : Ty 0 2)) rfl Kinding.unit rfl Typing.vUnit
  -- `C`
  have hC : Typing wEnv gCin
      (.letIn (.refNew .topReg (.unit : Val 0 2 2))
        (.letIn (.app (.var 2) (.unit : Val 0 3 3))
          (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
            (.replace (.var 2) (.var 0))))) (.unit : Ty 0 2)
      (Ctx.extend ⟨(.contP (.local 0) Modality.aff 0 wProto.q0.val), Modality.aff, []⟩ gB2) :=
    Typing.tLet (a := (.ref .topReg Modality.aff (.unit : Ty 0 2))) (bBody := (.unit : Ty 0 3))
      (b := (.unit : Ty 0 2)) (m_x_out := Modality.zero) (ls_x_out := [])
      hNew (Kinding.ref (Kinding.sub Kinding.unit)) hD rfl rfl rfl
  -- `B` (the `withAlgAct` scope)
  have hB : Typing wEnv gB0
      (.withAlgAct .topReg (.algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
        (.letIn (.refNew .topReg (.unit : Val 0 2 2))
          (.letIn (.app (.var 2) (.unit : Val 0 3 3))
            (.letIn (.unroll (.roll (.unit : Ty 1 4) (.var 0)) (.val (.unit : Val 0 4 5)))
              (.replace (.var 2) (.var 0)))))) (.unit : Ty 0 1)
      (Ctx.extend ⟨(.arrow .topReg Modality.any (.unit : Ty 0 1) (.unit : Ty 0 1)),
        Modality.any, []⟩ gX) :=
    Typing.tWithAlgAct (r := .topReg) (rAlg := .topReg) (m0 := Modality.aff) (g := 0)
      (proto := wProto) (aid := 0)
      (vAlg := .algAct .topReg Modality.aff 0 (.unit : Ty 0 1) 0)
      (bBody := (.unit : Ty 0 2)) (bRet := (.unit : Ty 0 1))
      (m0_out := Modality.aff) (ls0_out := [])
      rfl (Typing.vAlgAct (r := .topReg) (m := Modality.aff) (g := 0) (ret := (.unit : Ty 0 1))
        (aid := 0) Kinding.unit) rfl rfl hC rfl rfl rfl
  -- the closure `λu. u` bound by the outer `let`
  have hA : Typing wEnv (Ctx.empty (tv := 0) (d := 0))
      (.val (.lam .topReg Modality.any (.unit : Ty 0 0) (.val (.var 0))))
      (.arrow .topReg Modality.any (.unit : Ty 0 0) (.unit : Ty 0 0))
      (Ctx.empty (tv := 0) (d := 0)) :=
    Typing.tVal (Typing.vLam (Γ_in := Ctx.empty (tv := 0) (d := 0))
      (Γ_out := Ctx.empty (tv := 0) (d := 0))
      (Γ_bodyIn := Ctx.empty (tv := 0) (d := 0)) (Γ_bodyOut := Ctx.empty (tv := 0) (d := 0))
      (r := .topReg) (m := Modality.any) (a := (.unit : Ty 0 0)) (b := (.unit : Ty 0 0))
      (e := (.val (.var 0) : Expr 0 0 1)) (m_arg_out := Modality.any)
      Kinding.unit (fun x => Fin.elim0 x)
      (Typing.tVal (Typing.vVar (Γ := Ctx.extend ⟨(.unit : Ty 0 0),
          Modality.meet (tyMod wEnv (.unit : Ty 0 0)) Modality.any, []⟩
          (Ctx.empty (tv := 0) (d := 0))) (x := 0) (m' := Modality.any) rfl rfl))
      rfl rfl rfl)
  -- the whole program
  exact ⟨Ctx.popLocal gX,
    Typing.tLet (a := (.arrow .topReg Modality.any (.unit : Ty 0 0) (.unit : Ty 0 0)))
      (bBody := (.unit : Ty 0 1)) (b := (.unit : Ty 0 0))
      (m_x_out := Modality.any) (ls_x_out := []) hA
      (Kinding.arrow Kinding.unit Kinding.unit) hB rfl rfl rfl⟩

end Irinquia.Proofs

