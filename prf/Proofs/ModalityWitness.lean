import ModalityRuntime
import Proofs.ModalitySoundness

/-!
# Layer 1.5 non-vacuity witnesses

Concrete, fully checked instances of the Layer 1.5 configuration typing, a real
program running to its final state, and the resulting no-trap guarantee.  These
guard the modality/linearity/protocol soundness layer against being vacuously
true (an empty `LConfigTyping` would make `modality_safety_no_trap` empty too).
-/

namespace Irinquia.Proofs

/-! ## Empty store / table / accounting -/

theorem lstoreOk_nil : LStoreOk [] [] [] := by
  refine ⟨rfl, ?_⟩
  intro j
  simp

theorem lcontOk_nil : LContOk [] [] [] := by
  refine ⟨rfl, ?_⟩
  intro k
  simp

theorem linAccounting_nil : LinAccounting [] ([] : List Loc) := by
  refine ⟨List.nodup_nil, ?_⟩
  intro l
  simp [IsUnconsumedLin]

theorem contAccounting_nil : ContAccounting ([] : LContEnv) ([] : List ContId) := by
  refine ⟨List.nodup_nil, ?_⟩
  intro k ct hk _
  simp at hk

theorem lactiveBelow_nil : LActiveBelow 0 ([] : LStoreTy) := by
  intro j cells hj
  simp at hj

/-! ## The sequential unit program -/

theorem lexpr_seq_unit : LExprTyping [] [] 0 (.seq (.val .unit) (.val .unit)) .unit [] [] := by
  exact LExprTyping.eSeq (LExprTyping.eVal LValTyping.vUnit) rfl
    (LExprTyping.eVal LValTyping.vUnit)

/-- The initial configuration of the sequential unit program is well typed. -/
theorem lconfig_seq_unit :
    LConfigTyping (.running (.seq (.val .unit) (.val .unit)) [] [] []) .unit :=
  LConfigTyping.mk (Nat.zero_le _) lactiveBelow_nil lstoreOk_nil lcontOk_nil
    lexpr_seq_unit LStackTyping.sNil linAccounting_nil contAccounting_nil

theorem lseq_step₁ :
    LStep (.running (.seq (.val .unit) (.val .unit)) [] [] [])
      (.running (.val .unit) [.seqCont (.val .unit)] [] []) :=
  LStep.seqPush

theorem lseq_step₂ :
    LStep (.running (.val .unit) [.seqCont (.val .unit)] [] [])
      (.running (.val .unit) [] [] []) :=
  LStep.seqNext

/-- The program runs to its final state in two steps. -/
theorem lseq_star :
    LStepStar (.running (.seq (.val .unit) (.val .unit)) [] [] [])
      (.running (.val .unit) [] [] []) :=
  .tail lseq_step₁ (.tail lseq_step₂ (.refl _))

/-- **Non-vacuity of the no-trap guarantee**: this well-typed program never reaches a
    trapped state (in particular it neither leaks a linear cell nor re-enters a
    continuation). -/
theorem lseq_no_trap :
    ¬ ∃ st', LStepStar (.running (.seq (.val .unit) (.val .unit)) [] [] []) st' ∧
      st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact modality_safety_no_trap lconfig_seq_unit hstar htrap

/-- The program is also *reachable* to a final state (so `isFinal` is not vacuous). -/
theorem lseq_final :
    (LStepStar (.running (.seq (.val .unit) (.val .unit)) [] [] [])
      (.running (.val .unit) [] [] []) ∧
      (LState.running (.val .unit) [] [] []).isFinal) :=
  ⟨lseq_star, trivial⟩

end Irinquia.Proofs
