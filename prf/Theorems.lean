import Modality
import Region
import Protocol
import Types
import Usage
import Syntax
import Typing
import Semantics
import Runtime
import Proofs.Modality
import Proofs.Region
import Proofs.Types
import Proofs.Usage
import Proofs.Protocol
import Proofs.Metatheory
import Proofs.CellsMono
import Proofs.LevelUsage
import Proofs.LinAccounting
import Proofs.RValOblig
import Proofs.ObligFn
import Proofs.StoreLinear
import Proofs.Soundness
import Proofs.ContLinear
import Proofs.MainSoundness
import Proofs.Bridge
import Proofs.Witnesses

/-!
# Theorem catalogue

A paper-style index of the development, in the four layers of the architecture.  Every entry
restates a proved result and cites the module that owns its proof; no proof body is inlined
here, so this file is the human-readable table of contents of the formalization.

* **Layer 0** — the static core: the modality semiring and its order, regions, type
  strengthening, the usage discipline, the bipartite protocol metatheory and erasure.
* **Layer 1** — the dynamic CEK machine: store typing, the exclusion of the `.leaked` and
  `.reentered` traps, the single-shot continuation accounting, and progress / preservation /
  no-trap for the covered configuration typing.
* **Layer 2 → Layer 1** — the single unified erasure bridge `Proofs.Bridge`.
* **Witnesses** — the four representative end-to-end programs of `Proofs.Witnesses`.
-/

namespace Irinquia.Theorems

/-! ## Layer 0 — static core -/

/-! ### Modality: semiring laws and the approximation order -/

theorem modality_sat_refl (m : Modality) :
    Modality.sat m m = true :=
  Proofs.modality_sat_refl m

theorem modality_sat_trans (a b c : Modality) :
    Modality.sat a b = true → Modality.sat b c = true → Modality.sat a c = true :=
  Proofs.modality_sat_trans a b c

theorem modality_sat_antisymm (a b : Modality) :
    Modality.sat a b = true → Modality.sat b a = true → a = b :=
  Proofs.modality_sat_antisymm a b

/-! ### Regions and type strengthening -/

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

/-! ### Usage -/

theorem checkBinder_zero {d n : Nat} (x : Fin n) (m : Modality) :
    m.lower = .l0 → Usage.checkBinder x m (Usage.zero (d := d)) = true :=
  Proofs.checkBinder_zero x m

theorem usage_le_refl {d n : Nat} (Ω : Usage d n) :
    Usage.Le Ω Ω :=
  Proofs.usage_le_refl Ω

/-! ### Bipartite protocol metatheory -/

theorem fire_det {s : PState proto} {a : PState.Action s} {s' s'' : PState proto}
    (h1 : PState.fire s a = some s') (h2 : PState.fire s a = some s'') : s' = s'' :=
  Proofs.fire_det h1 h2

theorem run_side_det {k : Nat} {s t u : PState proto}
    (h1 : ProtoRun proto k s t) (h2 : ProtoRun proto k s u) : t.side = u.side :=
  Proofs.run_side_det h1 h2

theorem cycle_parity {k : Nat} {s : PState proto} (h : ProtoRun proto k s s) :
    Proofs.parity k = false :=
  Proofs.cycle_parity h

theorem terminal_iff_abortOnly (s : PState proto) :
    (¬ ∃ s', ProtoStep proto s s') ↔ PState.AbortOnly s :=
  Proofs.terminal_iff_abortOnly s

theorem run_row_frozen {k : Nat} {c c' : Proofs.ProtoCfg proto} (h : Proofs.CfgRun proto k c c') :
    c'.row = c.row :=
  Proofs.run_row_frozen h

theorem mergeAll_sound {l : List (Proofs.Branch proto)} {s : PState proto}
    (h : Proofs.mergeAll l = some (.live s)) : ∀ b ∈ l, b = .bot ∨ b = .live s :=
  Proofs.mergeAll_sound h

/-! ### Erasure is stale-access free -/

theorem no_dangled_on_well_typed {e : Expr 0 0 0} {a : Ty 0 0} {Ω : Usage 0 0} :
    Typing TyEnv.empty Ctx.empty e a Ω →
    ¬ Step (.running (erase e) [] [] []) (.trapped .dangled) :=
  Proofs.no_dangled_on_well_typed

/-! ## Layer 1 — dynamic CEK machine safety -/

/-! ### Store typing -/

theorem storeOk_length {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    S.length = ST.length :=
  Proofs.storeOk_length h

theorem storeOk_cell {ST : StoreTy} {S : Store} (h : StoreOk ST S) (j : Nat) :
    Proofs.CellOk ST S j :=
  Proofs.storeOk_cell h j

theorem storeOk_append_active {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    StoreOk (ST ++ [RegTy.active []]) (S ++ [RegionState.active []]) :=
  Proofs.storeOk_append_active h

theorem storeOk_free {ST : StoreTy} {S : Store} {i : Nat}
    (h : StoreOk ST S) (hi : i < ST.length) (hab : ActiveBelow (i + 1) ST) :
    StoreOk (storeTyFree ST i) (storeFree S i) :=
  Proofs.storeOk_free h hi hab

theorem storeOk_update {ST : StoreTy} {S : Store} {l : Loc} {cells : List RTy}
    {v : EVal 0} {a : RTy} (h : StoreOk ST S) (hst : ST[l.regId]? = some (.active cells))
    (hcell : cells[l.cellId]? = some a) (hlin : a.isLinRes = false)
    (hv : RTyping ST (l.regId + 1) RCtx.empty v a) :
    StoreOk ST (storeUpdate S l v) :=
  Proofs.storeOk_update h hst hcell hlin hv

theorem storeOk_storeConsumeLinear {ST : StoreTy} {S : Store} (h : StoreOk ST S) (l : Loc) :
    StoreOk ST (storeConsumeLinear S l) :=
  Proofs.storeOk_storeConsumeLinear h l

/-! ### Trap exclusion: `.leaked` and `.reentered` -/

theorem leaked_untypable {S : Store} [LinFresh S] {j : Nat} {cells : List RCell}
    (hj : S[j]? = some (.active cells)) : hasUnconsumedLinR cells = false :=
  Proofs.leaked_untypable hj

theorem reentered_used_marks : ∀ (K : List ContCell) {k : ContId} {cell : ContCell},
    K[k]? = some cell → ∃ cell', (contMarkUsed K k)[k]? = some cell' ∧ cell'.used = true :=
  Proofs.reentered_used_marks

theorem reentered_untypable_aux {K : List ContCell} (k : ContId) {cell : ContCell}
    (hk : K[k]? = some cell) (hused : cell.used = true) : ¬ FreshK K :=
  Proofs.reentered_untypable_aux k hk hused

/-! ### Single-shot continuation accounting (`Proofs.ContLinear`) -/

theorem contOcc_subETerm (k : ContId) {n m : Nat} (σ : Fin n → EVal m) :
    ∀ {s : TermSort} (e : ETerm s n),
      Proofs.contOcc k (subETerm σ e) =
        Proofs.contOcc k e +
          Proofs.finSum n (fun y => Proofs.oblCount e y * Proofs.contOcc k (σ y)) :=
  Proofs.contOcc_subETerm k σ

theorem cellsContOcc_mark : ∀ (K : List ContCell) {j : ContId} {cell : ContCell},
    K[j]? = some cell → cell.used = false → ∀ k : ContId,
      Proofs.cellsContOcc k K = Proofs.stackContOcc k cell.slice +
        Proofs.cellsContOcc k (contMarkUsed K j) :=
  Proofs.cellsContOcc_mark

theorem contTableOk_markUsed {K : List ContCell} (h : Proofs.ContTableOk K) (k : ContId) :
    Proofs.ContTableOk (contMarkUsed K k) :=
  Proofs.contTableOk_markUsed h k

theorem contTableOk_alloc {K : List ContCell} (h : Proofs.ContTableOk K) {slice : List Frame}
    (hs : Proofs.ContSliceOk slice) : Proofs.ContTableOk (contAlloc K slice) :=
  Proofs.contTableOk_alloc h hs

theorem exists_unused_of_accounting {e : EExpr 0} {F : List Frame} {K : List ContCell}
    {k : ContId} (h : Proofs.ContAccounting e F K) (hocc : 0 < Proofs.contOccCfg k e F K) :
    ∃ cell, K[k]? = some cell ∧ cell.used = false :=
  Proofs.exists_unused_of_accounting h hocc

theorem resume_reentered_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0} {cell : ContCell}
    (hcont : Proofs.ContAccounting (.resume (.contD k) beta v) F K)
    (hkc : K[k]? = some cell) (hused : cell.used = true) : False :=
  Proofs.resume_reentered_unreachable hcont hkc hused

theorem resume_dangled_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0}
    (hcont : Proofs.ContAccounting (.resume (.contD k) beta v) F K)
    (hnone : K[k]? = none) : False :=
  Proofs.resume_dangled_unreachable hcont hnone

/-! ### Progress, preservation and no-trap (`Proofs.MainSoundness`) -/

theorem progress_lin_cov {st : MachineState} {b : RTy}
    (h : Proofs.ConfigTypingLinCov st b) : st.isFinal ∨ ∃ st', Step st st' :=
  Proofs.progress_lin_cov h

theorem step_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    Proofs.ConfigTypingLinCov st b → Step st st' → Proofs.ConfigTypingLinCov st' b :=
  Proofs.step_preservation_lin_cov

theorem stepStar_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    Proofs.ConfigTypingLinCov st b → StepStar st st' → Proofs.ConfigTypingLinCov st' b :=
  Proofs.stepStar_preservation_lin_cov

theorem trapped_has_no_typing {t : Trap} {b : RTy} :
    ¬ Proofs.ConfigTypingLinCov (.trapped t) b :=
  Proofs.ConfigTypingLinCov.notTrapped

theorem type_safety_no_trap_lin_cov {st st' : MachineState} {b : RTy} :
    Proofs.ConfigTypingLinCov st b → StepStar st st' → ¬ st'.isTrapped :=
  Proofs.type_safety_no_trap_lin_cov

/-! ## Layer 2 → Layer 1 — the single unified erasure bridge (`Proofs.Bridge`) -/

theorem bridge_erase_rtping {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat),
      1 ≤ bound → EnvBound σ bound →
      (∃ tys, ST[0]? = some (.active tys)) →
      RTyping ST bound (rtCtxP σ Γ) (erase t) (rtOfP σ a) :=
  Proofs.bridge_erase_rtping hp

theorem bridge_coverAll {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ S : Store, Proofs.CoverAll S (erase t) :=
  Proofs.bridge_coverAll hp

theorem bridge_contOcc {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ k : ContId, Proofs.contOcc k (erase t) = 0 :=
  Proofs.bridge_contOcc hp

theorem bridge_init_typed {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    Proofs.ConfigTypingLinCov (.running (erase e) [] Proofs.srcS [])
      (rtOfP (fun i => Fin.elim0 i) a) :=
  Proofs.bridge_init_typed hp

theorem source_type_safety_no_trap {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] Proofs.srcS []) st' ∧ st'.isTrapped :=
  Proofs.source_type_safety_no_trap hp

theorem source_no_dangled {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] Proofs.srcS []) st' ∧
      st' = .trapped .dangled :=
  Proofs.source_no_dangled hp

theorem source_no_reentered {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] Proofs.srcS []) st' ∧
      st' = .trapped .reentered :=
  Proofs.source_no_reentered hp

theorem source_no_leaked {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] Proofs.srcS []) st' ∧
      st' = .trapped .leaked :=
  Proofs.source_no_leaked hp

/-! ## Witnesses (`Proofs.Witnesses`) -/

/-! ### 1. Linear capability lifecycle -/

theorem lin_lifecycle_typed : Proofs.ConfigTypingLinCov Proofs.lcInit .unit :=
  Proofs.lc_init_typed

theorem lin_lifecycle_star : StepStar Proofs.lcInit Proofs.lcFinal :=
  Proofs.lc_star

theorem lin_lifecycle_final : Proofs.ConfigTypingLinCov Proofs.lcFinal .unit :=
  Proofs.lc_final_typed

theorem lin_lifecycle_no_trap :
    ¬ ∃ st', StepStar Proofs.lcInit st' ∧ st'.isTrapped :=
  Proofs.lc_no_trap

/-! ### 2. Mutable reference and fixed point -/

theorem ref_lifecycle_typed : Proofs.ConfigTypingLinCov Proofs.rfInit .unit :=
  Proofs.rf_init_typed

theorem ref_lifecycle_star : StepStar Proofs.rfInit Proofs.rfFinal :=
  Proofs.rf_star

theorem ref_lifecycle_no_trap :
    ¬ ∃ st', StepStar Proofs.rfInit st' ∧ st'.isTrapped :=
  Proofs.rf_no_trap

theorem fix_lifecycle_typed : Proofs.ConfigTypingLinCov Proofs.fixInit .unit :=
  Proofs.fix_init_typed

theorem fix_lifecycle_no_trap :
    ¬ ∃ st', StepStar Proofs.fixInit st' ∧ st'.isTrapped :=
  Proofs.fix_no_trap

/-! ### 3. Single-shot delimited continuation -/

theorem capture_chain_typed : Proofs.ConfigTypingLinCov Proofs.capInit .unit :=
  Proofs.cap_init_typed

theorem capture_chain_star : StepStar Proofs.capInit Proofs.capFinal :=
  Proofs.cap_star

theorem capture_cell_marked_used : (contMarkUsed Proofs.capK1 0)[0]? = some ⟨true, Proofs.ccSlice⟩ :=
  Proofs.cap_cell_used

theorem capture_chain_no_trap :
    ¬ ∃ st', StepStar Proofs.capInit st' ∧ st'.isTrapped :=
  Proofs.cap_no_trap

/-! ### 4. The unified Layer 2 fragment -/

theorem unified_program_typable :
    ∃ Ω : Usage 0 0, Typing Proofs.wEnv Ctx.empty Proofs.xProg (.unit : Ty 0 0) Ω :=
  Proofs.xProg_typing

theorem unified_program_in_fragment :
    BridgeFrag (Ctx.empty (tv := 0) (d := 0)) Proofs.xProg (.unit : Ty 0 0) :=
  Proofs.xProg_pfrag

theorem unified_program_init_typed :
    Proofs.ConfigTypingLinCov (.running (erase Proofs.xProg) [] Proofs.srcS []) (.unit : RTy) :=
  Proofs.xProg_init_typed

theorem unified_program_star :
    StepStar (.running (erase Proofs.xProg) [] Proofs.srcS []) Proofs.yFinal :=
  Proofs.xProg_star

theorem unified_program_final_typed : Proofs.ConfigTypingLinCov Proofs.yFinal (.unit : RTy) :=
  Proofs.xProg_final_typed

theorem unified_program_no_trap :
    ¬ ∃ st', StepStar (.running (erase Proofs.xProg) [] Proofs.srcS []) st' ∧ st'.isTrapped :=
  Proofs.xProg_no_trap

end Irinquia.Theorems
