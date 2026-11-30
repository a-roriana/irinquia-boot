/-
  Layer 1 configuration soundness with explicit linear-resource accounting.

  This module is the home of the `ConfigTypingLin`-based metatheory: the affine `LinFresh`
  invariant of `ConfigTyping` is replaced by store-typing coherence (`StoreLin`), absence of
  exclusive locks (`StoreUnlocked`), exact ownership accounting (`LinAccounting`) of the
  pending expression and stack obligations, the assignment-free branch-cover invariant
  (`CoverAll`) and the single-shot continuation table invariant (`ContTableOk`,
  `ContAccounting`), whose *statements* live in `LinearSpec.lean` and whose counting lemmas
  live in `Proofs.ContLinear`.

  The module proves progress (`progress_lin_cov`), single-step and multi-step preservation
  (`step_preservation_lin_cov`, `stepStar_preservation_lin_cov`) and the no-trap theorem
  (`type_safety_no_trap_lin_cov`) for `ConfigTypingLinCov`.  Representative inhabited runs
  are in `Proofs.Witnesses`, from the concrete programs of `WitnessSpec.lean`.
-/
import LinearSpec
import Proofs.Soundness
import Proofs.LinAccounting
import Proofs.StoreLinear
import Proofs.ObligFn
import Proofs.LevelUsage
import Proofs.ContLinear
import Proofs.RValOblig
import Proofs.Runtime

namespace Irinquia.Proofs

/-! ## 1. Base facts for the empty store -/

theorem linStoreLin_nil : StoreLin ([] : StoreTy) ([] : Store) := by
  refine ⟨rfl, ?_⟩
  intro j c tys a cells cell hst
  cases hst

theorem linStoreUnlocked_nil : StoreUnlocked ([] : Store) := by
  intro j c cells cell hs
  cases hs

theorem linFreshK_nil : FreshK ([] : List ContCell) where
  fresh := by
    intro k cell h
    simp at h

theorem linStoreOk_nil : StoreOk ([] : StoreTy) ([] : Store) := by
  refine ⟨rfl, ?_⟩
  intro j
  simp

theorem linActiveBelow_nil : ActiveBelow 0 ([] : StoreTy) := by
  intro j cells hj
  simp at hj

theorem linAccounting_empty : LinAccounting ([] : Store) ([] : List Loc) := by
  refine ⟨List.nodup_nil, ?_⟩
  intro l
  constructor
  · intro h
    obtain ⟨cells, cell, hs, _⟩ := h
    cases hs
  · intro h
    simp at h

/-- The closed `unit` program (a value expression). -/
def unitProg : EExpr 0 := ETerm.val (ETerm.unit : EVal 0)

theorem linExprObligs_unit : exprObligs ([] : Store) unitProg = [] := rfl

theorem linStackObligs_nil : stackObligs ([] : Store) ([] : List Frame) = [] := rfl

/-- The closed `unit` program is well accounted in the empty configuration. -/
theorem configTypingLin_unit :
    ConfigTypingLin (.running unitProg [] ([] : Store) []) .unit :=
  ConfigTypingLin.mk (ST := ([] : StoreTy)) (bound := 0) (a := .unit) (b := .unit)
    (Nat.zero_le 0) linActiveBelow_nil linStoreOk_nil
    linStoreLin_nil linStoreUnlocked_nil
    (RTyping.rVal (ST := ([] : StoreTy)) (bound := 0) (Γ := RCtx.empty)
      (v := (ETerm.unit : EVal 0)) (a := .unit) RTyping.rUnit)
    (StackTyping.sNil (ST := ([] : StoreTy)) (bound := 0) (a := .unit))
    (by rw [linExprObligs_unit, linStackObligs_nil]; exact linAccounting_empty)


/-! ## 2. Progress for the dynamically accounted configuration typing -/

theorem liftOblig_congr {n : Nat} {σ1 σ2 : Fin n → List Loc}
    (h : ∀ y, σ1 y = σ2 y) : ∀ y, liftOblig σ1 y = liftOblig σ2 y := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact h k

theorem liftOblig_congr2 {n : Nat} {σ1 σ2 : Fin n → List Loc}
    (h : ∀ y, σ1 y = σ2 y) : ∀ y, liftOblig (liftOblig σ1) y = liftOblig (liftOblig σ2) y :=
  liftOblig_congr (liftOblig_congr h)

theorem termObligsσ_congr {S : Store} {n : Nat} :
    ∀ {s : TermSort} (t : ETerm s n) {σ1 σ2 : Fin n → List Loc},
      (∀ y, σ1 y = σ2 y) → termObligsσ S σ1 t = termObligsσ S σ2 t
  | _, .var y, _, _, h => h y
  | _, .unit, _, _, _ => rfl
  | _, .loc _, _, _, _ => rfl
  | _, .lam e, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr e (liftOblig_congr h)]
  | _, .recLam _, _, _, _ => rfl
  | _, .capture, _, _, _ => rfl
  | _, .pair v1 v2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v1 h, termObligsσ_congr v2 h]
  | _, .inl v, σ1, σ2, h => termObligsσ_congr v h
  | _, .inr v, σ1, σ2, h => termObligsσ_congr v h
  | _, .roll v, σ1, σ2, h => termObligsσ_congr v h
  | _, .algPass, _, _, _ => rfl
  | _, .algAct, _, _, _ => rfl
  | _, .contP _, _, _, _ => rfl
  | _, .contD _, _, _, _ => rfl
  | _, .val v, σ1, σ2, h => termObligsσ_congr v h
  | _, .app v1 v2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v1 h, termObligsσ_congr v2 h]
  | _, .letReg e1 e2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr e1 h,
        termObligsσ_congr e2 (liftOblig_congr h)]
  | _, .split v e, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v h,
        termObligsσ_congr e (liftOblig_congr2 h)]
  | _, .case v e1 e2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v h,
        termObligsσ_congr e1 (liftOblig_congr h),
        termObligsσ_congr e2 (liftOblig_congr h)]
  | _, .unroll v e, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v h,
        termObligsσ_congr e (liftOblig_congr h)]
  | _, .fix v, σ1, σ2, h => termObligsσ_congr v h
  | _, .absurd v, σ1, σ2, h => termObligsσ_congr v h
  | _, .borReg x e, σ1, σ2, h => by
      simp only [termObligsσ, h x, termObligsσ_congr e (liftOblig_congr h)]
  | _, .refNew _ v, σ1, σ2, h => termObligsσ_congr v h
  | _, .get v, σ1, σ2, h => termObligsσ_congr v h
  | _, .replace v1 v2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v1 h, termObligsσ_congr v2 h]
  | _, .projRef _ v, σ1, σ2, h => termObligsσ_congr v h
  | _, .withAlgPass v e, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v h,
        termObligsσ_congr e (liftOblig_congr h)]
  | _, .withAlgAct v e2, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr v h,
        termObligsσ_congr e2 (liftOblig_congr h)]
  | _, .resume vK _ v, σ1, σ2, h => by
      simp only [termObligsσ, termObligsσ_congr vK h, termObligsσ_congr v h]
  | _, .allocLin _, _, _, _ => rfl
  | _, .consumeLin v, σ1, σ2, h => termObligsσ_congr v h

theorem liftOblig_empty {n : Nat} (y : Fin (n + 1)) :
    liftOblig (fun _ : Fin n => ([] : List Loc)) y = ([] : List Loc) := by
  cases y using Fin.cases with
  | zero => rfl
  | succ k => rfl

theorem liftOblig_empty2 {n : Nat} (y : Fin (n + 2)) :
    liftOblig (liftOblig (fun _ : Fin n => ([] : List Loc))) y = [] := by
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact liftOblig_empty k

theorem exprObligs_letReg {S : Store} {n : Nat} (e1 : EExpr n) (e2 : EExpr (n + 1)) :
    exprObligs S (.letReg e1 e2) = exprObligs S e1 ++ exprObligs S e2 := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e2 (fun y => liftOblig_empty y)

/-- A closed capability value of type `.linRes r` is a location. -/
theorem rtyping_empty_linRes_inv {ST : StoreTy} {bound : Nat} {v : EVal 0} {r : Nat}
    (h : RTyping ST bound RCtx.empty v (.linRes r)) : ∃ l, v = .loc l := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rLinLoc hlt hst hcell => exact ⟨_, rfl⟩
  | rRecLam _ _ hrec _ _ => simp [RTy.recOk] at hrec

/-- Resuming a handle always takes a step: a fresh cell splices its slice and marks the cell
    used, an already-used cell traps `.reentered`, and a handle that names no cell traps
    `.dangled`.  No invariant is needed, only the table lookup. -/
theorem resume_steps (K : List ContCell) (k : ContId) (beta : ActionId) (v : EVal 0)
    (F : List Frame) (S : Store) :
    ∃ st', Step (.running (.resume (.contD k) beta v) F S K) st' := by
  cases hk : K[k]? with
  | none => exact ⟨_, Step.resumeDangled hk⟩
  | some cell =>
      cases hu : cell.used
      · exact ⟨_, Step.resumeContD hk hu⟩
      · exact ⟨_, Step.resumeReentered hk hu⟩

theorem progress_lin_core {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
    {ST : StoreTy} {bound : Nat} {a b : RTy}
    (_hle : bound ≤ ST.length) (_hact : ActiveBelow bound ST) (hstore : StoreOk ST S)
    (_hsl : StoreLin ST S) (_hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty e a) (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S e ++ stackObligs S F)) :
    (MachineState.running e F S K).isFinal ∨ ∃ st', Step (.running e F S K) st' := by
    cases e with
    | val v =>
        cases F with
        | nil => exact Or.inl trivial
        | cons f F' =>
            cases f with
            | letCont e2 => exact Or.inr ⟨_, Step.letBind⟩
            | letMark i =>
                cases hlk : S[i]? with
                | some r =>
                    cases r with
                    | active cells =>
                        cases hany : hasUnconsumedLinR cells with
                        | true => exact Or.inr ⟨_, Step.letExitLeaked hlk hany⟩
                        | false =>
                            exact Or.inr ⟨_, Step.letExit fun cells' h' => by
                              rw [hlk] at h'
                              simp at h'
                              subst h'
                              exact hany⟩
                    | freed =>
                        exact Or.inr ⟨_, Step.letExit fun cells' h' => by
                          rw [hlk] at h'; simp at h'⟩
                | none =>
                    exact Or.inr ⟨_, Step.letExit fun cells' h' => by
                      rw [hlk] at h'; simp at h'⟩
            | prompt p =>
                cases hlk : S[p]? with
                | some r =>
                    cases r with
                    | active cells =>
                        cases hany : hasUnconsumedLinR cells with
                        | true => exact Or.inr ⟨_, Step.promptReturnLeaked hlk hany⟩
                        | false =>
                            exact Or.inr ⟨_, Step.promptReturn fun cells' h' => by
                              rw [hlk] at h'
                              simp at h'
                              subst h'
                              exact hany⟩
                    | freed =>
                        exact Or.inr ⟨_, Step.promptReturn fun cells' h' => by
                          rw [hlk] at h'; simp at h'⟩
                | none =>
                    exact Or.inr ⟨_, Step.promptReturn fun cells' h' => by
                      rw [hlk] at h'; simp at h'⟩
    | app v1 v2 =>
        cases hrt with
        | rApp hfun _ =>
            rcases rtyping_empty_lam hfun with ⟨body, rfl⟩ | ⟨e, rfl⟩
            · exact Or.inr ⟨_, Step.appBeta⟩
            · exact Or.inr ⟨_, Step.appRecBeta⟩
    | letReg e1 e2 => exact Or.inr ⟨_, Step.letPush⟩
    | split v e =>
        cases hrt with
        | rSplit hv _ =>
            obtain ⟨v1, v2, rfl⟩ := rtyping_empty_pair hv
            exact Or.inr ⟨_, Step.splitPair⟩
    | case v e1 e2 =>
        cases hrt with
        | rCase hv _ _ =>
            rcases rtyping_empty_sum hv with ⟨w, rfl⟩ | ⟨w, rfl⟩
            · exact Or.inr ⟨_, Step.caseInl⟩
            · exact Or.inr ⟨_, Step.caseInr⟩
    | unroll v e =>
        cases hrt with
        | rUnroll hv _ _ =>
            obtain ⟨w, rfl⟩ := rtyping_empty_roll hv
            exact Or.inr ⟨_, Step.unrollRoll⟩
    | fix v =>
        cases hrt with
        | rFix _ hv =>
            rcases rtyping_empty_lam hv with ⟨body, rfl⟩ | ⟨e, rfl⟩
            · exact Or.inr ⟨_, Step.fixBeta⟩
            · exact Or.inr ⟨_, Step.fixRecBeta⟩
    | absurd v =>
        cases hrt with
        | rAbsurd hv _ => exact (rtyping_empty_bot hv).elim
    | borReg x e =>
        cases hrt with
        | rBorReg hx _ _ => exact absurd hx rctx_empty_ne
    | refNew v =>
        cases hrt with
        | rRefNew hrlt hst _ _ _ =>
            obtain ⟨cells, hs, -⟩ := storeOk_store_active hstore hst
            exact Or.inr ⟨_, Step.refNewOk hs⟩
    | get v =>
        cases hrt with
        | rGet hv =>
            obtain ⟨l, rfl⟩ := rtyping_empty_loc hv
            cases hlk : storeLookup S l with
            | ok w => exact Or.inr ⟨_, Step.getOk hlk⟩
            | freed => exact Or.inr ⟨_, Step.getDangled (Or.inl hlk)⟩
            | oob => exact Or.inr ⟨_, Step.getDangled (Or.inr hlk)⟩
    | replace v1 v2 =>
        cases hrt with
        | rReplace hv1 _ =>
            obtain ⟨l, rfl⟩ := rtyping_empty_loc hv1
            cases hlk : storeLookup S l with
            | ok w => exact Or.inr ⟨_, Step.replaceOk hlk⟩
            | freed => exact Or.inr ⟨_, Step.replaceDangled (Or.inl hlk)⟩
            | oob => exact Or.inr ⟨_, Step.replaceDangled (Or.inr hlk)⟩
    | projRef fst v =>
        cases hrt with
        | rProjRefFst hv =>
            obtain ⟨l, cells, rfl, hlt, hst, hcell, hlin, _⟩ := rtyping_empty_loc_inv hv
            cases hlk : storeLookup S l with
            | ok w =>
                obtain ⟨w1, w2, hw⟩ := rtyping_empty_pair
                  (storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hlin) w hlk)
                subst hw
                exact Or.inr ⟨_, Step.projRefFst hlk⟩
            | freed =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlk
                cases hlk
            | oob =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlk
                cases hlk
        | rProjRefSnd hv =>
            obtain ⟨l, cells, rfl, hlt, hst, hcell, hlin, _⟩ := rtyping_empty_loc_inv hv
            cases hlk : storeLookup S l with
            | ok w =>
                obtain ⟨w1, w2, hw⟩ := rtyping_empty_pair
                  (storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hlin) w hlk)
                subst hw
                exact Or.inr ⟨_, Step.projRefSnd hlk⟩
            | freed =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlk
                cases hlk
            | oob =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlk
                cases hlk
    | withAlgPass vAlg e => exact Or.inr ⟨_, Step.withAlgPassEnter⟩
    | withAlgAct vAlg e =>
        cases hrt with
        | rWithAlgAct _ hv _ _ =>
            have hag : vAlg = .algAct := rtyping_empty_algAct hv
            subst hag
            exact Or.inr ⟨_, Step.withAlgActEnter⟩
    | resume vK beta v =>
        cases hrt with
        | rResume hvK _ =>
            rw [rtyping_empty_contD hvK]
            exact Or.inr (resume_steps K _ beta v F S)
    | capture =>
        cases hrt
    | allocLin r =>
        cases hrt with
        | rAllocLin hlt hst =>
            obtain ⟨cells, hs, -⟩ := storeOk_store_active hstore hst
            exact Or.inr ⟨_, Step.allocLinOk hs⟩
    | consumeLin v =>
        cases hrt with
        | rConsumeLin hv =>
            obtain ⟨l, rfl⟩ := rtyping_empty_linRes_inv hv
            cases hv with
            | rLinLoc hlt hst hcell =>
                obtain ⟨cells, hs, hlen⟩ := storeOk_store_active hstore hst
                cases hc : cells[l.cellId]? with
                | none =>
                    exact Or.inr ⟨_, Step.consumeLinDangled (Or.inr (Or.inr ⟨cells, hs, hc⟩))⟩
                | some c =>
                    have hlk : c.locked = false := _hsu l.regId l.cellId cells c hs hc
                    cases hcn : c.consumed with
                    | false => exact Or.inr ⟨_, Step.consumeLinOk hs hc hcn hlk⟩
                    | true => exact Or.inr ⟨_, Step.consumeLinConsumed hs hc hlk hcn⟩

/-! ## 8. Multi-step preservation and type safety -/

theorem progress_lin {st : MachineState} {b : RTy} :
    ConfigTypingLin st b → st.isFinal ∨ ∃ st', Step st st' := by
  intro hc
  cases hc with
  | mk hle hact hstore hsl hsu hrt hstack hacc =>
    exact progress_lin_core hle hact hstore hsl hsu hrt hstack hacc


/-! ## 3. Obligation-shape identities for the step replay -/

theorem stackObligs_letCont {S : Store} {e : EExpr 1} {F : List Frame} :
    stackObligs S (.letCont e :: F) = exprObligs S e ++ stackObligs S F := rfl

theorem stackObligs_letMark {S : Store} {i : Nat} {F : List Frame} :
    stackObligs S (.letMark i :: F) = stackObligs S F := rfl

theorem stackObligs_prompt {S : Store} {p : Nat} {F : List Frame} :
    stackObligs S (.prompt p :: F) = stackObligs S F := rfl

theorem exprObligs_val {S : Store} {v : EVal n} :
    exprObligs S (ETerm.val v) = valObligs S v := rfl

theorem termObligsσ_empty_eq {S : Store} {n : Nat} {s : TermSort} (t : ETerm s n) :
    termObligsσ S (fun _ : Fin n => ([] : List Loc)) t =
      termObligsσ S (fun _ : Fin n => ([] : List Loc)) t := rfl

theorem exprObligs_app {S : Store} {v1 v2 : EVal n} :
    exprObligs S (ETerm.app v1 v2) = valObligs S v1 ++ valObligs S v2 := rfl

theorem exprObligs_split {S : Store} {n : Nat} (v : EVal n) (e : EExpr (n + 2)) :
    exprObligs S (.split v e) = valObligs S v ++ exprObligs S e := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e (fun y => liftOblig_empty2 y)

theorem exprObligs_case {S : Store} {n : Nat} (v : EVal n) (e1 e2 : EExpr (n + 1)) :
    exprObligs S (.case v e1 e2) = valObligs S v ++ exprObligs S e1 ++ exprObligs S e2 := by
  simp only [exprObligs, termObligsσ]
  congr 1
  congr 1
  · exact termObligsσ_congr e1 (fun y => liftOblig_empty y)
  · exact termObligsσ_congr e2 (fun y => liftOblig_empty y)

theorem exprObligs_unroll {S : Store} {n : Nat} (v : EVal n) (e : EExpr (n + 1)) :
    exprObligs S (.unroll v e) = valObligs S v ++ exprObligs S e := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e (fun y => liftOblig_empty y)

theorem exprObligs_withAlgPass {S : Store} {n : Nat} (v : EVal n) (e : EExpr (n + 1)) :
    exprObligs S (.withAlgPass v e) = valObligs S v ++ exprObligs S e := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e (fun y => liftOblig_empty y)

theorem exprObligs_borReg {S : Store} {n : Nat} (x : Fin n) (e : EExpr (n + 1)) :
    exprObligs S (.borReg x e) = exprObligs S e := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e (fun y => liftOblig_empty y)

theorem exprObligs_resume {S : Store} {n : Nat} (vK : EVal n) (k : Nat) (v : EVal n) :
    exprObligs S (ETerm.resume vK k v) = valObligs S vK ++ valObligs S v := rfl

theorem exprObligs_replace {S : Store} {n : Nat} (v1 v2 : EVal n) :
    exprObligs S (ETerm.replace v1 v2) = valObligs S v1 ++ valObligs S v2 := rfl


/-! ## 4. Droppable values own no linear obligation (runtime typing version) -/

theorem valObligs_pair {S : Store} {n : Nat} (v1 v2 : EVal n) :
    valObligs S (.pair v1 v2) = valObligs S v1 ++ valObligs S v2 := rfl

theorem valObligs_inl {S : Store} {n : Nat} (v : EVal n) :
    valObligs S (.inl v) = valObligs S v := rfl

theorem valObligs_inr {S : Store} {n : Nat} (v : EVal n) :
    valObligs S (.inr v) = valObligs S v := rfl

theorem valObligs_roll {S : Store} {n : Nat} (v : EVal n) :
    valObligs S (.roll v) = valObligs S v := rfl

/-- A closure owns exactly the obligations of its body: the bound variable is lifted to
    `[]`, so only the body's live locations survive. -/
theorem valObligs_lam {S : Store} {n : Nat} (e : EExpr (n + 1)) :
    valObligs S (.lam e) = exprObligs S e :=
  termObligsσ_congr e (fun y => liftOblig_empty y)

/-- A recursive-closure value owns no linear obligation: its body is unevaluated code and the
    recursion variable carries nothing. -/
theorem valObligs_recLam {S : Store} {n : Nat} (e : EExpr (n + 1)) :
    valObligs S (.recLam e) = ([] : List Loc) := rfl

/-- A closure whose arrow type is droppable is typed at region bound `0` (a non-zero bound
    makes the arrow modality linear), and `termObligs_lt` then places every obligation of
    its body in a region below `0`, i.e. nowhere: it owns nothing. -/
theorem valObligs_lam_nil {ST : StoreTy} {S : Store} {r n : Nat} {Γ : RCtx n}
    {a b : RTy} {e : EExpr (n + 1)}
    (hbody : RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ)) e b)
    (hl0 : (RTy.arrow r a b).modality.lower = .l0) : valObligs S (.lam e) = [] := by
  cases r with
  | zero =>
      rw [valObligs_lam]
      cases hexpr : exprObligs S e with
      | nil => rfl
      | cons x xs =>
          have hmem : x ∈ exprObligs S e := by rw [hexpr]; exact List.mem_cons_self ..
          have hres := termObligs_lt (sizeOf e) rfl (Nat.zero_le ST.length) hbody x hmem
          exact absurd hres.1 (Nat.not_lt_zero _)
  | succ r' =>
      exact absurd hl0 (by simp [RTy.modality, Modality.lin])

/-- A value typed at a droppable (`l0`) type owns no linear obligation. -/
theorem valObligs_nil_of_l0 {ST : StoreTy} {S : Store} (hok : StoreOk ST S)
    (hlin : StoreLin ST S) :
    ∀ (m : Nat) {bound n : Nat} {Γ : RCtx n} {a : RTy} (v : EVal n),
      sizeOf v = m → RTyping ST bound Γ v a → a.modality.lower = .l0 → valObligs S v = [] := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro bound n Γ a v hm h hl0
    cases v with
    | var x =>
        cases h with
        | rVar hx hwf => rfl
    | unit =>
        cases h with
        | rUnit => rfl
    | loc l =>
        cases h with
        | rLoc hlt hst hc hnl hwf =>
            obtain ⟨cells, hs, hlen⟩ := storeOk_store_active hok hst
            have hlt2 : l.cellId < cells.length := by
              rw [hlen]
              exact list_getElem?_some_lt hc
            exact locOblig_eq_nil_of_not_linRes hlin hst hc (isLinRes_false_of_l0 hnl) hs (List.getElem?_eq_getElem hlt2)
        | rLinLoc hlt hst hc =>
            simp [RTy.modality, Modality.lin] at hl0
    | lam e =>
        cases h with
        | rLam hle ha hb hbody hokb => exact valObligs_lam_nil hbody hl0
    | pair v1 v2 =>
        cases h with
        | rPair hv1 hv2 =>
            obtain ⟨h1, h2⟩ := rty_modality_prod_l0 hl0
            simp only [valObligs_pair,
              ih (sizeOf v1) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v1 rfl hv1 h1,
              ih (sizeOf v2) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v2 rfl hv2 h2,
              List.append_nil]
    | inl v =>
        cases h with
        | rInl hv hwf =>
            exact ih (sizeOf v) (by rw [ETerm.inl.sizeOf_spec] at hm; omega)
              v rfl hv (rty_modality_sum_l0 hl0).1
    | inr v =>
        cases h with
        | rInr hv hwf =>
            exact ih (sizeOf v) (by rw [ETerm.inr.sizeOf_spec] at hm; omega)
              v rfl hv (rty_modality_sum_l0 hl0).2
    | roll v =>
        cases h with
        | rRoll hv =>
            rw [valObligs_roll]
            exact ih (sizeOf v) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) v rfl hv hl0
    | algPass =>
        cases h with
        | rAlgPass hwf => rfl
    | algAct =>
        cases h with
        | rAlgAct hwf => rfl
    | contP p =>
        cases h with
        | rContP hp => rfl
    | contD k =>
        cases h with
        | rContD hwf => rfl
    | recLam e =>
        cases h with
        | rRecLam hwf hwa hrec hbody hok => rfl


/-! ## 5. Substitution combinators for the step replay -/

/-- Point update with an empty list is a no-op at an empty slot. -/
theorem oblUpd_nil_eq {n : Nat} (σ : Fin n → List Loc) (x : Fin n) (hx : σ x = []) :
    oblUpd σ x [] = σ := by
  funext y
  by_cases hb : (y.val == x.val) = true
  · have hyx : y = x := Fin.ext (Nat.beq_eq.mp hb)
    rw [hyx, oblUpd_self, hx]
  · have hbf : (y.val == x.val) = false := by
      cases h : (y.val == x.val) <;> simp_all
    rw [oblUpd_other σ x y [] hbf]

theorem oblUpd_zero_one_zero {S : Store} (v1 : EVal 0) :
    oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) ⟨0, by decide⟩ = [] :=
  inner_zero S v1

/-- Substituting a value with no linear obligations leaves the obligations unchanged. -/
theorem exprObligs_subst0_of_valObligs_nil {S : Store} (v : EVal 0) (e : EExpr 1)
    (hv : valObligs S v = []) :
    exprObligs S (subst0 v e) = exprObligs S e := by
  have hsub : exprObligs S (subst0 v e) =
      termObligsσ S (oblUpd (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v)) e := by
    unfold subst0
    simp only [exprObligs]
    rw [termObligsσ_subETerm]
    exact congrArg (fun s => termObligsσ S s e) (subst0_assign (S := S) v)
  have hnoop : oblUpd (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v)
      = (fun _ : Fin 1 => []) := by
    rw [hv]
    exact oblUpd_nil_eq (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ rfl
  rw [hsub, hnoop]
  rfl

/-- Substitution combinator: one binder's worth of runtime typing plus `BinderOK`
    permutes the body's obligations into the value's obligations. -/
theorem lin_subst0_perm {ST : StoreTy} {S : Store} {bound : Nat} {a : RTy}
    (hok : StoreOk ST S) (hlin : StoreLin ST S) (v : EVal 0) (e : EExpr 1)
    (hv : RTyping ST bound RCtx.empty v a) (hbind : BinderOK a e) :
    List.Perm (exprObligs S (subst0 v e)) (valObligs S v ++ exprObligs S e) := by
  rcases hbind with hl0 | hl1
  · have hv0 : valObligs S v = [] := valObligs_nil_of_l0 hok hlin (sizeOf v) v rfl hv hl0
    rw [exprObligs_subst0_of_valObligs_nil v e hv0, hv0]
    exact List.Perm.refl _
  · exact exprObligs_subst0_perm v e hl1

/-- Both values own nothing: the double substitution leaves obligations unchanged. -/
theorem exprObligs_subst00_of_valObligs_nil {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (hv1 : valObligs S v1 = []) (hv2 : valObligs S v2 = []) :
    exprObligs S (subst00 v1 v2 e) = exprObligs S e := by
  have hsub := exprObligs_subst00_hsub (S := S) v1 v2 e
  have hnoop : subst00Assign (S := S) v1 v2 = (fun _ : Fin 2 => []) := by
    simp only [subst00Assign, hv1, hv2]
    rw [oblUpd_nil_eq (fun _ : Fin 2 => []) ⟨1, by decide⟩ rfl]
    exact oblUpd_nil_eq (fun _ : Fin 2 => []) ⟨0, by decide⟩ rfl
  rw [hsub, hnoop]
  rfl

/-- Substitution combinator for the pair splitter: `BinderOK2` plus the typing of both
    values permutes the body's obligations into both values' obligations. -/
theorem exprObligs_subst00_perm_v1' {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1 : usesLevel 2 e 0 = 1) (hv2 : valObligs S v2 = []) :
    List.Perm (exprObligs S (subst00 v1 v2 e)) (valObligs S v1 ++ exprObligs S e) := by
  have hsub := exprObligs_subst00_hsub (S := S) v1 v2 e
  have hb1 : oblCount e ⟨1, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h1
  have hnoop : subst00Assign (S := S) v1 v2 =
      oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) := by
    simp only [subst00Assign, hv2]
    exact oblUpd_nil_eq _ _ (inner_zero S v1)
  have hperm := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) rfl hb1
  rw [hsub, hnoop]
  exact hperm

theorem exprObligs_subst00_perm_v2' {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h2 : usesLevel 2 e 1 = 1) (hv1 : valObligs S v1 = []) :
    List.Perm (exprObligs S (subst00 v1 v2 e)) (valObligs S v2 ++ exprObligs S e) := by
  have hsub := exprObligs_subst00_hsub (S := S) v1 v2 e
  have hb2 : oblCount e ⟨0, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h2
  have hnoop : subst00Assign (S := S) v1 v2 =
      oblUpd (fun _ : Fin 2 => []) ⟨0, by decide⟩ (valObligs S v2) := by
    simp only [subst00Assign, hv1]
    rw [oblUpd_nil_eq (fun _ : Fin 2 => []) ⟨1, by decide⟩ rfl]
  have hperm := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨0, by decide⟩ (valObligs S v2) rfl hb2
  rw [hsub, hnoop]
  exact hperm

theorem lin_subst00_perm {ST : StoreTy} {S : Store} {bound : Nat} {a1 a2 : RTy}
    (hok : StoreOk ST S) (hlin : StoreLin ST S) (v1 v2 : EVal 0) (e : EExpr 2)
    (hv1 : RTyping ST bound RCtx.empty v1 a1) (hv2 : RTyping ST bound RCtx.empty v2 a2)
    (hbind : BinderOK2 a1 a2 e) :
    List.Perm (exprObligs S (subst00 v1 v2 e))
      (valObligs S v1 ++ valObligs S v2 ++ exprObligs S e) := by
  obtain ⟨hb1, hb2⟩ := hbind
  rcases hb1 with hl1 | hl1
  · rcases hb2 with hl2 | hl2
    · have hv1e : valObligs S v1 = [] := valObligs_nil_of_l0 hok hlin (sizeOf v1) v1 rfl hv1 hl1
      have hv2e : valObligs S v2 = [] := valObligs_nil_of_l0 hok hlin (sizeOf v2) v2 rfl hv2 hl2
      rw [exprObligs_subst00_of_valObligs_nil v1 v2 e hv1e hv2e, hv1e, hv2e]
      exact List.Perm.refl _
    · have hv1e : valObligs S v1 = [] := valObligs_nil_of_l0 hok hlin (sizeOf v1) v1 rfl hv1 hl1
      rw [hv1e, List.nil_append]
      exact exprObligs_subst00_perm_v2' v1 v2 e hl2 hv1e
  · rcases hb2 with hl2 | hl2
    · have hv2e : valObligs S v2 = [] := valObligs_nil_of_l0 hok hlin (sizeOf v2) v2 rfl hv2 hl2
      rw [hv2e, List.append_nil]
      exact exprObligs_subst00_perm_v1' v1 v2 e hl1 hv2e
    · exact exprObligs_subst00_perm v1 v2 e hl1 hl2


/-! ## 6. Region exit leaves the accounting clean -/

theorem valObligs_oblig_lt {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : RCtx n}
    {v : EVal n} {a : RTy} {S : Store} (h : RTyping ST bound Γ v a)
    (hble : bound ≤ ST.length) :
    ∀ l ∈ valObligs S v, l.regId < bound :=
  rtyping_oblig_lt h hble

/-- Exiting region `i` (with `bound ≤ i`) removes no obligation because every pending
    obligation lives in a region below `bound`. -/
theorem lin_region_exit_clean {ST : StoreTy} {S : Store} {bound i : Nat} {v : EVal 0}
    {F : List Frame} {a b : RTy}
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F))
    (hv : RTyping ST bound RCtx.empty v a) (hstk : StackTyping ST bound F a b)
    (hble : bound ≤ ST.length) (hle : bound ≤ i) :
    LinAccounting (storeFree S i) (valObligs S v ++ stackObligs S F) := by
  refine linAccounting_free hacc (fun l hl => ?_)
  rw [List.mem_append] at hl
  rcases hl with hl | hl
  · have hlt := valObligs_oblig_lt hv hble l hl
    omega
  · have hlt := stackTyping_oblig_lt hstk hble l hl
    omega


/-! ## 7. Store-extension invariance for closed obligations -/

theorem exprObligs_append_region {S : Store} {n : Nat} (e : EExpr n) :
    exprObligs (S ++ [RegionState.active []]) e = exprObligs S e :=
  termObligsσ_append_region S (fun _ => []) e

theorem valObligs_append_region {S : Store} {n : Nat} (v : EVal n) :
    valObligs (S ++ [RegionState.active []]) v = valObligs S v :=
  termObligsσ_append_region S (fun _ => []) v

theorem linAccounting_append_region_iff {S : Store} {O : List Loc}
    (h : LinAccounting S O) : LinAccounting (S ++ [RegionState.active []]) O :=
  linAccounting_append_region h


/-! ## 8. Single-step rebuilds for the store-changing transitions -/

theorem step_letBind_lin {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {e2 : EExpr 1}
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.letCont e2 :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ (exprObligs S e2 ++ stackObligs S F))) :
    ConfigTypingLin
      (.running (subst0 v e2) (.letMark S.length :: F) (S ++ [RegionState.active []]) K) b := by
  cases hstack with
  | sLetCont hwfa hwfb hbody hok htail =>
      rename_i b1c
      have hstlen : S.length = ST.length := storeOk_length hstore
      have hagree : StoreAgreeBelow bound ST (ST ++ [RegTy.active []]) :=
        fun j hj => (List.getElem?_append_left (l₂ := [RegTy.active []])
          (i := j) (by omega)).symm
      have hfreed : FreedRange bound S.length (ST ++ [RegTy.active []]) := by
        intro j cells hlo hhi hcontra
        rw [List.getElem?_append_left (l₂ := [RegTy.active []]) (i := j) (by omega)] at hcontra
        exact freedRange_of_activeBelow hact j cells hlo (by omega) hcontra
      have hperm : List.Perm (exprObligs S (subst0 v e2) ++ stackObligs S F)
          (valObligs S v ++ (exprObligs S e2 ++ stackObligs S F)) :=
        (perm_append_congr (lin_subst0_perm hstore hsl v e2 hv hok) (List.Perm.refl _)).trans
          (List.Perm.of_eq (List.append_assoc (valObligs S v) (exprObligs S e2)
            (stackObligs S F)))
      have haccS : LinAccounting S (exprObligs S (subst0 v e2) ++ stackObligs S F) :=
        linAccounting_perm hacc hperm.symm
      refine ConfigTypingLin.mk (ST := ST ++ [RegTy.active []]) (bound := S.length + 1)
        (a := b1c) (b := b) ?_ ?_ ?_ (storeLin_append_region hsl)
        (storeUnlocked_append_region hsu) ?_ ?_ ?_
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [hstlen]
        exact activeBelow_append_active hact hle
      · exact storeOk_append_active hstore
      · exact rtyping_subst0 (Γ := RCtx.extend a RCtx.empty)
          (rtyping_weaken_bound (rtyping_agree_below hagree hbody) (by omega))
          (rctx_extend_zero (a := a))
          (rtyping_weaken_bound (rtyping_agree_below hagree hv) (by omega))
      · exact StackTyping.sLetMark (outerBound := bound) (i := S.length)
          (by omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          hfreed hwfb (stackTyping_agree_below hagree htail)
      · rw [stackObligs_letMark (S := S ++ [RegionState.active []]) (i := S.length),
          stackObligs_append_region (S := S) F, exprObligs_append_region (S := S) (subst0 v e2)]
        exact linAccounting_append_region haccS


theorem valObligs_storeFree {S : Store} {i : Nat} {n : Nat} (v : EVal n) :
    valObligs (storeFree S i) v = (valObligs S v).filter (fun l => decide (l.regId ≠ i)) := by
  unfold valObligs
  exact termObligsσ_storeFree (fun _ => ([] : List Loc)) v

/-- The accounting shape after a region exit: filtering distributes over the concatenation. -/
theorem linAccounting_free_append {S : Store} {O1 O2 : List Loc} {i : Nat}
    (h : LinAccounting S (O1 ++ O2)) :
    LinAccounting (storeFree S i)
      ((O1.filter (fun l => decide (l.regId ≠ i))) ++
        (O2.filter (fun l => decide (l.regId ≠ i)))) := by
  have h1 : LinAccounting (storeFree S i)
      ((O1 ++ O2).filter (fun l => decide (l.regId ≠ i))) :=
    linAccounting_filter_free h i
  rwa [List.filter_append] at h1

theorem step_letExit_lin {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {i : Nat}
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.letMark i :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F)) :
    ConfigTypingLin (.running (.val v) F (storeFree S i) K) b := by
  cases hstack with
  | sLetMark hob hilt hfr hAwf htail =>
      rename_i bnd
      have hagree : StoreAgreeBelow bnd ST (storeTyFree ST i) :=
        fun j hj => (storeTyFree_getElem?_ne (by omega)).symm
      have hacc' : LinAccounting (storeFree S i)
          (valObligs (storeFree S i) v ++ stackObligs (storeFree S i) F) := by
        rw [valObligs_storeFree, stackObligs_storeFree]
        exact linAccounting_free_append hacc
      refine ConfigTypingLin.mk (ST := storeTyFree ST i) (bound := bnd)
        (a := a) (b := b) ?_ ?_ (storeOk_free hstore hilt hact) (storeLin_free hsl i)
        (storeUnlocked_free hsu i) ?_ ?_ hacc'
      · simp only [storeTyFree_length]; omega
      · exact activeBelow_free_cut hact hfr
      · exact rtyping_agree_below hagree
          (RTyping.rVal (rtyping_val_strengthen hv (by omega) hAwf rfl))
      · exact stackTyping_agree_below hagree htail

theorem step_promptReturn_lin {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {p : Nat}
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.prompt p :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F)) :
    ConfigTypingLin (.running (.val v) F (storeFree S p) K) b := by
  cases hstack with
  | sPrompt hob hplt hfr hAwf htail =>
      rename_i bnd
      have hagree : StoreAgreeBelow bnd ST (storeTyFree ST p) :=
        fun j hj => (storeTyFree_getElem?_ne (by omega)).symm
      have hacc' : LinAccounting (storeFree S p)
          (valObligs (storeFree S p) v ++ stackObligs (storeFree S p) F) := by
        rw [valObligs_storeFree, stackObligs_storeFree]
        exact linAccounting_free_append hacc
      refine ConfigTypingLin.mk (ST := storeTyFree ST p) (bound := bnd)
        (a := a) (b := b) ?_ ?_ (storeOk_free hstore hplt hact) (storeLin_free hsl p)
        (storeUnlocked_free hsu p) ?_ ?_ hacc'
      · simp only [storeTyFree_length]; omega
      · exact activeBelow_free_cut hact hfr
      · exact rtyping_agree_below hagree
          (RTyping.rVal (rtyping_val_strengthen hv (by omega) hAwf rfl))
      · exact stackTyping_agree_below hagree htail


/-- A store update preserves ownership accounting (it changes no cell's modality or flag). -/
theorem linAccounting_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {O : List Loc}
    (h : LinAccounting S O) : LinAccounting (storeUpdate S l v) O := by
  refine ⟨h.1, fun l' => ?_⟩
  have hstep : IsUnconsumedLinR (storeUpdate S l v) l' ↔ IsUnconsumedLinR S l' := by
    rw [← locLin_iff, ← locLin_iff, locLin_storeUpdate]
  rw [hstep]
  exact h.2 l'


theorem valObligs_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {n : Nat} (w : EVal n) :
    valObligs (storeUpdate S l v) w = valObligs S w := by
  unfold valObligs
  exact termObligsσ_storeUpdate (fun _ => []) w

/-- The `replaceOk` step: a droppable cell's payload is read back into the expression. -/
theorem step_replaceOk_lin {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {l : Loc} {vNew : EVal 0}
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv1 : RTyping ST bound RCtx.empty (.loc l) (.ref l.regId a))
    (hv2 : RTyping ST bound RCtx.empty vNew a)
    (hstack : StackTyping ST bound F a b)
    (hlook : storeLookup S l = .ok w)
    (hacc : LinAccounting S (locOblig S l ++ (valObligs S vNew ++ stackObligs S F))) :
    ConfigTypingLin (.running (.val w) F (storeUpdate S l vNew) K) b := by
  cases hv1 with
  | rLoc hlt hst hcell hml hwf =>
      have hvOld : RTyping ST (l.regId + 1) RCtx.empty w a :=
        storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hml) w hlook
      have hvOld' : RTyping ST bound RCtx.empty w a :=
        rtyping_weaken_bound hvOld (by omega)
      have hw0 : valObligs S w = [] :=
        valObligs_nil_of_l0 hstore hsl (sizeOf w) w rfl hvOld' hml
      have hv2' : valObligs S vNew = [] :=
        valObligs_nil_of_l0 hstore hsl (sizeOf vNew) vNew rfl hv2 hml
      have hloc : locOblig S l = [] := by
        obtain ⟨cellsS, hsS, hlenS⟩ := storeOk_store_active hstore hst
        have hlt2 : l.cellId < cellsS.length := by
          rw [hlenS]
          exact list_getElem?_some_lt hcell
        exact locOblig_eq_nil_of_not_linRes hsl hst hcell (isLinRes_false_of_l0 hml) hsS
          (List.getElem?_eq_getElem hlt2)
      have haccS : LinAccounting S (stackObligs S F) := by
        rw [hloc, hv2', List.nil_append, List.nil_append] at hacc
        exact hacc
      have hacc' : LinAccounting (storeUpdate S l vNew)
          (valObligs (storeUpdate S l vNew) w ++ stackObligs (storeUpdate S l vNew) F) := by
        rw [valObligs_storeUpdate (S := S) (l := l) (v := vNew) (w := w), hw0,
          stackObligs_storeUpdate (S := S) l vNew F, List.nil_append]
        exact linAccounting_storeUpdate haccS
      have hvNew : RTyping ST bound RCtx.empty w a := hvOld'
      refine ConfigTypingLin.mk (ST := ST) (bound := bound) (a := a) (b := b)
        hle hact (storeOk_update hstore hst hcell (isLinRes_false_of_l0 hml) (rtyping_val_strengthen hv2 (by omega) hwf rfl))
        (storeLin_update hsl l vNew) (storeUnlocked_update hsu l vNew)
        (RTyping.rVal hvNew) hstack hacc'


theorem exprObligs_withAlgAct {S : Store} {n : Nat} (v : EVal n) (e : EExpr (n + 1)) :
    exprObligs S (.withAlgAct v e) = valObligs S v ++ exprObligs S e := by
  simp only [exprObligs, termObligsσ]
  congr 1
  exact termObligsσ_congr e (fun y => liftOblig_empty y)

theorem exprObligs_subst0_contP {S : Store} (e : EExpr 1) (n : Nat) :
    exprObligs S (subst0 (.contP n) e) = exprObligs S e :=
  exprObligs_subst0_of_valObligs_nil (.contP n) e rfl

/-- The `withAlgAct` entry step: suspending the body under a fresh prompt frame. -/
theorem step_withAlgActEnter_lin {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {e : EExpr 1}
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.withAlgAct .algAct e) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (valObligs S (.algAct : EVal 0) ++ exprObligs S e ++ stackObligs S F)) :
    ConfigTypingLin
      (.running (subst0 (.contP S.length) e) (.prompt S.length :: F)
        (S ++ [RegionState.active []]) K) b := by
  cases hrt with
  | rWithAlgAct _ hv hwf hbody hok =>
      have hstlen : S.length = ST.length := storeOk_length hstore
      have hagree : StoreAgreeBelow bound ST (ST ++ [RegTy.active []]) :=
        fun j hj => (List.getElem?_append_left (l₂ := [RegTy.active []])
          (i := j) (by omega)).symm
      have hfreed : FreedRange bound S.length (ST ++ [RegTy.active []]) := by
        intro j cells hlo hhi hcontra
        rw [List.getElem?_append_left (l₂ := [RegTy.active []]) (i := j) (by omega)] at hcontra
        exact freedRange_of_activeBelow hact j cells hlo (by omega) hcontra
      have hbody' := hbody ST S.length (by omega) hstlen
        (fun j _ => cellListLe_refl _)
      have haccS : LinAccounting S (exprObligs S e ++ stackObligs S F) := by
        have hz : valObligs S (.algAct : EVal 0) = [] := rfl
        rw [hz, List.nil_append] at hacc
        exact hacc
      refine ConfigTypingLin.mk (ST := ST ++ [RegTy.active []]) (bound := S.length + 1)
        (a := a) (b := b) ?_ ?_ ?_ (storeLin_append_region hsl)
        (storeUnlocked_append_region hsu) ?_ ?_ ?_
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [hstlen]
        exact activeBelow_append_active hact hle
      · exact storeOk_append_active hstore
      · have hcont : RTyping (ST ++ [RegTy.active []]) (S.length + 1) RCtx.empty
            (.contP S.length) (.contP S.length) := .rContP (Nat.lt_succ_self _)
        exact rtyping_subst0 (Γ := RCtx.extend (.contP S.length) RCtx.empty)
          hbody' (rctx_extend_zero (a := (.contP S.length))) hcont
      · exact StackTyping.sPrompt (outerBound := bound) (p := S.length)
          (by omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          hfreed hwf (stackTyping_agree_below hagree hstack)
      · rw [stackObligs_prompt (S := S ++ [RegionState.active []]) (p := S.length) (F := F),
          exprObligs_append_region (S := S) (subst0 (.contP S.length) e),
          stackObligs_append_region (S := S) F, exprObligs_subst0_contP]
        exact linAccounting_append_region haccS

/-! ## 10. The shape of the repair: a branch-cover hypothesis closes `caseInl` / `caseInr`

Section 9 shows that exact accounting cannot be preserved by branch selection *without* an
extra hypothesis.  The two lemmas below are that hypothesis, made precise and local:
if the discarded branch's obligations are already owned by the scrutinee, the kept branch
and the stack, and the substituted body permutes them in (`lin_subst0_perm`), then
`LinAccounting` survives.  They are the accounting half of the `caseInl` / `caseInr`
preservation cases; a repaired configuration typing only has to supply `hcover` (and to
thread it through the remaining steps, where it is inert).
-/

/-- Accounting transport for branch selection to the `inl` side.  `hcover` is the missing
    invariant: every obligation of the discarded `inr` branch is also owned by the
    scrutinee, the `inl` branch, or the stack. -/
theorem linAccounting_caseInl_of_cover {S : Store} {v : EVal 0} {e1 e2 : EExpr 1}
    {F : List Frame}
    (hacc : LinAccounting S
      (valObligs S v ++ exprObligs S e1 ++ exprObligs S e2 ++ stackObligs S F))
    (hcover : ∀ l, l ∈ exprObligs S e2 →
      l ∈ valObligs S v ++ exprObligs S e1 ++ stackObligs S F)
    (hperm : List.Perm (exprObligs S (subst0 v e1)) (valObligs S v ++ exprObligs S e1)) :
    LinAccounting S (exprObligs S (subst0 v e1) ++ stackObligs S F) := by
  obtain ⟨hnd, hmem⟩ := hacc
  have hsub : ((valObligs S v ++ exprObligs S e1) ++ stackObligs S F).Sublist
      (((valObligs S v ++ exprObligs S e1) ++ exprObligs S e2) ++ stackObligs S F) :=
    List.Sublist.append_right
      (List.sublist_append_of_sublist_left (l₂ := exprObligs S e2) (List.Sublist.refl _))
      (stackObligs S F)
  have hperm2 : List.Perm (exprObligs S (subst0 v e1) ++ stackObligs S F)
      ((valObligs S v ++ exprObligs S e1) ++ stackObligs S F) :=
    perm_append_congr hperm (List.Perm.refl _)
  have hmemEq : ∀ l, l ∈ (exprObligs S (subst0 v e1) ++ stackObligs S F) ↔
      l ∈ (((valObligs S v ++ exprObligs S e1) ++ exprObligs S e2) ++ stackObligs S F) := by
    intro l
    rw [hperm2.mem_iff]
    constructor
    · intro hin
      rcases List.mem_append.mp hin with hA | hC
      · exact List.mem_append_left _ (List.mem_append_left _ hA)
      · exact List.mem_append_right _ hC
    · intro hin
      rcases List.mem_append.mp hin with hAB | hC
      · rcases List.mem_append.mp hAB with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_append.mp (hcover l hB) with hA' | hC'
          · exact List.mem_append_left _ hA'
          · exact List.mem_append_right _ hC'
      · exact List.mem_append_right _ hC
  refine ⟨hperm2.nodup_iff.mpr (hsub.nodup hnd), fun l => ?_⟩
  rw [hmemEq l]
  exact hmem l

/-- Accounting transport for branch selection to the `inr` side.  This is the `caseInl`
    lemma with the branches exchanged, after re-associating the obligation list (the two
    branches are independent blocks, so `++`-commutation is enough). -/
theorem linAccounting_caseInr_of_cover {S : Store} {v : EVal 0} {e1 e2 : EExpr 1}
    {F : List Frame}
    (hacc : LinAccounting S
      (valObligs S v ++ exprObligs S e1 ++ exprObligs S e2 ++ stackObligs S F))
    (hcover : ∀ l, l ∈ exprObligs S e1 →
      l ∈ valObligs S v ++ exprObligs S e2 ++ stackObligs S F)
    (hperm : List.Perm (exprObligs S (subst0 v e2)) (valObligs S v ++ exprObligs S e2)) :
    LinAccounting S (exprObligs S (subst0 v e2) ++ stackObligs S F) := by
  have hpermL : List.Perm
      (((valObligs S v ++ exprObligs S e1) ++ exprObligs S e2) ++ stackObligs S F)
      (((valObligs S v ++ exprObligs S e2) ++ exprObligs S e1) ++ stackObligs S F) := by
    have hblocks : List.Perm ((valObligs S v ++ exprObligs S e1) ++ exprObligs S e2)
        ((valObligs S v ++ exprObligs S e2) ++ exprObligs S e1) :=
      (List.Perm.of_eq (List.append_assoc (valObligs S v) (exprObligs S e1)
          (exprObligs S e2))).trans
        ((perm_append_congr (List.Perm.refl _) List.perm_append_comm).trans
          (List.Perm.symm (List.Perm.of_eq (List.append_assoc (valObligs S v)
            (exprObligs S e2) (exprObligs S e1)))))
    exact perm_append_congr hblocks (List.Perm.refl _)
  exact linAccounting_caseInl_of_cover (e1 := e2) (e2 := e1)
    (linAccounting_perm hacc hpermL) hcover hperm


/-! ### 11.5 `CoverAll`: the assignment-free form of branch cover

The fix is to quantify the assignment away at every node, so that a subterm carries its
cover for *all* assignments at *its own* level:

```
CoverAll S (.case v e1 e2) = CoverAll S v ∧ CoverAll S e1 ∧ CoverAll S e2
  ∧ (∀ σ l, l ∈ termObligsσ S (liftOblig σ) e1 →
             l ∈ termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e2)
  ∧ (∀ σ l, l ∈ termObligsσ S (liftOblig σ) e2 →
             l ∈ termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e1)
```

Two things follow immediately, and they are exactly what §11.3 was missing:

* the decomposition used by `Step.letPush` is sound, because the conjunct for a binder
  body is the *full* `CoverAll` of that body (not a single-assignment instance): pushing
  `let x = e1 in e2` yields `CoverAll S e1` and `CoverAll S e2` directly, which is what
  `Step.letBind` needs to survive substituting an arbitrary value into slot `0`;
* the two branch projections `coverAll_caseInl_hcover` / `coverAll_caseInr_hcover` feed the
  accounting half of §10 directly, without any intermediate single-assignment invariant.

The predicate is *defined* in `Proofs.ContLinear` (whose `ContSliceOk`/`ContTableOk` quantify
over `StackCoverAll`); this module owns its theory.
-/


/-- **`CoverAll` is store-irrelevant.**  The `.case` clause quantifies its own store, so the
    predicate does not depend on the ambient store argument: this is the transport that makes
    every store-changing transition cover-preserving by a single application. -/
theorem coverAll_store_irrel {S S' : Store} :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n), CoverAll S t → CoverAll S' t
  | _, _, .var _ => fun h => h
  | _, _, .unit => fun h => h
  | _, _, .loc _ => fun h => h
  | _, _, .algPass => fun h => h
  | _, _, .algAct => fun h => h
  | _, _, .contP _ => fun h => h
  | _, _, .contD _ => fun h => h
  | _, _, .capture => fun h => h
  | _, _, .allocLin _ => fun h => h
  | _, _, .lam e => fun h => coverAll_store_irrel e h
  | _, _, .recLam e => fun h => coverAll_store_irrel e h
  | _, _, .pair v1 v2 => fun h =>
      ⟨coverAll_store_irrel v1 h.1, coverAll_store_irrel v2 h.2⟩
  | _, _, .inl v => fun h => coverAll_store_irrel v h
  | _, _, .inr v => fun h => coverAll_store_irrel v h
  | _, _, .roll v => fun h => coverAll_store_irrel v h
  | _, _, .val v => fun h => coverAll_store_irrel v h
  | _, _, .app v1 v2 => fun h =>
      ⟨coverAll_store_irrel v1 h.1, coverAll_store_irrel v2 h.2⟩
  | _, _, .letReg e1 e2 => fun h =>
      ⟨coverAll_store_irrel e1 h.1, coverAll_store_irrel e2 h.2⟩
  | _, _, .split v e => fun h =>
      ⟨coverAll_store_irrel v h.1, coverAll_store_irrel e h.2⟩
  | _, _, .unroll v e => fun h =>
      ⟨coverAll_store_irrel v h.1, coverAll_store_irrel e h.2⟩
  | _, _, .fix v => fun h => coverAll_store_irrel v h
  | _, _, .absurd v => fun h => coverAll_store_irrel v h
  | _, _, .refNew _ v => fun h => coverAll_store_irrel v h
  | _, _, .get v => fun h => coverAll_store_irrel v h
  | _, _, .replace v1 v2 => fun h =>
      ⟨coverAll_store_irrel v1 h.1, coverAll_store_irrel v2 h.2⟩
  | _, _, .projRef _ v => fun h => coverAll_store_irrel v h
  | _, _, .withAlgPass v e => fun h =>
      ⟨coverAll_store_irrel v h.1, coverAll_store_irrel e h.2⟩
  | _, _, .withAlgAct v e => fun h =>
      ⟨coverAll_store_irrel v h.1, coverAll_store_irrel e h.2⟩
  | _, _, .resume vK _ v => fun h =>
      ⟨coverAll_store_irrel vK h.1, coverAll_store_irrel v h.2⟩
  | _, _, .borReg _ e => fun h => coverAll_store_irrel e h
  | _, _, .consumeLin v => fun h => coverAll_store_irrel v h
  | _, _, .case v e1 e2 => fun h => by
      obtain ⟨hv, h1, h2, hcl1, hcl2⟩ := h
      exact ⟨coverAll_store_irrel v hv, coverAll_store_irrel e1 h1,
        coverAll_store_irrel e2 h2, hcl1, hcl2⟩


/-- `StackCoverAll` is store-irrelevant as well. -/
theorem stackCoverAll_store_irrel {S S' : Store} :
    ∀ (F : List Frame), StackCoverAll S F → StackCoverAll S' F
  | [], h => h
  | .letCont e2 :: F, h => ⟨coverAll_store_irrel e2 h.1, stackCoverAll_store_irrel F h.2⟩
  | .letMark _ :: F, h => stackCoverAll_store_irrel F h
  | .prompt _ :: F, h => stackCoverAll_store_irrel F h

/-- `CoverAll` depends on the store only through `termObligsσ`. -/
theorem coverAll_congr {S₁ S₂ : Store}
    (h : ∀ {m : Nat} {s : TermSort} (σ : Fin m → List Loc) (t : ETerm s m),
      termObligsσ S₁ σ t = termObligsσ S₂ σ t) :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n), (CoverAll S₁ t ↔ CoverAll S₂ t)
  | _, _, .var _ => Iff.rfl
  | _, _, .unit => Iff.rfl
  | _, _, .loc _ => Iff.rfl
  | _, _, .algPass => Iff.rfl
  | _, _, .algAct => Iff.rfl
  | _, _, .contP _ => Iff.rfl
  | _, _, .contD _ => Iff.rfl
  | _, _, .capture => Iff.rfl
  | _, _, .allocLin _ => Iff.rfl
  | _, _, .lam e => coverAll_congr h e
  | _, _, .recLam e => coverAll_congr h e
  | _, _, .inl v => coverAll_congr h v
  | _, _, .inr v => coverAll_congr h v
  | _, _, .roll v => coverAll_congr h v
  | _, _, .val v => coverAll_congr h v
  | _, _, .fix v => coverAll_congr h v
  | _, _, .absurd v => coverAll_congr h v
  | _, _, .borReg _ e => coverAll_congr h e
  | _, _, .refNew _ v => coverAll_congr h v
  | _, _, .get v => coverAll_congr h v
  | _, _, .projRef _ v => coverAll_congr h v
  | _, _, .consumeLin v => coverAll_congr h v
  | _, _, .pair v1 v2 => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v1) (coverAll_congr h v2)
  | _, _, .app v1 v2 => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v1) (coverAll_congr h v2)
  | _, _, .replace v1 v2 => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v1) (coverAll_congr h v2)
  | _, _, .resume vK _ v => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h vK) (coverAll_congr h v)
  | _, _, .letReg e1 e2 => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h e1) (coverAll_congr h e2)
  | _, _, .split v e => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v) (coverAll_congr h e)
  | _, _, .unroll v e => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v) (coverAll_congr h e)
  | _, _, .withAlgPass v e => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v) (coverAll_congr h e)
  | _, _, .withAlgAct v e => by
      simp only [CoverAll]
      exact and_congr (coverAll_congr h v) (coverAll_congr h e)
  | _, _, .case v e1 e2 => by
      simp only [CoverAll, coverAll_congr h v, coverAll_congr h e1, coverAll_congr h e2]

/-- Pushing a fresh empty region preserves cover. -/
theorem coverAll_append_region {S : Store} {n : Nat} {s : TermSort} (t : ETerm s n) :
    (CoverAll (S ++ [RegionState.active []]) t ↔ CoverAll S t) :=
  coverAll_congr (S₁ := S ++ [RegionState.active []]) (S₂ := S)
    (fun σ t => termObligsσ_append_region S σ t) t

/-- A store update preserves cover. -/
theorem coverAll_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {n : Nat} {s : TermSort}
    (t : ETerm s n) :
    (CoverAll (storeUpdate S l v) t ↔ CoverAll S t) :=
  coverAll_congr (S₁ := storeUpdate S l v) (S₂ := S)
    (fun σ t => termObligsσ_storeUpdate (S := S) (l := l) (v := v) σ t) t



/-! ### 11.6 `CoverAll` is stable under renaming, substitution and region exit

These are the transport lemmas the two branch-selection cases and the five store-changing
single-step helpers of §8 need.
-/

theorem liftRen_comp {n m k : Nat} (ρ : Fin n → Fin m) (ρ' : Fin m → Fin k) :
    (fun y : Fin (n + 1) => liftRen ρ' (liftRen ρ y)) = liftRen (fun x => ρ' (ρ x)) := by
  funext y
  cases y using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Renamings compose. -/
theorem renETerm_comp {n m k : Nat} (ρ : Fin n → Fin m) (ρ' : Fin m → Fin k) :
    ∀ {s : TermSort} (t : ETerm s n),
      renETerm ρ' (renETerm ρ t) = renETerm (fun x => ρ' (ρ x)) t
  | _, .var x => rfl
  | _, .unit => rfl
  | _, .loc _ => rfl
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .capture => rfl
  | _, .allocLin _ => rfl
  | _, .lam e => by simp only [renETerm, renETerm_comp (liftRen ρ) (liftRen ρ'), liftRen_comp]
  | _, .recLam e => by
      simp only [renETerm, renETerm_comp (liftRen ρ) (liftRen ρ'), liftRen_comp]
  | _, .borReg _ e => by simp only [renETerm, renETerm_comp (liftRen ρ) (liftRen ρ'), liftRen_comp]
  | _, .inl v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .inr v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .roll v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .val v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .fix v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .absurd v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .refNew _ v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .get v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .projRef _ v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .consumeLin v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .pair v1 v2 => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .app v1 v2 => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .replace v1 v2 => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .resume vK _ v => by simp only [renETerm, renETerm_comp ρ ρ']
  | _, .letReg e1 e2 => by simp only [renETerm, renETerm_comp ρ ρ', renETerm_comp (liftRen ρ) (liftRen ρ'),
        liftRen_comp]
  | _, .unroll v e => by simp only [renETerm, renETerm_comp ρ ρ', renETerm_comp (liftRen ρ) (liftRen ρ'),
        liftRen_comp]
  | _, .withAlgPass v e => by simp only [renETerm, renETerm_comp ρ ρ', renETerm_comp (liftRen ρ) (liftRen ρ'),
        liftRen_comp]
  | _, .withAlgAct v e => by simp only [renETerm, renETerm_comp ρ ρ', renETerm_comp (liftRen ρ) (liftRen ρ'),
        liftRen_comp]
  | _, .case v e1 e2 => by simp only [renETerm, renETerm_comp ρ ρ', renETerm_comp (liftRen ρ) (liftRen ρ'),
        liftRen_comp]
  | _, .split v e => by simp only [renETerm, renETerm_comp ρ ρ',
        renETerm_comp (liftRen (liftRen ρ)) (liftRen (liftRen ρ')),
        liftRen_comp (liftRen ρ) (liftRen ρ'), liftRen_comp ρ ρ']

/-- The `liftSub` hypotheses: covered substitution values stay covered under the binder shift
    (this is where `renETerm_comp` is used). -/
theorem coverAll_liftSub {S : Store} {n m : Nat} (τ : Fin n → EVal m)
    (_h1 : ∀ x, CoverAll S (τ x))
    (h2 : ∀ x, ∀ (k : Nat) (ρ : Fin m → Fin k), CoverAll S (renETerm ρ (τ x))) :
    (∀ y, CoverAll S (liftSub τ y)) ∧
    (∀ y, ∀ (k : Nat) (ρ : Fin (m + 1) → Fin k), CoverAll S (renETerm ρ (liftSub τ y))) := by
  constructor
  · intro y
    cases y using Fin.cases with
    | zero => exact trivial
    | succ i => exact h2 i (m + 1) Fin.succ
  · intro y k ρ
    cases y using Fin.cases with
    | zero => exact trivial
    | succ i =>
        show CoverAll S (renETerm ρ (renETerm Fin.succ (τ i)))
        rw [renETerm_comp]
        exact h2 i k (fun x => ρ (Fin.succ x))

/-- **`CoverAll` is stable under substitution.**  The second hypothesis is closed under
    renamings because a binder body is substituted under `liftSub`, which renames with
    `Fin.succ`.  This is the lemma that makes `Step.letBind`, `appBeta`, `caseInl`,
    `caseInr`, `unrollRoll`, `splitPair` and `withAlgPassEnter` replay. -/
theorem coverAll_subETerm {S : Store} :
    ∀ {n m : Nat} (τ : Fin n → EVal m),
      (∀ x, CoverAll S (τ x)) →
      (∀ x, ∀ (k : Nat) (ρ : Fin m → Fin k), CoverAll S (renETerm ρ (τ x))) →
      ∀ {s : TermSort} (t : ETerm s n), CoverAll S t → CoverAll S (subETerm τ t)
  | _, _, _, h1, _, _, .var x => fun _ => h1 x
  | _, _, _, _, _, _, .unit => fun _ => trivial
  | _, _, _, _, _, _, .loc _ => fun _ => trivial
  | _, _, _, _, _, _, .algPass => fun _ => trivial
  | _, _, _, _, _, _, .algAct => fun _ => trivial
  | _, _, _, _, _, _, .contP _ => fun _ => trivial
  | _, _, _, _, _, _, .contD _ => fun _ => trivial
  | _, _, _, _, _, _, .capture => fun _ => trivial
  | _, _, _, _, _, _, .allocLin _ => fun _ => trivial
  | _, _, τ, h1, h2, _, .lam e => fun h => by
      show CoverAll S (subETerm (liftSub τ) e)
      exact coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
        (coverAll_liftSub τ h1 h2).2 e h
  | _, _, τ, h1, h2, _, .recLam e => fun h => by
      show CoverAll S (subETerm (liftSub τ) e)
      exact coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
        (coverAll_liftSub τ h1 h2).2 e h
  | _, _, τ, h1, h2, _, .borReg x e => fun h => by
      show CoverAll S (ETerm.val (τ x)) ∧ CoverAll S (subETerm (liftSub τ) e)
      exact ⟨h1 x, coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
        (coverAll_liftSub τ h1 h2).2 e h⟩
  | _, _, τ, h1, h2, _, .inl v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .inr v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .roll v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .val v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .fix v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .absurd v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .refNew _ v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .get v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .projRef _ v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .consumeLin v => fun h => coverAll_subETerm τ h1 h2 v h
  | _, _, τ, h1, h2, _, .pair v1 v2 => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v1 h.1, coverAll_subETerm τ h1 h2 v2 h.2⟩
  | _, _, τ, h1, h2, _, .app v1 v2 => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v1 h.1, coverAll_subETerm τ h1 h2 v2 h.2⟩
  | _, _, τ, h1, h2, _, .replace v1 v2 => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v1 h.1, coverAll_subETerm τ h1 h2 v2 h.2⟩
  | _, _, τ, h1, h2, _, .resume vK _ v => fun h =>
      ⟨coverAll_subETerm τ h1 h2 vK h.1, coverAll_subETerm τ h1 h2 v h.2⟩
  | _, _, τ, h1, h2, _, .letReg e1 e2 => fun h =>
      ⟨coverAll_subETerm τ h1 h2 e1 h.1,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e2 h.2⟩
  | _, _, τ, h1, h2, _, .unroll v e => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v h.1,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e h.2⟩
  | _, _, τ, h1, h2, _, .withAlgPass v e => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v h.1,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e h.2⟩
  | _, _, τ, h1, h2, _, .withAlgAct v e => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v h.1,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e h.2⟩
  | _, _, τ, h1, h2, _, .split v e => fun h =>
      ⟨coverAll_subETerm τ h1 h2 v h.1,
        coverAll_subETerm (liftSub (liftSub τ))
          (coverAll_liftSub (liftSub τ) (coverAll_liftSub τ h1 h2).1
            (coverAll_liftSub τ h1 h2).2).1
          (coverAll_liftSub (liftSub τ) (coverAll_liftSub τ h1 h2).1
            (coverAll_liftSub τ h1 h2).2).2 e h.2⟩
  | _, _, τ, h1, h2, _, .case v e1 e2 => fun h => by
      obtain ⟨hv, h1c, h2c, hcl1, hcl2⟩ := h
      refine ⟨coverAll_subETerm τ h1 h2 v hv,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e1 h1c,
        coverAll_subETerm (liftSub τ) (coverAll_liftSub τ h1 h2).1
          (coverAll_liftSub τ h1 h2).2 e2 h2c, ?_, ?_⟩
      · intro S' σ l hl
        rw [termObligsσ_subETerm (S := S') (σ := liftOblig σ) (τ := liftSub τ) e1,
          termObligsσ_liftSub] at hl
        rw [termObligsσ_subETerm (S := S') (σ := σ) (τ := τ) v,
          termObligsσ_subETerm (S := S') (σ := liftOblig σ) (τ := liftSub τ) e2,
          termObligsσ_liftSub]
        exact hcl1 S' (fun x => termObligsσ S' σ (τ x)) l hl
      · intro S' σ l hl
        rw [termObligsσ_subETerm (S := S') (σ := liftOblig σ) (τ := liftSub τ) e2,
          termObligsσ_liftSub] at hl
        rw [termObligsσ_subETerm (S := S') (σ := σ) (τ := τ) v,
          termObligsσ_subETerm (S := S') (σ := liftOblig σ) (τ := liftSub τ) e1,
          termObligsσ_liftSub]
        exact hcl2 S' (fun x => termObligsσ S' σ (τ x)) l hl

/-- Branch cover as needed by `Step.caseInl` (discarded branch `e2`), read directly off the
    assignment-free clause of `CoverAll` at the empty assignment. -/
theorem coverAll_caseInl_hcover {S : Store} {v : EVal 0} {e1 e2 : EExpr 1}
    {F : List Frame} (h : CoverAll S (ETerm.case v e1 e2)) :
    ∀ l, l ∈ exprObligs S e2 → l ∈ valObligs S v ++ exprObligs S e1 ++ stackObligs S F := by
  have hE : ∀ (e : EExpr 1),
      termObligsσ S (liftOblig (fun _ : Fin 0 => ([] : List Loc))) e = exprObligs S e :=
    fun e => termObligsσ_congr e (fun y => liftOblig_empty y)
  intro l hl
  have hc := h.2.2.2.2 S (fun _ : Fin 0 => ([] : List Loc)) l (by rw [hE e2]; exact hl)
  rw [show termObligsσ S (fun _ : Fin 0 => ([] : List Loc)) v = valObligs S v from rfl,
    hE e1] at hc
  exact List.mem_append_left _ hc

/-- Branch cover as needed by `Step.caseInr` (discarded branch `e1`), read directly off the
    assignment-free clause of `CoverAll` at the empty assignment. -/
theorem coverAll_caseInr_hcover {S : Store} {v : EVal 0} {e1 e2 : EExpr 1}
    {F : List Frame} (h : CoverAll S (ETerm.case v e1 e2)) :
    ∀ l, l ∈ exprObligs S e1 → l ∈ valObligs S v ++ exprObligs S e2 ++ stackObligs S F := by
  have hE : ∀ (e : EExpr 1),
      termObligsσ S (liftOblig (fun _ : Fin 0 => ([] : List Loc))) e = exprObligs S e :=
    fun e => termObligsσ_congr e (fun y => liftOblig_empty y)
  intro l hl
  have hc := h.2.2.2.1 S (fun _ : Fin 0 => ([] : List Loc)) l (by rw [hE e1]; exact hl)
  rw [show termObligsσ S (fun _ : Fin 0 => ([] : List Loc)) v = valObligs S v from rfl,
    hE e2] at hc
  exact List.mem_append_left _ hc


/-! ### 11.7 `storeFree`: the transport needs "the exiting region owns nothing"

A naive transport `CoverAll S t → CoverAll (storeFree S i) t` is not what the replay needs,
and proving it syntactically fails: `storeFree` drops only *location* obligations of region
`i`, while a variable's obligation list is untouched, so the two sides of a `.case` clause
shrink asymmetrically.  What the region exits actually provide is stronger and much easier:
the exiting region holds **no unconsumed linear cell**, i.e. `locOblig S l = []` for every
`l` in region `i`.  Then `storeFree` changes *no* obligation at all, and cover transports by
the plain congruence `coverAll_congr`.
-/

theorem locOblig_storeFree_eq {S : Store} {i : Nat}
    (h : ∀ l : Loc, l.regId = i → locOblig S l = []) (l : Loc) :
    locOblig (storeFree S i) l = locOblig S l := by
  rw [locOblig_storeFree]
  by_cases hl : l.regId = i
  · simp [hl, h l hl]
  · simp [hl]

/-- If region `i` owns nothing, freeing it changes no obligation list at any assignment. -/
theorem termObligsσ_storeFree_eq {S : Store} {i : Nat}
    (h : ∀ l : Loc, l.regId = i → locOblig S l = []) {n : Nat} (σ : Fin n → List Loc) :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ (storeFree S i) σ t = termObligsσ S σ t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .loc l => locOblig_storeFree_eq h l
  | _, .lam e => termObligsσ_storeFree_eq h (liftOblig σ) e
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .pair v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v1,
        termObligsσ_storeFree_eq h σ v2]
  | _, .inl v => termObligsσ_storeFree_eq h σ v
  | _, .inr v => termObligsσ_storeFree_eq h σ v
  | _, .roll v => termObligsσ_storeFree_eq h σ v
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => termObligsσ_storeFree_eq h σ v
  | _, .app v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v1,
        termObligsσ_storeFree_eq h σ v2]
  | _, .replace v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v1,
        termObligsσ_storeFree_eq h σ v2]
  | _, .resume vK _ v => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ vK,
        termObligsσ_storeFree_eq h σ v]
  | _, .letReg e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ e1,
        termObligsσ_storeFree_eq h (liftOblig σ) e2]
  | _, .unroll v e => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v,
        termObligsσ_storeFree_eq h (liftOblig σ) e]
  | _, .withAlgPass v e => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v,
        termObligsσ_storeFree_eq h (liftOblig σ) e]
  | _, .withAlgAct v e => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v,
        termObligsσ_storeFree_eq h (liftOblig σ) e]
  | _, .case v e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v,
        termObligsσ_storeFree_eq h (liftOblig σ) e1,
        termObligsσ_storeFree_eq h (liftOblig σ) e2]
  | _, .split v e => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h σ v,
        termObligsσ_storeFree_eq h (liftOblig (liftOblig σ)) e]
  | _, .fix v => termObligsσ_storeFree_eq h σ v
  | _, .absurd v => termObligsσ_storeFree_eq h σ v
  | _, .borReg _ e => by
      simp only [termObligsσ, termObligsσ_storeFree_eq h (liftOblig σ) e]
  | _, .refNew _ v => termObligsσ_storeFree_eq h σ v
  | _, .get v => termObligsσ_storeFree_eq h σ v
  | _, .projRef _ v => termObligsσ_storeFree_eq h σ v
  | _, .allocLin _ => rfl
  | _, .consumeLin v => termObligsσ_storeFree_eq h σ v

/-- **The region-exit transport of `CoverAll`**: valid when the region owns nothing. -/
theorem coverAll_storeFree_of_noLive {S : Store} {i : Nat}
    (h : ∀ l : Loc, l.regId = i → locOblig S l = []) {n : Nat} {s : TermSort}
    (t : ETerm s n) : (CoverAll (storeFree S i) t ↔ CoverAll S t) :=
  coverAll_congr (S₁ := storeFree S i) (S₂ := S)
    (fun σ t => termObligsσ_storeFree_eq h σ t) t

/-! ### 11.8 Renaming bridges for the substitution lemma

`coverAll_subETerm`'s second hypothesis is closed under *arbitrary* renamings, but a closed
value only carries cover at level `0`, so applying it to `subst0`/`subst00` needs the bridge
"a level-shifting renaming of a closed value is still covered".  Such a renaming does **not**
produce an equal term (it changes the level), so the bridge is stated as an implication
between `CoverAll` propositions, never as an equality.
-/

theorem liftRen_val {n k : Nat} {ρ : Fin n → Fin k} (h : ∀ x, (ρ x).val = x.val) :
    ∀ y : Fin (n + 1), (liftRen ρ y).val = y.val := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (h i)

theorem liftOblig_ren_agree {n : Nat} {ρ : Fin n → Fin k} {σ : Fin k → List Loc} :
    ∀ x : Fin (n + 1), liftOblig σ (liftRen ρ x) = liftOblig (fun y => σ (ρ y)) x := by
  intro x
  cases x using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- A level-shifting, index-preserving renaming preserves cover. -/
theorem coverAll_ren_agree {S : Store} :
    ∀ {n k : Nat} (ρ : Fin n → Fin k), (∀ x, (ρ x).val = x.val) →
      ∀ {s : TermSort} (t : ETerm s n), CoverAll S t → CoverAll S (renETerm ρ t)
  | _, _, _, _, _, .var _ => fun _ => trivial
  | _, _, _, _, _, .unit => fun _ => trivial
  | _, _, _, _, _, .loc _ => fun _ => trivial
  | _, _, _, _, _, .algPass => fun _ => trivial
  | _, _, _, _, _, .algAct => fun _ => trivial
  | _, _, _, _, _, .contP _ => fun _ => trivial
  | _, _, _, _, _, .contD _ => fun _ => trivial
  | _, _, _, _, _, .capture => fun _ => trivial
  | _, _, _, _, _, .allocLin _ => fun _ => trivial
  | _, _, ρ, hρ, _, .lam e => fun h =>
      coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h
  | _, _, ρ, hρ, _, .recLam e => fun h =>
      coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h
  | _, _, ρ, hρ, _, .borReg _ e => fun h =>
      coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h
  | _, _, ρ, hρ, _, .inl v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .inr v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .roll v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .val v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .fix v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .absurd v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .refNew _ v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .get v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .projRef _ v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .consumeLin v => fun h => coverAll_ren_agree ρ hρ v h
  | _, _, ρ, hρ, _, .pair v1 v2 => fun h =>
      ⟨coverAll_ren_agree ρ hρ v1 h.1, coverAll_ren_agree ρ hρ v2 h.2⟩
  | _, _, ρ, hρ, _, .app v1 v2 => fun h =>
      ⟨coverAll_ren_agree ρ hρ v1 h.1, coverAll_ren_agree ρ hρ v2 h.2⟩
  | _, _, ρ, hρ, _, .replace v1 v2 => fun h =>
      ⟨coverAll_ren_agree ρ hρ v1 h.1, coverAll_ren_agree ρ hρ v2 h.2⟩
  | _, _, ρ, hρ, _, .resume vK _ v => fun h =>
      ⟨coverAll_ren_agree ρ hρ vK h.1, coverAll_ren_agree ρ hρ v h.2⟩
  | _, _, ρ, hρ, _, .letReg e1 e2 => fun h =>
      ⟨coverAll_ren_agree ρ hρ e1 h.1,
        coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e2 h.2⟩
  | _, _, ρ, hρ, _, .unroll v e => fun h =>
      ⟨coverAll_ren_agree ρ hρ v h.1,
        coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h.2⟩
  | _, _, ρ, hρ, _, .withAlgPass v e => fun h =>
      ⟨coverAll_ren_agree ρ hρ v h.1,
        coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h.2⟩
  | _, _, ρ, hρ, _, .withAlgAct v e => fun h =>
      ⟨coverAll_ren_agree ρ hρ v h.1,
        coverAll_ren_agree (liftRen ρ) (liftRen_val hρ) e h.2⟩
  | _, _, ρ, hρ, _, .split v e => fun h =>
      ⟨coverAll_ren_agree ρ hρ v h.1,
        coverAll_ren_agree (liftRen (liftRen ρ)) (liftRen_val (liftRen_val hρ)) e h.2⟩
  | _, _, ρ, hρ, _, .case v e1 e2 => fun hh => by
      obtain ⟨hv, h1, h2, hc1, hc2⟩ := hh
      have hρL := liftRen_val hρ
      refine ⟨coverAll_ren_agree ρ hρ v hv,
        coverAll_ren_agree (liftRen ρ) hρL e1 h1,
        coverAll_ren_agree (liftRen ρ) hρL e2 h2, ?_, ?_⟩
      · intro S' σ l hl
        rw [termObligsσ_ren (S := S') (liftRen ρ) (liftOblig_ren_agree (σ := σ))] at hl
        rw [termObligsσ_ren (S := S') ρ (fun x => rfl),
          termObligsσ_ren (S := S') (liftRen ρ) (liftOblig_ren_agree (σ := σ))]
        exact hc1 S' (fun x => σ (ρ x)) l hl
      · intro S' σ l hl
        rw [termObligsσ_ren (S := S') (liftRen ρ) (liftOblig_ren_agree (σ := σ))] at hl
        rw [termObligsσ_ren (S := S') ρ (fun x => rfl),
          termObligsσ_ren (S := S') (liftRen ρ) (liftOblig_ren_agree (σ := σ))]
        exact hc2 S' (fun x => σ (ρ x)) l hl

/-- Progress is inherited unchanged: the cover and continuation invariants are inert for it. -/
theorem progress_lin_cov {st : MachineState} {b : RTy}
    (h : ConfigTypingLinCov st b) : st.isFinal ∨ ∃ st', Step st st' := by
  cases h with
  | mk hle hact hstore hsl hsu hrt hstack hacc _ _ _ _ =>
      exact progress_lin_core hle hact hstore hsl hsu hrt hstack hacc
  | captureMk _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Or.inr ⟨_, Step.captureOk⟩

/-- The closed `unit` program is covered-typable. -/
theorem configTypingLin_unit_cov :
    ConfigTypingLinCov (.running unitProg [] ([] : Store) []) .unit := by
  cases configTypingLin_unit with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact ConfigTypingLinCov.mk h1 h2 h3 h4 h5 h6 h7 h8 trivial trivial
        (by intro j c cells cell hs _; simp at hs) trivial trivial
        (ContAccounting.mk (fun k => by
          have h0 : contOcc k unitProg = 0 := rfl
          simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, h0]))

/-! ### Basic facts about `ConfigTypingLinCov` -/

/-- A `ConfigTypingLinCov` state is a running configuration. -/
theorem ConfigTypingLinCov.running {st : MachineState} {b : RTy}
    (h : ConfigTypingLinCov st b) : ∃ e F S K, st = .running e F S K := by
  cases h <;> exact ⟨_, _, _, _, rfl⟩

/-- A trapped machine state has no `ConfigTypingLinCov` derivation. -/
theorem ConfigTypingLinCov.notTrapped {t : Trap} {b : RTy} :
    ConfigTypingLinCov (.trapped t) b → False := by
  intro h
  cases h

/-! ### 11.10 Transport layer for the stack and store invariants

These are the lemmas that let the five single-step helpers of §8 carry the three cover fields:
stack/store transports for the three store operations (`storeFree`, appending a region,
`storeUpdate`) and the substituted-head bridges for `subst0` / `subst00`.
-/

theorem stackCoverAll_storeFree_of_noLive {S : Store} {i : Nat}
    (h : ∀ l : Loc, l.regId = i → locOblig S l = []) :
    ∀ (F : List Frame), StackCoverAll S F → StackCoverAll (storeFree S i) F
  | [], hF => hF
  | .letCont e2 :: F, hF =>
      ⟨(coverAll_storeFree_of_noLive h e2).mpr hF.1,
        stackCoverAll_storeFree_of_noLive h F hF.2⟩
  | .letMark _ :: F, hF => stackCoverAll_storeFree_of_noLive h F hF
  | .prompt _ :: F, hF => stackCoverAll_storeFree_of_noLive h F hF

theorem stackCoverAll_append_region {S : Store} :
    ∀ (F : List Frame),
      StackCoverAll S F → StackCoverAll (S ++ [RegionState.active []]) F
  | [], hF => hF
  | .letCont e2 :: F, hF =>
      ⟨(coverAll_append_region e2).mpr hF.1, stackCoverAll_append_region F hF.2⟩
  | .letMark _ :: F, hF => stackCoverAll_append_region F hF
  | .prompt _ :: F, hF => stackCoverAll_append_region F hF

theorem stackCoverAll_storeUpdate {S : Store} {l : Loc} {v : EVal 0} :
    ∀ (F : List Frame),
      StackCoverAll S F → StackCoverAll (storeUpdate S l v) F
  | [], hF => hF
  | .letCont e2 :: F, hF =>
      ⟨(coverAll_storeUpdate (S := S) (l := l) (v := v) e2).mpr hF.1,
        stackCoverAll_storeUpdate F hF.2⟩
  | .letMark _ :: F, hF => stackCoverAll_storeUpdate F hF
  | .prompt _ :: F, hF => stackCoverAll_storeUpdate F hF

theorem storeCoverAll_storeFree_of_noLive {S : Store} {i : Nat}
    (h : ∀ l : Loc, l.regId = i → locOblig S l = []) (hS : StoreCoverAll S) :
    StoreCoverAll (storeFree S i) := by
  intro j c cells cell hs hc
  by_cases hij : j = i
  · exfalso
    subst hij
    rw [storeFree,
      List.getElem?_set_self (a := RegionState.freed)
        (by simpa using list_getElem?_some_lt hs)] at hs
    cases hs
  · rw [storeFree,
      List.getElem?_set_ne (a := RegionState.freed) (Ne.symm hij)] at hs
    exact (coverAll_storeFree_of_noLive h cell.val).mpr (hS j c cells cell hs hc)

theorem storeCoverAll_append_region {S : Store} (hS : StoreCoverAll S) :
    StoreCoverAll (S ++ [RegionState.active []]) := by
  intro j c cells cell hs hc
  have hj := list_getElem?_some_lt hs
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < S.length
  · rw [List.getElem?_append_left (l₂ := [RegionState.active []]) (i := j) hlt] at hs
    exact (coverAll_append_region cell.val).mpr (hS j c cells cell hs hc)
  · exfalso
    have hje : j = S.length := by omega
    subst hje
    rw [List.getElem?_append_right (l₁ := S) (l₂ := [RegionState.active []])
      (i := S.length) (by simp)] at hs
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
      RegionState.active.injEq] at hs
    subst hs
    simp at hc

/-- The `subst0` head is covered when the substituted value is. -/
theorem coverAll_subst0 {S : Store} (v : EVal 0) (e : EExpr 1) (hv : CoverAll S v)
    (he : CoverAll S e) : CoverAll S (subst0 v e) := by
  have h1 : ∀ x : Fin 1, CoverAll S ((Fin.cases v (fun k : Fin 0 => Fin.elim0 k) :
      Fin 1 → EVal 0) x) := by
    intro x
    cases x using Fin.cases with
    | zero => exact hv
    | succ j => exact Fin.elim0 j
  have h2 : ∀ x : Fin 1, ∀ (k : Nat) (ρ : Fin 0 → Fin k),
      CoverAll S (renETerm ρ ((Fin.cases v (fun j : Fin 0 => Fin.elim0 j) :
        Fin 1 → EVal 0) x)) := by
    intro x
    cases x using Fin.cases with
    | zero => intro k ρ; exact coverAll_ren_agree ρ (fun y => Fin.elim0 y) v hv
    | succ j => exact Fin.elim0 j
  exact coverAll_subETerm _ h1 h2 e he

/-- The `subst00` head is covered when both substituted values are. -/
theorem coverAll_subst00 {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1v : CoverAll S v1) (h2v : CoverAll S v2) (he : CoverAll S e) :
    CoverAll S (subst00 v1 v2 e) := by
  have h1 : ∀ x : Fin 2, CoverAll S ((Fin.cases v2 (Fin.cases v1
      (fun j : Fin 0 => Fin.elim0 j)) : Fin 2 → EVal 0) x) := by
    intro x
    cases x using Fin.cases with
    | zero => exact h2v
    | succ j =>
        cases j using Fin.cases with
        | zero => exact h1v
        | succ i => exact Fin.elim0 i
  have h2 : ∀ x : Fin 2, ∀ (k : Nat) (ρ : Fin 0 → Fin k),
      CoverAll S (renETerm ρ ((Fin.cases v2 (Fin.cases v1
        (fun j : Fin 0 => Fin.elim0 j)) : Fin 2 → EVal 0) x)) := by
    intro x
    cases x using Fin.cases with
    | zero => intro k ρ; exact coverAll_ren_agree ρ (fun y => Fin.elim0 y) v2 h2v
    | succ j =>
        cases j using Fin.cases with
        | zero => intro k ρ; exact coverAll_ren_agree ρ (fun y => Fin.elim0 y) v1 h1v
        | succ i => exact Fin.elim0 i
  exact coverAll_subETerm _ h1 h2 e he


/-! ### 11.10 Location freshness: the two `ConfigTypingLinCov` fields and their transport

`ConfigTypingLinCov` carries `NoConsumedLoc S e` and `StackNoConsumedLoc S F`: every
location literal of the control expression and of the pending `let` bodies addresses a cell
that is not a *consumed* linear cell.  Unlike the cover facts these are not derivable from
`RTyping` alone (`rLinLoc` names a linear cell whose `consumed` flag `RTyping` cannot see),
so the single-step helpers take them as hypotheses and transport them across each change of
store, expression and stack. -/

/-- An `l0` arrow is a region-`0` arrow: `RTy.modality` gives `Modality.lin` to every
    `.arrow (k + 1) a b`. -/
theorem modality_arrow_l0 {r : Nat} {a b : RTy}
    (h : (RTy.arrow r a b).modality.lower = .l0) : r = 0 := by
  cases r with
  | zero => rfl
  | succ k => simp [RTy.modality, Modality.lin] at h

/-- At region bound `0` no location literal is typable (`rLoc` and `rLinLoc` both demand
    `l.regId < bound`), so every term typed at bound `0` avoids consumed cells. -/
theorem rtyping_noConsumedLoc_bound0 {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy} {S : Store}
    (h : RTyping ST bound Γ t a) : bound = 0 → NoConsumedLoc S t := by
  induction h with
  | rLoc hlt _ _ _ _ => intro hb; exact absurd hlt (by omega)
  | rLinLoc hlt _ _ => intro hb; exact absurd hlt (by omega)
  | rLam hle hawf hbwf hbody hbok ih =>
      intro hb
      simp only [NoConsumedLoc]
      exact ih (by omega)
  | _ => intro hb; simp_all [NoConsumedLoc]

/-- **A value typed at an `l0` type avoids every consumed cell.**  A `.loc` literal inside
    such a value is either an affine reference — `rLoc` demands an `l0` cell type, hence (by
    `StoreLin`) an `l0` cell, so `LocFresh` is vacuous — or a linear capability, which would
    make the enclosing type `l1`.  Closures and recursive closures type their body at bound
    `0`, where no literal exists. -/
theorem rtyping_val_noConsumedLoc_l0 {ST : StoreTy} {bound : Nat} {n : Nat}
    {Γ : RCtx n} {s : TermSort} {t : ETerm s n} {a : RTy} {S : Store}
    (h : RTyping ST bound Γ t a) :
    s = TermSort.val → a.modality.lower = .l0 → StoreOk ST S → StoreLin ST S →
      NoConsumedLoc S t := by
  induction h with
  | rPair h1 h2 ih1 ih2 =>
      intro hs ha hok hsl
      have hm := modality_meet_lower_l0 ha
      exact ⟨ih1 rfl hm.1 hok hsl, ih2 rfl hm.2 hok hsl⟩
  | rInl h1 h2 ih =>
      intro hs ha hok hsl
      have hm := modality_meet_lower_l0 ha
      exact ih rfl hm.1 hok hsl
  | rInr h1 h2 ih =>
      intro hs ha hok hsl
      have hm := modality_meet_lower_l0 ha
      exact ih rfl hm.2 hok hsl
  | rRoll h ih =>
      intro hs ha hok hsl
      exact ih rfl ha hok hsl
  | rLoc hlt hst hcell hal0 hwf =>
      intro hs ha hok hsl
      intro cells0 cell0 hs0 hc0 hlin0
      obtain ⟨cells', hs', hlen⟩ := storeOk_store_active hok hst
      have heq : cells0 = cells' := by
        have hxx : some (RegionState.active cells0) = some (RegionState.active cells') :=
          hs0.symm.trans hs'
        injection hxx with hyy
        injection hyy
      subst heq
      have hpair := hsl.2 _ _ _ _ _ _ hst hcell hs0 hc0
      have hcon : cell0.mod.lower = .l0 := hpair.2 (isLinRes_false_of_l0 hal0)
      simp [hlin0] at hcon
  | rLinLoc hlt hst hcell =>
      intro hs ha hok hsl
      simp [RTy.modality, Modality.lin] at ha
  | rLam hle hawf hbwf hbody hbok ih =>
      intro hs ha hok hsl
      simp only [NoConsumedLoc]
      exact rtyping_noConsumedLoc_bound0 hbody (modality_arrow_l0 ha)
  | rRecLam hwf0 hwf1 hrec hbody hok ih =>
      intro hs ha hok hsl
      simp only [NoConsumedLoc]
      exact rtyping_noConsumedLoc_bound0 hbody rfl
  | _ => intro hs ha hok hsl; cases hs <;> simp [NoConsumedLoc] at *

/-- Renaming variables never moves a location literal, so freshness is preserved. -/
theorem noConsumedLoc_renETerm {S : Store} :
    ∀ {n k : Nat} {s : TermSort} (t : ETerm s n) (ρ : Fin n → Fin k),
      NoConsumedLoc S t → NoConsumedLoc S (renETerm ρ t)
  | _n, _k, _, .var _x, _ρ, _h => trivial
  | _n, _k, _, .unit, _ρ, _h => trivial
  | _n, _k, _, .loc _l, _ρ, h => h
  | _n, _k, _, .lam e, ρ, h => noConsumedLoc_renETerm e (liftRen ρ) h
  | _n, _k, _, .recLam e, ρ, h => noConsumedLoc_renETerm e (liftRen ρ) h
  | _n, _k, _, .pair v1 v2, ρ, h =>
      ⟨noConsumedLoc_renETerm v1 ρ h.1, noConsumedLoc_renETerm v2 ρ h.2⟩
  | _n, _k, _, .inl v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .inr v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .roll v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .algPass, _ρ, _h => trivial
  | _n, _k, _, .algAct, _ρ, _h => trivial
  | _n, _k, _, .contP _, _ρ, _h => trivial
  | _n, _k, _, .contD _, _ρ, _h => trivial
  | _n, _k, _, .capture, _ρ, _h => trivial
  | _n, _k, _, .val v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .app v1 v2, ρ, h =>
      ⟨noConsumedLoc_renETerm v1 ρ h.1, noConsumedLoc_renETerm v2 ρ h.2⟩
  | _n, _k, _, .letReg e1 e2, ρ, h =>
      ⟨noConsumedLoc_renETerm e1 ρ h.1, noConsumedLoc_renETerm e2 (liftRen ρ) h.2⟩
  | _n, _k, _, .split v e, ρ, h =>
      ⟨noConsumedLoc_renETerm v ρ h.1, noConsumedLoc_renETerm e (liftRen (liftRen ρ)) h.2⟩
  | _n, _k, _, .case v e1 e2, ρ, h =>
      ⟨noConsumedLoc_renETerm v ρ h.1, noConsumedLoc_renETerm e1 (liftRen ρ) h.2.1,
        noConsumedLoc_renETerm e2 (liftRen ρ) h.2.2⟩
  | _n, _k, _, .unroll v e, ρ, h =>
      ⟨noConsumedLoc_renETerm v ρ h.1, noConsumedLoc_renETerm e (liftRen ρ) h.2⟩
  | _n, _k, _, .fix v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .absurd v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .borReg _x e, ρ, h => noConsumedLoc_renETerm e (liftRen ρ) h
  | _n, _k, _, .refNew _r v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .get v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .replace v1 v2, ρ, h =>
      ⟨noConsumedLoc_renETerm v1 ρ h.1, noConsumedLoc_renETerm v2 ρ h.2⟩
  | _n, _k, _, .projRef _ v, ρ, h => noConsumedLoc_renETerm v ρ h
  | _n, _k, _, .withAlgPass v e, ρ, h =>
      ⟨noConsumedLoc_renETerm v ρ h.1, noConsumedLoc_renETerm e (liftRen ρ) h.2⟩
  | _n, _k, _, .withAlgAct v e, ρ, h =>
      ⟨noConsumedLoc_renETerm v ρ h.1, noConsumedLoc_renETerm e (liftRen ρ) h.2⟩
  | _n, _k, _, .resume vK _ v, ρ, h =>
      ⟨noConsumedLoc_renETerm vK ρ h.1, noConsumedLoc_renETerm v ρ h.2⟩
  | _n, _k, _, .allocLin _, _ρ, _h => trivial
  | _n, _k, _, .consumeLin v, ρ, h => noConsumedLoc_renETerm v ρ h

/-- Freshness of a substituted variable under one binder: `liftSub τ` maps `0` to a literal
    and every other index to a renaming of the substituted value. -/
theorem noConsumedLoc_liftSub {S : Store} {n m : Nat} {τ : Fin n → EVal m}
    (h1 : ∀ x, NoConsumedLoc S (τ x)) : ∀ x : Fin (n + 1), NoConsumedLoc S (liftSub τ x) :=
  fun x =>
    match x with
    | ⟨0, _⟩ => by simp [liftSub, NoConsumedLoc]
    | ⟨i + 1, hi⟩ =>
        noConsumedLoc_renETerm _ Fin.succ (h1 ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- Substitution can only introduce the substituted values' literals, so freshness is
    preserved provided those values are fresh themselves. -/
theorem noConsumedLoc_subETerm {S : Store} :
    ∀ {n m : Nat} (τ : Fin n → EVal m),
      (∀ x, NoConsumedLoc S (τ x)) →
      ∀ {s : TermSort} (t : ETerm s n),
        NoConsumedLoc S t → NoConsumedLoc S (subETerm τ t)
  | _n, _m, _τ, h1, _, .var x, _h => h1 x
  | _n, _m, _τ, _h1, _, .unit, _h => trivial
  | _n, _m, _τ, _h1, _, .loc _l, h => h
  | _n, _m, τ, h1, _, .lam e, h =>
      noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h
  | _n, _m, τ, h1, _, .recLam e, h =>
      noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h
  | _n, _m, τ, h1, _, .pair v1 v2, h =>
      ⟨noConsumedLoc_subETerm τ h1 v1 h.1, noConsumedLoc_subETerm τ h1 v2 h.2⟩
  | _n, _m, τ, h1, _, .inl v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .inr v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .roll v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, _τ, _h1, _, .algPass, _h => trivial
  | _n, _m, _τ, _h1, _, .algAct, _h => trivial
  | _n, _m, _τ, _h1, _, .contP _, _h => trivial
  | _n, _m, _τ, _h1, _, .contD _, _h => trivial
  | _n, _m, _τ, _h1, _, .capture, _h => trivial
  | _n, _m, τ, h1, _, .val v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .app v1 v2, h =>
      ⟨noConsumedLoc_subETerm τ h1 v1 h.1, noConsumedLoc_subETerm τ h1 v2 h.2⟩
  | _n, _m, τ, h1, _, .letReg e1 e2, h =>
      ⟨noConsumedLoc_subETerm τ h1 e1 h.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e2 h.2⟩
  | _n, _m, τ, h1, _, .split v e, h =>
      ⟨noConsumedLoc_subETerm τ h1 v h.1,
        noConsumedLoc_subETerm (liftSub (liftSub τ))
          (noConsumedLoc_liftSub (noConsumedLoc_liftSub h1)) e h.2⟩
  | _n, _m, τ, h1, _, .case v e1 e2, h =>
      ⟨noConsumedLoc_subETerm τ h1 v h.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e1 h.2.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e2 h.2.2⟩
  | _n, _m, τ, h1, _, .unroll v e, h =>
      ⟨noConsumedLoc_subETerm τ h1 v h.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h.2⟩
  | _n, _m, τ, h1, _, .fix v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .absurd v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .borReg x e, h =>
      ⟨h1 x, noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h⟩
  | _n, _m, τ, h1, _, .refNew _r v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .get v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .replace v1 v2, h =>
      ⟨noConsumedLoc_subETerm τ h1 v1 h.1, noConsumedLoc_subETerm τ h1 v2 h.2⟩
  | _n, _m, τ, h1, _, .projRef _ v, h => noConsumedLoc_subETerm τ h1 v h
  | _n, _m, τ, h1, _, .withAlgPass v e, h =>
      ⟨noConsumedLoc_subETerm τ h1 v h.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h.2⟩
  | _n, _m, τ, h1, _, .withAlgAct v e, h =>
      ⟨noConsumedLoc_subETerm τ h1 v h.1,
        noConsumedLoc_subETerm (liftSub τ) (noConsumedLoc_liftSub h1) e h.2⟩
  | _n, _m, τ, h1, _, .resume vK _ v, h =>
      ⟨noConsumedLoc_subETerm τ h1 vK h.1, noConsumedLoc_subETerm τ h1 v h.2⟩
  | _n, _m, _τ, _h1, _, .allocLin _, _h => trivial
  | _n, _m, τ, h1, _, .consumeLin v, h => noConsumedLoc_subETerm τ h1 v h

/-- The `subst0 v e` head substitution preserves freshness when both parts do. -/
theorem noConsumedLoc_subst0 {S : Store} {v : EVal 0} {e : EExpr 1}
    (hv : NoConsumedLoc S v) (he : NoConsumedLoc S e) :
    NoConsumedLoc S (subst0 v e) :=
  noConsumedLoc_subETerm _ (Fin.cases hv
    (fun i => absurd i.isLt (Nat.not_lt_zero i.val))) e he

/-- The `subst00 v1 v2 e` double substitution preserves freshness when all three parts do. -/
theorem noConsumedLoc_subst00 {S : Store} {v1 v2 : EVal 0} {e : EExpr 2}
    (hv1 : NoConsumedLoc S v1) (hv2 : NoConsumedLoc S v2) (he : NoConsumedLoc S e) :
    NoConsumedLoc S (subst00 v1 v2 e) :=
  noConsumedLoc_subETerm _ (Fin.cases hv2 (fun i => Fin.cases hv1
    (fun j => absurd j.isLt (Nat.not_lt_zero j.val)) i)) e he

/-- A location at index `cells.length` of an *active* region does not exist yet, so it is
    fresh: any cell found there would have to live past the end of the cell list. -/
theorem locFresh_freshCell {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) : LocFresh S ⟨r, cells.length⟩ := by
  intro cells0 cell0 hs0 hc0 _
  have hnn : cells[cells.length]? = none := List.getElem?_eq_none (by omega)
  rw [hs] at hs0
  simp at hs0
  subst hs0
  rw [hnn] at hc0
  cases hc0

/-- Freshness is stable under adding a fresh empty region. -/
theorem locFresh_append {S : Store} {l : Loc} (h : LocFresh S l) :
    LocFresh (S ++ [RegionState.active ([] : List RCell)]) l := by
  intro cells cell hs hc hlin
  by_cases hlt : l.regId < S.length
  · exact h cells cell (by rw [List.getElem?_append_left hlt] at hs; exact hs) hc hlin
  · by_cases heq : l.regId = S.length
    · rw [heq] at hs
      rw [List.getElem?_append_right (Nat.le_refl _)] at hs
      simp at hs
      subst hs
      simp at hc
    · have hgt : S.length < l.regId := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      have hlen : ([RegionState.active ([] : List RCell)]).length = 1 := rfl
      rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hs
      rw [List.getElem?_eq_none (by omega)] at hs
      cases hs

/-- Freshness is stable under freeing a region: the region is no longer `active`. -/
theorem locFresh_free {S : Store} {i : Nat} {l : Loc} (h : LocFresh S l) :
    LocFresh (storeFree S i) l := by
  intro cells cell hs hc hlin
  by_cases heq : i = l.regId
  · simp [storeFree, List.getElem?_set, heq] at hs
  · rw [storeFree_getElem?_ne heq] at hs
    exact h cells cell hs hc hlin

/-- Freshness is stable under overwriting a payload: `RCell.withVal` keeps the modality and
    the `consumed` flag of the cell it replaces. -/
theorem locFresh_update {S : Store} {l p : Loc} {v : EVal 0} (h : LocFresh S p) :
    LocFresh (storeUpdate S l v) p := by
  intro cells cell hs hc hlin
  unfold storeUpdate at hs
  cases hst : S[l.regId]? with
  | none => simp [hst] at hs; exact h cells cell hs hc hlin
  | some r =>
      cases r with
      | freed => simp [hst] at hs; exact h cells cell hs hc hlin
      | active cells0 =>
          simp [hst] at hs
          by_cases hreg : p.regId = l.regId
          · rw [hreg] at hs
            by_cases hlt : l.regId < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              have hs0 : S[p.regId]? = some (.active cells0) := by rw [hreg, hst]
              cases hcv : cells0[l.cellId]? with
              | none =>
                  have hw : RCell.withVal cells0 l.cellId v = cells0 := by
                    simp [RCell.withVal, hcv]
                  rw [hw] at hc
                  exact h cells0 cell hs0 hc hlin
              | some c0 =>
                  have hw : RCell.withVal cells0 l.cellId v =
                      cells0.set l.cellId { c0 with val := v } := by
                    simp [RCell.withVal, hcv]
                  rw [hw] at hc
                  by_cases hp : p.cellId = l.cellId
                  · rw [hp] at hc
                    rw [List.getElem?_set_self (list_getElem?_some_lt hcv)] at hc
                    simp at hc
                    subst hc
                    exact h cells0 c0 hs0 (by rw [hp]; exact hcv) hlin
                  · rw [List.getElem?_set_ne (Ne.symm hp)] at hc
                    exact h cells0 cell hs0 hc hlin
            · have hge : S.length ≤ l.regId := Nat.le_of_not_lt hlt
              have hnone :
                  (S.set l.regId
                    (RegionState.active (RCell.withVal cells0 l.cellId v)))[l.regId]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h cells cell hs hc hlin

/-- Freshness is stable under appending a fresh droppable reference cell (the new cell is
    `l0`, so `LocFresh` holds vacuously for it). -/
theorem locFresh_allocRef {S : Store} {r : Nat} {v : EVal 0} {l : Loc}
    (h : LocFresh S l) : LocFresh (storeAllocRef S r v) l := by
  intro cells cell hs hc hlin
  unfold storeAllocRef at hs
  cases hst : S[r]? with
  | none => rw [hst] at hs; exact h cells cell hs hc hlin
  | some rr =>
      cases rr with
      | freed => rw [hst] at hs; exact h cells cell hs hc hlin
      | active cells0 =>
          rw [hst] at hs
          by_cases hreg : l.regId = r
          · rw [hreg] at hs
            by_cases hlt : r < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              have hs0 : S[l.regId]? = some (.active cells0) := by rw [hreg, hst]
              by_cases hci : l.cellId = cells0.length
              · rw [hci] at hc
                rw [list_getElem?_append_singleton_self] at hc
                simp at hc
                subst hc
                rfl
              · have hlen : ([(refCell v)]).length = 1 := rfl
                rcases Nat.lt_or_ge l.cellId cells0.length with hltc | hge
                · rw [List.getElem?_append_left hltc] at hc
                  exact h cells0 cell hs0 hc hlin
                · rw [List.getElem?_append_right hge] at hc
                  rw [List.getElem?_eq_none (by omega)] at hc
                  cases hc
            · have hge : S.length ≤ r := Nat.le_of_not_lt hlt
              have hnone : (S.set r (RegionState.active (cells0 ++ [(refCell v)])))[r]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h cells cell hs hc hlin

/-- Freshness is stable under appending a fresh linear cell (the new cell is unconsumed). -/
theorem locFresh_allocLinear {S : Store} {r : Nat} {l : Loc}
    (h : LocFresh S l) : LocFresh (storeAllocLinear S r) l := by
  intro cells cell hs hc hlin
  unfold storeAllocLinear at hs
  cases hst : S[r]? with
  | none => rw [hst] at hs; exact h cells cell hs hc hlin
  | some rr =>
      cases rr with
      | freed => rw [hst] at hs; exact h cells cell hs hc hlin
      | active cells0 =>
          rw [hst] at hs
          by_cases hreg : l.regId = r
          · rw [hreg] at hs
            by_cases hlt : r < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              have hs0 : S[l.regId]? = some (.active cells0) := by rw [hreg, hst]
              by_cases hci : l.cellId = cells0.length
              · rw [hci] at hc
                rw [list_getElem?_append_singleton_self] at hc
                simp at hc
                subst hc
                rfl
              · have hlen : ([linCell]).length = 1 := rfl
                rcases Nat.lt_or_ge l.cellId cells0.length with hltc | hge
                · rw [List.getElem?_append_left hltc] at hc
                  exact h cells0 cell hs0 hc hlin
                · rw [List.getElem?_append_right hge, List.getElem?_eq_none (by omega)] at hc
                  cases hc
            · have hge : S.length ≤ r := Nat.le_of_not_lt hlt
              have hnone : (S.set r (RegionState.active (cells0 ++ [linCell])))[r]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h cells cell hs hc hlin

/-- Freshness transports along any morphism of locations. -/
theorem noConsumedLoc_map {S S' : Store} :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n),
      (∀ l, LocFresh S l → LocFresh S' l) → NoConsumedLoc S t → NoConsumedLoc S' t
  | _, _, .loc l, hm, h => hm l h
  | _, _, .lam e, hm, h => noConsumedLoc_map e hm h
  | _, _, .recLam e, hm, h => noConsumedLoc_map e hm h
  | _, _, .pair v1 v2, hm, h =>
      ⟨noConsumedLoc_map v1 hm h.1, noConsumedLoc_map v2 hm h.2⟩
  | _, _, .inl v, hm, h => noConsumedLoc_map v hm h
  | _, _, .inr v, hm, h => noConsumedLoc_map v hm h
  | _, _, .roll v, hm, h => noConsumedLoc_map v hm h
  | _, _, .val v, hm, h => noConsumedLoc_map v hm h
  | _, _, .app v1 v2, hm, h =>
      ⟨noConsumedLoc_map v1 hm h.1, noConsumedLoc_map v2 hm h.2⟩
  | _, _, .letReg e1 e2, hm, h =>
      ⟨noConsumedLoc_map e1 hm h.1, noConsumedLoc_map e2 hm h.2⟩
  | _, _, .split v e, hm, h =>
      ⟨noConsumedLoc_map v hm h.1, noConsumedLoc_map e hm h.2⟩
  | _, _, .case v e1 e2, hm, h =>
      ⟨noConsumedLoc_map v hm h.1, noConsumedLoc_map e1 hm h.2.1,
        noConsumedLoc_map e2 hm h.2.2⟩
  | _, _, .unroll v e, hm, h =>
      ⟨noConsumedLoc_map v hm h.1, noConsumedLoc_map e hm h.2⟩
  | _, _, .fix v, hm, h => noConsumedLoc_map v hm h
  | _, _, .absurd v, hm, h => noConsumedLoc_map v hm h
  | _, _, .borReg _ e, hm, h => noConsumedLoc_map e hm h
  | _, _, .refNew _ v, hm, h => noConsumedLoc_map v hm h
  | _, _, .get v, hm, h => noConsumedLoc_map v hm h
  | _, _, .replace v1 v2, hm, h =>
      ⟨noConsumedLoc_map v1 hm h.1, noConsumedLoc_map v2 hm h.2⟩
  | _, _, .projRef _ v, hm, h => noConsumedLoc_map v hm h
  | _, _, .withAlgPass v e, hm, h =>
      ⟨noConsumedLoc_map v hm h.1, noConsumedLoc_map e hm h.2⟩
  | _, _, .withAlgAct v e, hm, h =>
      ⟨noConsumedLoc_map v hm h.1, noConsumedLoc_map e hm h.2⟩
  | _, _, .resume vK _ v, hm, h =>
      ⟨noConsumedLoc_map vK hm h.1, noConsumedLoc_map v hm h.2⟩
  | _, _, .consumeLin v, hm, h => noConsumedLoc_map v hm h
  | _, _, .var _, _hm, _h => trivial
  | _, _, .unit, _hm, _h => trivial
  | _, _, .algPass, _hm, _h => trivial
  | _, _, .algAct, _hm, _h => trivial
  | _, _, .contP _, _hm, _h => trivial
  | _, _, .contD _, _hm, _h => trivial
  | _, _, .capture, _hm, _h => trivial
  | _, _, .allocLin _, _hm, _h => trivial

/-- Freshness is stable under adding a fresh empty region. -/
theorem noConsumedLoc_storeAppend {S : Store} {n : Nat} {s : TermSort} {t : ETerm s n}
    (h : NoConsumedLoc S t) :
    NoConsumedLoc (S ++ [RegionState.active ([] : List RCell)]) t :=
  noConsumedLoc_map t (fun _ hl => locFresh_append hl) h

/-- Freshness is stable under freeing a region. -/
theorem noConsumedLoc_storeFree {S : Store} {i : Nat} {n : Nat} {s : TermSort}
    {t : ETerm s n} (h : NoConsumedLoc S t) : NoConsumedLoc (storeFree S i) t :=
  noConsumedLoc_map t (fun _ hl => locFresh_free hl) h

/-- Freshness is stable under overwriting a payload. -/
theorem noConsumedLoc_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {n : Nat}
    {s : TermSort} {t : ETerm s n} (h : NoConsumedLoc S t) :
    NoConsumedLoc (storeUpdate S l v) t :=
  noConsumedLoc_map t (fun _ hl => locFresh_update hl) h

/-- A fresh location literal satisfies `NoConsumedLoc` (its own clause is `LocFresh`). -/
private theorem noConsumedLoc_loc {S : Store} {n : Nat} {l : Loc} (h : LocFresh S l) :
    NoConsumedLoc S (n := n) (.loc l) := h

/-- `NoConsumedLoc` of a value-wrapped fresh location literal. -/
private theorem noConsumedLoc_val_loc {S : Store} {n : Nat} {l : Loc} (h : LocFresh S l) :
    NoConsumedLoc S (n := n) (.val (.loc l)) := h

/-- Freshness is stable under appending a fresh droppable reference cell. -/
theorem noConsumedLoc_storeAllocRef {S : Store} {r : Nat} {v : EVal 0} {n : Nat}
    {s : TermSort} {t : ETerm s n} (h : NoConsumedLoc S t) :
    NoConsumedLoc (storeAllocRef S r v) t :=
  noConsumedLoc_map t (fun _ hl => locFresh_allocRef hl) h

/-- Freshness is stable under appending a fresh linear cell. -/
theorem noConsumedLoc_storeAllocLinear {S : Store} {r : Nat} {n : Nat}
    {s : TermSort} {t : ETerm s n} (h : NoConsumedLoc S t) :
    NoConsumedLoc (storeAllocLinear S r) t :=
  noConsumedLoc_map t (fun _ hl => locFresh_allocLinear hl) h

/-- Transport of the freshness field along any change of store. -/
theorem stackNoConsumedLoc_mono {S S' : Store} {F : List Frame}
    (hm : ∀ {n : Nat} {s : TermSort} (t : ETerm s n), NoConsumedLoc S t → NoConsumedLoc S' t)
    (h : StackNoConsumedLoc S F) : StackNoConsumedLoc S' F := by
  revert h
  induction F with
  | nil => intro; trivial
  | cons f F ih =>
      intro h
      cases f with
      | letCont e2 => exact ⟨hm _ h.1, ih h.2⟩
      | letMark i => exact ih h
      | prompt p => exact ih h

/-- `StackNoConsumedLoc` is closed under list append. -/
theorem stackNoConsumedLoc_append {S : Store} :
    ∀ {L F : List Frame}, StackNoConsumedLoc S L → StackNoConsumedLoc S F →
      StackNoConsumedLoc S (L ++ F)
  | [], _F, _hL, hF => hF
  | .letCont _e2 :: L, _F, hL, hF => ⟨hL.1, stackNoConsumedLoc_append (L := L) hL.2 hF⟩
  | .letMark _i :: L, _F, hL, hF => stackNoConsumedLoc_append (L := L) hL hF
  | .prompt _p :: L, _F, hL, hF => stackNoConsumedLoc_append (L := L) hL hF

/-- The right summand of an append inherits the freshness field. -/
theorem stackNoConsumedLoc_drop {S : Store} :
    ∀ {L F : List Frame}, StackNoConsumedLoc S (L ++ F) → StackNoConsumedLoc S F
  | [], _F, h => h
  | .letCont _e2 :: L, _F, h => stackNoConsumedLoc_drop (L := L) h.2
  | .letMark _i :: L, _F, h => stackNoConsumedLoc_drop (L := L) h
  | .prompt _p :: L, _F, h => stackNoConsumedLoc_drop (L := L) h

/-- Consuming the cell at `l` preserves freshness of every *other* location: the region's
    cell list changes only at index `l.cellId`. -/
theorem locFresh_storeConsumeLinear_ne {S : Store} {l l' : Loc} (hne : l' ≠ l)
    (h : LocFresh S l') : LocFresh (storeConsumeLinear S l) l' := by
  intro cells0 cell0 hs0 hc0 hlin0
  by_cases hreg : l.regId = l'.regId
  · unfold storeConsumeLinear at hs0
    cases hsr : S[l.regId]? with
    | none => rw [hsr] at hs0; exact h cells0 cell0 hs0 hc0 hlin0
    | some rr =>
      cases rr with
      | freed => rw [hsr] at hs0; exact h cells0 cell0 hs0 hc0 hlin0
      | active cells =>
        cases hc : cells[l.cellId]? with
        | none => simp only [hsr, hc] at hs0; exact h cells0 cell0 hs0 hc0 hlin0
        | some c =>
            simp only [hsr, hc] at hs0
            rw [← hreg] at hs0
            have hlt : l.regId < S.length := list_getElem?_some_lt hsr
            rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left hlt] at hs0
            simp only [Option.some.injEq, RegionState.active.injEq] at hs0
            subst hs0
            have hcellne : l'.cellId ≠ l.cellId := by
              intro hce
              apply hne
              cases l with | mk r1 c1 =>
              cases l' with | mk r2 c2 =>
              simp only [Loc.mk.injEq] at hreg hce ⊢
              exact ⟨hreg.symm, hce⟩
            rw [List.getElem?_set_ne (Ne.symm hcellne)] at hc0
            rw [hreg] at hsr
            exact h cells cell0 hsr hc0 hlin0
  · rw [storeConsumeLinear_getElem?_ne_reg hreg] at hs0
    exact h cells0 cell0 hs0 hc0 hlin0

/-- Freshness of the body of a substitution survives consumption of `l` as long as the term
    does not *mention* `l` in an owning position: the membership hypothesis is exactly what
    the exact accounting invariant rules out at the consumed location. -/
theorem noConsumedLoc_consume {S : Store} {l : Loc} :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      NoConsumedLoc S t →
      l ∉ termObligsσ S σ t →
      locLin S l = true →
      RecLamNoLoc t →
      NoConsumedLoc (storeConsumeLinear S l) t
  | _, _, .var x, σ, h, hne, hlin, _ => trivial
  | _, _, .unit, σ, h, hne, hlin, _ => trivial
  | _, _, .algPass, σ, h, hne, hlin, _ => trivial
  | _, _, .algAct, σ, h, hne, hlin, _ => trivial
  | _, _, .contP _, σ, h, hne, hlin, _ => trivial
  | _, _, .contD _, σ, h, hne, hlin, _ => trivial
  | _, _, .capture, σ, h, hne, hlin, _ => trivial
  | _, _, .allocLin _, σ, h, hne, hlin, _ => trivial
  /- A recursive-closure *body* is typed at runtime bound `0` and therefore contains no
     location literal at all, so it is fresh in *every* store — including the one in which
     `l` has just been consumed.  This is the only term position where `NoConsumedLoc`
     descends but `termObligsσ` does not, so it is the only place where `hne` is silent. -/
  | _, _, .recLam e, σ, h, hne, hlin, hrec => noConsumedLoc_of_noLoc e hrec
  | _, _, .loc l', σ, h, hne, hlin, _ => by
      by_cases hnl : l' = l
      · rw [hnl] at hne
        have hm : l ∈ termObligsσ S σ (.loc l) := by simp [termObligsσ, locOblig, hlin]
        exact absurd hm hne
      · exact locFresh_storeConsumeLinear_ne hnl h
  | _, _, .lam e, σ, h, hne, hlin, hrec =>
      noConsumedLoc_consume e (liftOblig σ) h hne hlin hrec
  | _, _, .pair v1 v2, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.pair v1 v2) := hne
      rw [show termObligsσ S σ (.pair v1 v2) =
          termObligsσ S σ v1 ++ termObligsσ S σ v2 from rfl] at hne'
      exact ⟨noConsumedLoc_consume v1 σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume v2 σ h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .inl v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .inr v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .roll v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .val v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .app v1 v2, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.app v1 v2) := hne
      rw [show termObligsσ S σ (.app v1 v2) =
          termObligsσ S σ v1 ++ termObligsσ S σ v2 from rfl] at hne'
      exact ⟨noConsumedLoc_consume v1 σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume v2 σ h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .letReg e1 e2, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.letReg e1 e2) := hne
      rw [show termObligsσ S σ (.letReg e1 e2) =
          termObligsσ S σ e1 ++ termObligsσ S (liftOblig σ) e2 from rfl] at hne'
      exact ⟨noConsumedLoc_consume e1 σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume e2 (liftOblig σ) h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .split v e, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.split v e) := hne
      rw [show termObligsσ S σ (.split v e) =
          termObligsσ S σ v ++ termObligsσ S (liftOblig (liftOblig σ)) e from rfl] at hne'
      exact ⟨noConsumedLoc_consume v σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume e (liftOblig (liftOblig σ)) h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .case v e1 e2, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.case v e1 e2) := hne
      rw [show termObligsσ S σ (.case v e1 e2) =
          (termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e1)
            ++ termObligsσ S (liftOblig σ) e2 from rfl] at hne'
      exact ⟨noConsumedLoc_consume v σ h.1
          (fun hm => hne' (List.mem_append_left _
            (List.mem_append_left _ hm))) hlin hrec.1,
        noConsumedLoc_consume e1 (liftOblig σ) h.2.1
          (fun hm => hne' (List.mem_append_left _
            (List.mem_append_right _ hm))) hlin hrec.2.1,
        noConsumedLoc_consume e2 (liftOblig σ) h.2.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2.2⟩
  | _, _, .unroll v e, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.unroll v e) := hne
      rw [show termObligsσ S σ (.unroll v e) =
          termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e from rfl] at hne'
      exact ⟨noConsumedLoc_consume v σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume e (liftOblig σ) h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .fix v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .absurd v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .borReg x e, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.borReg x e) := hne
      rw [show termObligsσ S σ (.borReg x e) =
          σ x ++ termObligsσ S (liftOblig σ) e from rfl] at hne'
      exact noConsumedLoc_consume e (liftOblig σ) h
        (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec
  | _, _, .refNew _ v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .get v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .replace v1 v2, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.replace v1 v2) := hne
      rw [show termObligsσ S σ (.replace v1 v2) =
          termObligsσ S σ v1 ++ termObligsσ S σ v2 from rfl] at hne'
      exact ⟨noConsumedLoc_consume v1 σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume v2 σ h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .projRef _ v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec
  | _, _, .withAlgPass v e, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.withAlgPass v e) := hne
      rw [show termObligsσ S σ (.withAlgPass v e) =
          termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e from rfl] at hne'
      exact ⟨noConsumedLoc_consume v σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume e (liftOblig σ) h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .withAlgAct v e, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.withAlgAct v e) := hne
      rw [show termObligsσ S σ (.withAlgAct v e) =
          termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e from rfl] at hne'
      exact ⟨noConsumedLoc_consume v σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume e (liftOblig σ) h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .resume vK _ v, σ, h, hne, hlin, hrec => by
      have hne' : l ∉ termObligsσ S σ (.resume vK _ v) := hne
      rw [show termObligsσ S σ (.resume vK _ v) =
          termObligsσ S σ vK ++ termObligsσ S σ v from rfl] at hne'
      exact ⟨noConsumedLoc_consume vK σ h.1
          (fun hm => hne' (List.mem_append_left _ hm)) hlin hrec.1,
        noConsumedLoc_consume v σ h.2
          (fun hm => hne' (List.mem_append_right _ hm)) hlin hrec.2⟩
  | _, _, .consumeLin v, σ, h, hne, hlin, hrec => noConsumedLoc_consume v σ h hne hlin hrec

/-- The full stack freshness under `storeConsumeLinear`, given that the consumed location is
    linear and accounted for exactly once in the control expression (so `Nodup` forbids it
    from occurring in any suspended frame body).  The `StackRecLamNoLoc` premise supplies the
    one fact the obligation lists cannot: recursive-closure bodies contain no location at all
    (`Proofs.StackRecLamNoLoc_of_stackTyping`). -/
theorem stackNoConsumedLoc_storeConsumeLinear {S : Store} {l : Loc} :
    ∀ (F : List Frame),
      StackNoConsumedLoc S F →
      List.Nodup (exprObligs S (n := 0) (.consumeLin (.loc l)) ++ stackObligs S F) →
      l ∈ exprObligs S (n := 0) (.consumeLin (.loc l)) →
      locLin S l = true →
      StackRecLamNoLoc F →
      StackNoConsumedLoc (storeConsumeLinear S l) F
  | [], hns, hnd, hm, hl, _ => trivial
  | .letCont e2 :: F, hns, hnd, hm, hl, hrec => by
      have hE : l ∉ exprObligs S e2 := by
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 l hm l
          (List.mem_append_left _ hmem) rfl
      have hnd' :
          List.Nodup (exprObligs S (n := 0) (.consumeLin (.loc l)) ++ stackObligs S F) := by
        obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hnd
        obtain ⟨_, h2c, _⟩ := List.nodup_append.mp h2
        exact List.nodup_append.mpr
          ⟨h1, h2c, fun x hx y hy => h3 x hx y (List.mem_append_right _ hy)⟩
      exact ⟨noConsumedLoc_consume e2 (fun _ => []) hns.1 hE hl hrec.1,
        stackNoConsumedLoc_storeConsumeLinear F hns.2 hnd' hm hl hrec.2⟩
  | .letMark i :: F, hns, hnd, hm, hl, hrec =>
      stackNoConsumedLoc_storeConsumeLinear F hns hnd hm hl hrec
  | .prompt p :: F, hns, hnd, hm, hl, hrec =>
      stackNoConsumedLoc_storeConsumeLinear F hns hnd hm hl hrec

/-- Lifting a pointwise-nil obligation assignment stays pointwise-nil. -/
private theorem liftOblig_nilS {n : Nat} {σ : Fin n → List Loc}
    (h : ∀ x, σ x = ([] : List Loc)) : ∀ y, liftOblig σ y = [] := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact h k

/-- A term typed at region bound `0` owns no store obligation at any nil assignment: `rLoc`
    and `rLinLoc` demand `l.regId < bound`, `rContP`/`rContD`/`rRefNew`/`rAllocLin` demand a
    positive bound, `rWithAlgAct` demands `0 < bound`, `recLam` contributes nothing by
    definition, and every other rule defers to its subderivations (at the same bound, or at
    `r ≤ 0` below a closure binder). -/
theorem rtyping_termObligs_zero {S : Store} {ST : StoreTy} {bound : Nat} {s : TermSort}
    {n : Nat} {Γ : RCtx n} {t : ETerm s n} {a : RTy} :
    RTyping ST bound Γ t a → bound = 0 →
      ∀ (σ : Fin n → List Loc), (∀ x, σ x = []) → termObligsσ S σ t = [] := by
  intro h
  induction h with
  | rVar hx hwf => intro hb σ hσ; simp only [termObligsσ, hσ]
  | rUnit => intro _ _ _; rfl
  | rLoc hlt hst hcell hlin hwf => intro hb _ _; exact absurd hlt (by omega)
  | rLinLoc hlt hst hcell => intro hb _ _; exact absurd hlt (by omega)
  | rLam hle _ _ hbody hok ih =>
      intro hb σ hσ; exact ih (by omega) (liftOblig σ) (liftOblig_nilS hσ)
  | rPair _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb σ hσ, List.nil_append]
  | rInl _ _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rInr _ _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rAlgPass _ => intro _ _ _; rfl
  | rAlgAct _ => intro _ _ _; rfl
  | rContP hlt => intro hb _ _; subst hb; exact absurd hlt (Nat.not_lt_zero _)
  | rRoll _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rContD hpos => intro hb _ _; exact absurd hpos (by omega)
  | rRecLam _ _ _ _ _ => intro _ _ _; rfl
  | rVal _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rApp _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb σ hσ, List.nil_append]
  | rLetReg _ _ _ _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb (liftOblig σ) (liftOblig_nilS hσ),
        List.nil_append]
  | rSplit _ _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ,
        ih2 hb (liftOblig (liftOblig σ)) (liftOblig_nilS (liftOblig_nilS hσ)),
        List.nil_append]
  | rCase _ _ _ _ _ ih1 ih2 ih3 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb (liftOblig σ) (liftOblig_nilS hσ),
        ih3 hb (liftOblig σ) (liftOblig_nilS hσ), List.nil_append]
  | rAbsurd _ _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rFix _ _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rRefNew _ _ _ _ _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rGet _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rReplace _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb σ hσ, List.nil_append]
  | rWithAlgPass _ _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb (liftOblig σ) (liftOblig_nilS hσ),
        List.nil_append]
  | rWithAlgAct hpos _ _ _ _ => intro hb _ _; exact absurd hpos (by omega)
  | rUnroll _ _ _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb (liftOblig σ) (liftOblig_nilS hσ),
        List.nil_append]
  | rBorReg _ _ _ _ ih =>
      intro hb σ hσ
      simp only [termObligsσ, hσ, ih hb (liftOblig σ) (liftOblig_nilS hσ), List.nil_append]
  | rProjRefFst _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rProjRefSnd _ ih => intro hb σ hσ; exact ih hb σ hσ
  | rResume _ _ ih1 ih2 =>
      intro hb σ hσ
      simp only [termObligsσ, ih1 hb σ hσ, ih2 hb σ hσ, List.nil_append]
  | rAllocLin _ _ => intro _ _ _; rfl
  | rConsumeLin _ ih => intro hb σ hσ; exact ih hb σ hσ

/-! ### 11.11 Store-level payload update, and the five `_cov` single-step helpers

`ConfigTypingLinCov.toLin` forgets all eight accounting fields at once, so a `_cov` helper is
the existing §8 helper plus three cover facts: the helper's conclusion is inverted into its
eight components and re-packaged with `ConfigTypingLinCov.mk`.
-/

/-- Lift the accounting-only configuration typing to the covered one, given the three cover
    facts.  The state is syntactically fixed, so this is a plain field repackaging. -/
theorem ConfigTypingLin.toCov {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
    {b : RTy} (h : ConfigTypingLin (.running e F S K) b)
    [ContTableOk K]
    (hc : CoverCfgAll S e) (hs : StackCoverAll S F) (ht : StoreCoverAll S)
    (hcont : ContAccounting e F K)
    (hcn : NoConsumedLoc S e) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running e F S K) b := by
  cases h with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact ConfigTypingLinCov.mk h1 h2 h3 h4 h5 h6 h7 h8 hc hs ht hcn hns hcont

/-- `Step.letBind` for the covered configuration typing. -/
theorem step_letBind_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {e2 : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.letCont e2 :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ (exprObligs S e2 ++ stackObligs S F)))
    (hcv : CoverAll S v) (hce : CoverAll S e2)
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.val v) (.letCont e2 :: F) K)
    (hnc : NoConsumedLoc S (.val v)) (hns : StackNoConsumedLoc S (.letCont e2 :: F)) :
    ConfigTypingLinCov
      (.running (subst0 v e2) (.letMark S.length :: F) (S ++ [RegionState.active []]) K) b := by
  cases hstack with
  | sLetCont ha hb h2 hok hrest =>
      have hnc' : NoConsumedLoc (S ++ [RegionState.active []]) (subst0 v e2) := by
        refine noConsumedLoc_storeAppend (noConsumedLoc_subETerm _ ?_ _ hns.1)
        intro x
        cases x using Fin.cases with
        | zero => exact hnc
        | succ j => exact absurd j.isLt (Nat.not_lt_zero j.val)
      have hns' : StackNoConsumedLoc (S ++ [RegionState.active []]) (.letMark S.length :: F) :=
        stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeAppend ht) hns.2
      have hcont' : ContAccounting (subst0 v e2) (.letMark S.length :: F) K :=
        ContAccounting.of_le hcont
          (fun k => by
            have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := a) hv hok k
            have hs1 : stackContOcc k (.letMark S.length :: F) = stackContOcc k F := rfl
            have hs2 : stackContOcc k (.letCont e2 :: F) = contOcc k e2 + stackContOcc k F := rfl
            have hval : contOcc k (.val v : EExpr 0) = contOcc k v := rfl
            simp only [contOccCfg, hsub, hs1, hs2, hval]
            omega)
          (fun k => rfl)
      exact ConfigTypingLin.toCov (e := subst0 v e2) (F := .letMark S.length :: F) (K := K)
        (step_letBind_lin hle hact hstore hsl hsu hv (.sLetCont ha hb h2 hok hrest) hacc)
        ((coverAll_append_region (subst0 v e2)).mpr (coverAll_subst0 v e2 hcv hce))
        (stackCoverAll_append_region F hstk)
        (storeCoverAll_append_region hstc)
        hcont' hnc' hns'

/-- `Step.letExit` for the covered configuration typing.  `hnl` is the semantic side
    condition that the exiting region owns no unconsumed linear cell; the preservation replay
    derives it from the accounting and the obligation bounds. -/
theorem step_letExit_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {i : Nat}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.letMark i :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F))
    (hnl : ∀ l : Loc, l.regId = i → locOblig S l = [])
    (hcv : CoverAll S v) (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.val v) (.letMark i :: F) K)
    (hnc : NoConsumedLoc S (.val v)) (hns : StackNoConsumedLoc S (.letMark i :: F)) :
    ConfigTypingLinCov (.running (.val v) F (storeFree S i) K) b :=
  ConfigTypingLin.toCov (e := .val v) (F := F) (K := K)
    (step_letExit_lin hle hact hstore hsl hsu hv hstack hacc)
    ((coverAll_storeFree_of_noLive hnl v).mpr hcv)
    (stackCoverAll_storeFree_of_noLive hnl F hstk)
    (storeCoverAll_storeFree_of_noLive hnl hstc)
    (ContAccounting.of_le hcont (fun k => by simp [contOccCfg, stackContOcc]) (fun k => rfl))
    (noConsumedLoc_storeFree hnc)
    (stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeFree ht) hns)

/-- `Step.promptReturn` for the covered configuration typing. -/
theorem step_promptReturn_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell}
    {bound : Nat} {a b : RTy} {F : List Frame} {v : EVal 0} {p : Nat}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv : RTyping ST bound RCtx.empty v a)
    (hstack : StackTyping ST bound (.prompt p :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F))
    (hnl : ∀ l : Loc, l.regId = p → locOblig S l = [])
    (hcv : CoverAll S v) (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.val v) (.prompt p :: F) K)
    (hnc : NoConsumedLoc S (.val v)) (hns : StackNoConsumedLoc S (.prompt p :: F)) :
    ConfigTypingLinCov (.running (.val v) F (storeFree S p) K) b :=
  ConfigTypingLin.toCov (e := .val v) (F := F) (K := K)
    (step_promptReturn_lin hle hact hstore hsl hsu hv hstack hacc)
    ((coverAll_storeFree_of_noLive hnl v).mpr hcv)
    (stackCoverAll_storeFree_of_noLive hnl F hstk)
    (storeCoverAll_storeFree_of_noLive hnl hstc)
    (ContAccounting.of_le hcont (fun k => by simp [contOccCfg, stackContOcc]) (fun k => rfl))
    (noConsumedLoc_storeFree hnc)
    (stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeFree ht) hns)

/-- `Step.withAlgActEnter` for the covered configuration typing. -/
theorem step_withAlgActEnter_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell}
    {bound : Nat} {a b : RTy} {F : List Frame} {e : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.withAlgAct .algAct e) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (valObligs S (.algAct : EVal 0) ++ exprObligs S e ++ stackObligs S F))
    (hce : CoverAll S e) (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.withAlgAct .algAct e) F K)
    (hnc : NoConsumedLoc S (.withAlgAct .algAct e))
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov
      (.running (subst0 (.contP S.length) e) (.prompt S.length :: F)
        (S ++ [RegionState.active []]) K) b :=
  ConfigTypingLin.toCov (e := subst0 (.contP S.length) e) (F := .prompt S.length :: F) (K := K)
    (step_withAlgActEnter_lin hle hact hstore hsl hsu hrt hstack hacc)
    ((coverAll_append_region (subst0 (.contP S.length) e)).mpr
      (coverAll_subst0 (.contP S.length) e trivial hce))
    (stackCoverAll_append_region F hstk)
    (storeCoverAll_append_region hstc)
    (ContAccounting.of_le hcont
      (fun k => by
        simp only [contOccCfg, contOcc, stackContOcc,
          contOcc_subst0_eq_zero (e := e) (v := .contP S.length) (k := k) (by rfl)]
        omega)
      (fun k => rfl))
    (noConsumedLoc_storeAppend (noConsumedLoc_subETerm _ (fun x =>
      match x with
      | ⟨0, _⟩ => True.intro
      | ⟨i + 1, hi⟩ => absurd hi (by omega)) _ hnc.2))
    (stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeAppend ht) hns)


theorem storeCoverAll_storeUpdate {S : Store} {l : Loc} {v : EVal 0}
    (hS : StoreCoverAll S) (hv : CoverAll S v) :
    StoreCoverAll (storeUpdate S l v) := by
  intro j c cells cell hs hc
  cases hr : S[l.regId]? with
  | none =>
      have hsu : storeUpdate S l v = S := by simp only [storeUpdate, hr]
      rw [hsu] at hs ⊢
      exact hS j c cells cell hs hc
  | some rs =>
    cases rs with
    | freed =>
      have hsu : storeUpdate S l v = S := by simp only [storeUpdate, hr]
      rw [hsu] at hs ⊢
      exact hS j c cells cell hs hc
    | active tys =>
      simp only [storeUpdate, hr] at hs
      by_cases hj : j = l.regId
      · subst hj
        rw [List.getElem?_set_self
          (a := RegionState.active (RCell.withVal tys l.cellId v))
          (by simpa using list_getElem?_some_lt hs)] at hs
        simp only [Option.some.injEq, RegionState.active.injEq] at hs
        subst hs
        by_cases hcl : c = l.cellId
        · subst hcl
          cases hcell : tys[l.cellId]? with
          | none =>
              simp only [RCell.withVal, hcell] at hc
              cases hc
          | some c0 =>
              simp only [RCell.withVal, hcell,
                List.getElem?_set_self (list_getElem?_some_lt hcell)] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              exact (coverAll_storeUpdate (S := S) (l := l) (v := v) v).mpr hv
        · rw [RCell.withVal_getElem?_ne (Ne.symm hcl)] at hc
          exact (coverAll_storeUpdate (S := S) (l := l) (v := v) cell.val).mpr
            (hS l.regId c tys cell hr hc)
      · rw [List.getElem?_set_ne
          (a := RegionState.active (RCell.withVal tys l.cellId v)) (Ne.symm hj)] at hs
        exact (coverAll_storeUpdate (S := S) (l := l) (v := v) cell.val).mpr
          (hS j c cells cell hs hc)

/-- `Step.replaceOk` for the covered configuration typing. -/
theorem step_replaceOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {l : Loc} {vNew w : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hv1 : RTyping ST bound RCtx.empty (.loc l) (.ref l.regId a))
    (hv2 : RTyping ST bound RCtx.empty vNew a)
    (hstack : StackTyping ST bound F a b)
    (hlook : storeLookup S l = .ok w)
    (hacc : LinAccounting S (locOblig S l ++ (valObligs S vNew ++ stackObligs S F)))
    (hcvNew : CoverAll S vNew) (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.replace (.loc l) vNew) F K)
    (_hnc : NoConsumedLoc S (.replace (.loc l) vNew)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val w) F (storeUpdate S l vNew) K) b := by
  have hml : a.modality.lower = .l0 := by
    cases hv1 with
    | rLoc _ _ _ hml _ => exact hml
  obtain ⟨cells0, hst, hcell⟩ :
      ∃ cells, ST[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = some a := by
    cases hv1 with
    | rLoc _ hst hcell _ _ => exact ⟨_, hst, hcell⟩
  have hcw : CoverAll S w := by
    cases hs : S[l.regId]? with
    | none =>
        simp only [storeLookup, hs] at hlook
        cases hlook
    | some rs =>
      cases rs with
      | freed =>
        simp only [storeLookup, hs] at hlook
        cases hlook
      | active cells =>
        cases hc : cells[l.cellId]? with
        | none =>
            simp only [storeLookup, hs, hc] at hlook
            cases hlook
        | some cell =>
            simp only [storeLookup, hs, hc] at hlook
            simp only [LookupResult.ok.injEq] at hlook
            exact hlook ▸ hstc l.regId l.cellId cells cell hs hc
  have hwT : RTyping ST (l.regId + 1) RCtx.empty w a :=
    storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hml) w hlook
  have hcont' : ContAccounting (.val w) F K :=
    ContAccounting.of_le hcont
      (fun k => by
        have hwnil := contOcc_val_nil_of_l0 k (sizeOf w) w rfl hwT hml
        have hvnil := contOcc_val_nil_of_l0 k (sizeOf vNew) vNew rfl hv2 hml
        simp only [contOccCfg, contOcc, hwnil, hvnil]
        omega)
      (fun k => rfl)
  exact ConfigTypingLin.toCov
    (step_replaceOk_lin hle hact hstore hsl hsu hv1 hv2 hstack hlook hacc)
    ((coverAll_storeUpdate (S := S) (l := l) (v := vNew) w).mpr hcw)
    (stackCoverAll_storeUpdate F hstk)
    (storeCoverAll_storeUpdate hstc hcvNew)
    hcont'
    (noConsumedLoc_storeUpdate (t := w)
      (rtyping_val_noConsumedLoc_l0 hwT rfl hml hstore hsl))
    (stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeUpdate ht) hns)


/-- `Step.caseInl` for the covered configuration typing: the accounting half is §10's
    `linAccounting_caseInl_of_cover`, whose `hcover` premise is read off the cover invariant
    by `coverAll_caseInl_hcover`. -/
theorem step_caseInl_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {e1 e2 : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.case (.inl v) e1 e2) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.case (.inl v) e1 e2) ++ stackObligs S F))
    (hcv : CoverAll S (.case (.inl v) e1 e2))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.case (.inl v) e1 e2) F K)
    (hnc : NoConsumedLoc S (.case (.inl v) e1 e2)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 v e1) F S K) b := by
  cases hrt with
  | rCase hv h1 _ hok1 _ =>
      cases hv with
      | rInl hv' _ =>
          have hcase : exprObligs S (.case (.inl v) e1 e2)
              = valObligs S v ++ exprObligs S e1 ++ exprObligs S e2 := by
            rw [exprObligs_case, valObligs_inl]
          rw [hcase] at hacc
          have hcont' : ContAccounting (subst0 v e1) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := _) hv' hok1 k
                simp only [contOccCfg, contOcc, hsub]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk (ST := ST) (bound := bound) (a := a) (b := b)
            hle hact hstore hsl hsu ?_ hstack ?_ ?_ hstk hstc ?_ ?_ hcont'
          · exact rtyping_subst0 h1 rctx_extend_zero hv'
          · exact linAccounting_caseInl_of_cover hacc (coverAll_caseInl_hcover hcv)
              (lin_subst0_perm hstore hsl v e1 hv' hok1)
          · exact coverAll_subst0 v e1 hcv.1 hcv.2.1
          · exact noConsumedLoc_subst0 hnc.1 hnc.2.1
          · exact hns

/-- `Step.caseInr` for the covered configuration typing. -/
theorem step_caseInr_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {e1 e2 : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.case (.inr v) e1 e2) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.case (.inr v) e1 e2) ++ stackObligs S F))
    (hcv : CoverAll S (.case (.inr v) e1 e2))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.case (.inr v) e1 e2) F K)
    (hnc : NoConsumedLoc S (.case (.inr v) e1 e2)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 v e2) F S K) b := by
  cases hrt with
  | rCase hv _ h2 _ hok2 =>
      cases hv with
      | rInr hv' _ =>
          have hcase : exprObligs S (.case (.inr v) e1 e2)
              = valObligs S v ++ exprObligs S e1 ++ exprObligs S e2 := by
            rw [exprObligs_case, valObligs_inr]
          rw [hcase] at hacc
          have hcont' : ContAccounting (subst0 v e2) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := _) hv' hok2 k
                simp only [contOccCfg, contOcc, hsub]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk (ST := ST) (bound := bound) (a := a) (b := b)
            hle hact hstore hsl hsu ?_ hstack ?_ ?_ hstk hstc ?_ ?_ hcont'
          · exact rtyping_subst0 h2 rctx_extend_zero hv'
          · exact linAccounting_caseInr_of_cover hacc (coverAll_caseInr_hcover hcv)
              (lin_subst0_perm hstore hsl v e2 hv' hok2)
          · exact coverAll_subst0 v e2 hcv.1 hcv.2.2.1
          · exact noConsumedLoc_subst0 hnc.1 hnc.2.2
          · exact hns


/-! ### 11.12 Region ownership exclusion, and the region-exit side conditions

`Step.letExit` / `Step.promptReturn` (and their leak traps) need to know that the exiting
region owns no unconsumed linear cell, because `storeFree` filters the ownership list.  The
accounting invariant supplies this: every pending obligation of the configuration lives in a
region below its obligation bound, so a region at or above that bound owns nothing.
-/

/-- `[a] ++ b ++ c` may be reordered to `b ++ a ++ c`. -/
theorem perm_append_swap {α : Type} (a b c : List α) :
    List.Perm (a ++ b ++ c) (b ++ a ++ c) :=
  (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c

/-- **Region ownership exclusion.**  If every owned location lives in a region below
    `bound ≤ i`, then no location of region `i` owns anything.  This is precisely the side
    condition that `coverAll_storeFree_of_noLive` asks for. -/
theorem locOblig_nil_of_oblig_below {S : Store} {O : List Loc} (hacc : LinAccounting S O)
    {bound i : Nat} (hlt : ∀ l ∈ O, l.regId < bound) (hble : bound ≤ i) :
    ∀ l : Loc, l.regId = i → locOblig S l = [] := by
  intro l hl
  have hnotmem : l ∉ O := by
    intro hmem
    have h := hlt l hmem
    omega
  have hnotu : ¬ IsUnconsumedLinR S l := fun hu => hnotmem ((hacc.2 l).mp hu)
  have hlin : locLin S l = false := by
    cases hb : locLin S l with
    | false => rfl
    | true => exact absurd ((locLin_iff S l).mp hb) hnotu
  unfold locOblig
  rw [hlin]

/-- The `letMark` frame's side condition: the region being exited owns nothing.  The value's
    obligations are bounded after strengthening its typing to the frame's own outer bound. -/
theorem noLive_of_letMark {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {F : List Frame} {v : EVal 0} {i : Nat}
    (hle : bound ≤ ST.length) (hrt : RTyping ST bound RCtx.empty (.val v) a)
    (hstack : StackTyping ST bound (.letMark i :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F)) :
    ∀ l : Loc, l.regId = i → locOblig S l = [] := by
  cases hrt with
  | rVal hv =>
      cases hstack with
      | sLetMark hob hilt hfr hAwf htail =>
          refine locOblig_nil_of_oblig_below (bound := _) hacc ?_ (by omega)
          intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact valObligs_oblig_lt
              (rtyping_val_strengthen hv (by omega) hAwf rfl) (by omega) l hl
          · exact stackTyping_oblig_lt htail (by omega) l hl

/-- The `prompt` frame's side condition: the region being closed owns nothing. -/
theorem noLive_of_prompt {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {F : List Frame} {v : EVal 0} {p : Nat}
    (hle : bound ≤ ST.length) (hrt : RTyping ST bound RCtx.empty (.val v) a)
    (hstack : StackTyping ST bound (.prompt p :: F) a b)
    (hacc : LinAccounting S (valObligs S v ++ stackObligs S F)) :
    ∀ l : Loc, l.regId = p → locOblig S l = [] := by
  cases hrt with
  | rVal hv =>
      cases hstack with
      | sPrompt hob hplt hfr hAwf htail =>
          refine locOblig_nil_of_oblig_below (bound := _) hacc ?_ (by omega)
          intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact valObligs_oblig_lt
              (rtyping_val_strengthen hv (by omega) hAwf rfl) (by omega) l hl
          · exact stackTyping_oblig_lt htail (by omega) l hl


/-! ### 11.13 The remaining `_cov` single-step helpers

The ten non-trapping transitions that change neither the store nor the bound are handled
here: the store fields are inherited verbatim, the typing is the substitution/side-condition
replay of `Proofs/Soundness.lean`, and the accounting is `lin_subst0_perm` /
`lin_subst00_perm` transported along `LinAccounting`.
-/

/-- `Step.letPush` for the covered configuration typing: the accounting split is the
    `exprObligs_letReg` / `stackObligs_letCont` reassociation, and the body's branch cover
    becomes the new stack cover. -/
theorem step_letPush_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {e1 : EExpr 0} {e2 : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.letReg e1 e2) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.letReg e1 e2) ++ stackObligs S F))
    (hcv : CoverAll S (.letReg e1 e2))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.letReg e1 e2) F K)
    (hnc : NoConsumedLoc S (.letReg e1 e2)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running e1 (.letCont e2 :: F) S K) b := by
  cases hrt with
  | rLetReg h1 ha hb h2 hok =>
      have hacc' : LinAccounting S (exprObligs S e1 ++ stackObligs S (.letCont e2 :: F)) := by
        rw [exprObligs_letReg, List.append_assoc] at hacc
        exact hacc
      have hcont' : ContAccounting e1 (.letCont e2 :: F) K :=
        ContAccounting.of_le hcont (fun k => by simp only [contOccCfg, contOcc, stackContOcc]; omega)
          (fun k => rfl)
      exact ConfigTypingLinCov.mk hle hact hstore hsl hsu h1
        (.sLetCont ha hb h2 hok hstack) hacc' hcv.1 ⟨hcv.2, hstk⟩ hstc hnc.1 ⟨hnc.2, hns⟩ hcont'

/-- `Step.appBeta` for the covered configuration typing. -/
theorem step_appBeta_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {e : EExpr 1} {v : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.app (.lam e) v) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.app (.lam e) v) ++ stackObligs S F))
    (hcv : CoverAll S (.app (.lam e) v))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.app (.lam e) v) F K)
    (hnc : NoConsumedLoc S (.app (.lam e) v)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 v e) F S K) b := by
  cases hrt with
  | rApp hfun harg =>
      cases hfun with
      | rLam hrle hawf _ hbody hok =>
          have harg' : RTyping ST _ RCtx.empty v _ := rtyping_val_strengthen harg hrle hawf rfl
          have hacc0 : LinAccounting S (exprObligs S e ++ valObligs S v ++ stackObligs S F) := by
            have h := hacc
            rw [exprObligs_app, valObligs_lam] at h
            exact h
          have hperm : List.Perm (exprObligs S (subst0 v e) ++ stackObligs S F)
              (valObligs S v ++ exprObligs S e ++ stackObligs S F) :=
            (lin_subst0_perm hstore hsl v e harg' hok).append_right _
          have hswap : List.Perm (valObligs S v ++ exprObligs S e ++ stackObligs S F)
              (exprObligs S e ++ valObligs S v ++ stackObligs S F) :=
            perm_append_swap _ _ _
          have hargB : RTyping ST bound RCtx.empty v _ := rtyping_weaken_bound harg' hrle
          have hcont' : ContAccounting (subst0 v e) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := _) hargB hok k
                simp only [contOccCfg, contOcc, hsub]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk hle hact hstore hsl hsu ?_ hstack ?_
            (coverAll_subst0 v e hcv.2 hcv.1) hstk hstc ?_ ?_ hcont'
          · exact rtyping_weaken_bound
              (rtyping_subst0 hbody rctx_extend_zero harg') hrle
          · exact linAccounting_perm hacc0 (hperm.trans hswap).symm
          · exact noConsumedLoc_subst0 hnc.2 hnc.1
          · exact hns

/-- `Step.splitPair` for the covered configuration typing. -/
theorem step_splitPair_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v1 v2 : EVal 0} {e : EExpr 2}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.split (.pair v1 v2) e) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.split (.pair v1 v2) e) ++ stackObligs S F))
    (hcv : CoverAll S (.split (.pair v1 v2) e))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.split (.pair v1 v2) e) F K)
    (hnc : NoConsumedLoc S (.split (.pair v1 v2) e)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst00 v1 v2 e) F S K) b := by
  cases hrt with
  | rSplit hv hbody hbind =>
      cases hv with
      | rPair hv1 hv2 =>
          have hacc0 : LinAccounting S
              (valObligs S v1 ++ valObligs S v2 ++ exprObligs S e ++ stackObligs S F) := by
            have h := hacc
            rw [exprObligs_split, valObligs_pair] at h
            exact h
          have hperm : List.Perm (exprObligs S (subst00 v1 v2 e) ++ stackObligs S F)
              (valObligs S v1 ++ valObligs S v2 ++ exprObligs S e ++ stackObligs S F) :=
            (lin_subst00_perm hstore hsl v1 v2 e hv1 hv2 hbind).append_right _
          have hcont' : ContAccounting (subst00 v1 v2 e) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hsub := contOcc_subst00_eq (ST := ST) (bound := bound)
                  (a1 := _) (a2 := _) hv1 hv2 hbind k
                simp only [contOccCfg, contOcc, hsub]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (rtyping_subst00 hbody hv1 hv2) hstack ?_
            (coverAll_subst00 v1 v2 e hcv.1.1 hcv.1.2 hcv.2) hstk hstc ?_ ?_ hcont'
          · exact linAccounting_perm hacc0 hperm.symm
          · exact noConsumedLoc_subst00 hnc.1.1 hnc.1.2 hnc.2
          · exact hns

/-- `Step.unrollRoll` for the covered configuration typing. -/
theorem step_unrollRoll_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {v : EVal 0} {e : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.unroll (.roll v) e) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.unroll (.roll v) e) ++ stackObligs S F))
    (hcv : CoverAll S (.unroll (.roll v) e))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.unroll (.roll v) e) F K)
    (hnc : NoConsumedLoc S (.unroll (.roll v) e)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 v e) F S K) b := by
  cases hrt with
  | rUnroll hv _ hbody hok =>
      cases hv with
      | rRoll hv' =>
          have hacc0 : LinAccounting S (valObligs S v ++ exprObligs S e ++ stackObligs S F) := by
            have h := hacc
            rw [exprObligs_unroll, valObligs_roll] at h
            exact h
          have hperm : List.Perm (exprObligs S (subst0 v e) ++ stackObligs S F)
              (valObligs S v ++ exprObligs S e ++ stackObligs S F) :=
            (lin_subst0_perm hstore hsl v e hv' hok).append_right _
          have hcont' : ContAccounting (subst0 v e) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := _) hv' hok k
                simp only [contOccCfg, contOcc, hsub]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (rtyping_subst0 hbody rctx_extend_zero hv') hstack ?_
            (coverAll_subst0 v e (hcv.1 : CoverAll S v) hcv.2) hstk hstc ?_ ?_ hcont'
          · exact linAccounting_perm hacc0 hperm.symm
          · exact noConsumedLoc_subst0 hnc.1 hnc.2
          · exact hns

/-- `Step.withAlgPassEnter` for the covered configuration typing. -/
theorem step_withAlgPassEnter_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell}
    {bound : Nat} {a b : RTy} {F : List Frame} {vAlg : EVal 0} {e : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.withAlgPass vAlg e) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.withAlgPass vAlg e) ++ stackObligs S F))
    (hcv : CoverAll S (.withAlgPass vAlg e))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.withAlgPass vAlg e) F K)
    (hnc : NoConsumedLoc S (.withAlgPass vAlg e)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 vAlg e) F S K) b := by
  cases hrt with
  | rWithAlgPass hvAlg hbody hok =>
      have hacc0 : LinAccounting S (valObligs S vAlg ++ exprObligs S e ++ stackObligs S F) := by
        have h := hacc
        rw [exprObligs_withAlgPass] at h
        exact h
      have hperm : List.Perm (exprObligs S (subst0 vAlg e) ++ stackObligs S F)
          (valObligs S vAlg ++ exprObligs S e ++ stackObligs S F) :=
        (lin_subst0_perm hstore hsl vAlg e hvAlg hok).append_right _
      have hcont' : ContAccounting (subst0 vAlg e) F K :=
        ContAccounting.of_le hcont
          (fun k => by
            have hsub := contOcc_subst0_eq (ST := ST) (bound := bound) (a := _) hvAlg hok k
            simp only [contOccCfg, contOcc, hsub]
            omega)
          (fun k => rfl)
      refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
        (rtyping_subst0 hbody rctx_extend_zero hvAlg) hstack ?_
        (coverAll_subst0 vAlg e hcv.1 hcv.2) hstk hstc ?_ ?_ hcont'
      · exact linAccounting_perm hacc0 hperm.symm
      · exact noConsumedLoc_subst0 hnc.1 hnc.2
      · exact hns

/-- `Step.resumeContD` for the covered configuration typing: the continuation handle owns no
    linear obligation, so the accounting loses nothing. -/
theorem step_resumeContD_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {k : ContId} {beta : ActionId} {v : EVal 0}
    {cell : ContCell}
    [hTab : ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.resume (.contD k) beta v) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.resume (.contD k) beta v) ++ stackObligs S F))
    (hcv : CoverAll S (.resume (.contD k) beta v))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hkc : K[k]? = some cell) (hused : cell.used = false)
    (hcont : ContAccounting (.resume (.contD k) beta v) F K)
    (hnc : NoConsumedLoc S (.resume (.contD k) beta v))
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov
      (.running (.val v) (contSliceOf K k ++ F) S (contMarkUsed K k)) b := by
  cases hrt with
  | rResume _ hv =>
      have hacc0 : LinAccounting S
          (valObligs S (.contD k) ++ valObligs S v ++ stackObligs S F) := hacc
      have hkv : valObligs S (.contD k : EVal 0) = ([] : List Loc) := rfl
      rw [hkv, List.nil_append] at hacc0
      have hsliceNil : stackObligs S (contSliceOf K k) = [] := contSliceOf_lin hTab k S
      have hstackAcc : stackObligs S (contSliceOf K k ++ F) = stackObligs S F := by
        rw [stackObligs_append, hsliceNil, List.nil_append]
      have hacc1 : LinAccounting S (valObligs S v ++ stackObligs S (contSliceOf K k ++ F)) := by
        rw [hstackAcc]
        exact hacc0
      haveI : ContTableOk (contMarkUsed K k) := contTableOk_markUsed hTab k
      have hsliceCov : StackCoverAll S (contSliceOf K k) := by
        unfold contSliceOf
        cases hkc' : K[k]? with
        | none => exact trivial
        | some cell' => exact hTab.cover S k cell' hkc'
      have hslice : contSliceOf K k = cell.slice := by
        unfold contSliceOf
        rw [hkc]
      have hsliceNC : StackNoConsumedLoc S (contSliceOf K k) := by
        unfold contSliceOf
        cases hkc' : K[k]? with
        | none => exact trivial
        | some cell' => exact hTab.freshLoc S k cell' hkc'
      have hnc' : NoConsumedLoc S (.val v) := hnc.2
      have hns' : StackNoConsumedLoc S (contSliceOf K k ++ F) :=
        stackNoConsumedLoc_append hsliceNC hns
      have hmark := cellsContOcc_mark K hkc hused
      have hcont' : ContAccounting (.val v) (contSliceOf K k ++ F) (contMarkUsed K k) := by
        refine ⟨fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          have hbudget := hcont.budget j
          rw [contUsedFlag_eq_one_of_false hkc hused] at hbudget
          unfold contOccCfg at hbudget
          rw [hmark j] at hbudget
          rw [contUsedFlag_mark_self hkc]
          rw [hslice]
          have hres : contOcc j (.resume (.contD j) beta v) = 1 + contOcc j v := by
            simp [contOcc]
          rw [hres] at hbudget
          simp only [contOccCfg, contOcc, stackContOcc_append]
          omega
        · have hbudget := hcont.budget j
          unfold contOccCfg at hbudget
          rw [hmark j] at hbudget
          rw [contUsedFlag_mark_ne hkc hjk]
          rw [hslice]
          have hresne : contOcc j (.resume (.contD k) beta v) = contOcc j v := by
            simp [contOcc, Ne.symm hjk]
          rw [hresne] at hbudget
          simp only [contOccCfg, contOcc, stackContOcc_append]
          omega
      exact ConfigTypingLinCov.mk hle hact hstore hsl hsu (RTyping.rVal hv)
        ((contSliceOf_ctx hTab k) ST bound F b hstack) hacc1
        (coverAll_store_irrel v hcv.2)
        (stackCoverAll_append_intro S (contSliceOf K k) F hsliceCov hstk)
        hstc hnc' hns' hcont'

/-- `Step.captureOk` for the covered configuration typing.  The capture state supplies the
    two static facts the transition needs (the below-prompt stack accepts the fresh handle and
    the above-prompt slice is a well-formed `unit`-context); the accounting moves one handle
    occurrence from the captured stack into the fresh cell. -/
theorem step_captureOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {b : RTy} {F : List Frame}
    [hTab : ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hpos : 0 < bound)
    (hstack : StackTyping ST bound (contSplit F).2 (.contD K.length .unit) b)
    (hslice : ContSliceOk (contSplit F).1)
    (hacc : LinAccounting S (stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.capture) F K)
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov
      (.running (.val (.contD K.length)) (contSplit F).2 S (contAlloc K (contSplit F).1)) b := by
  have hF := contSplit_append F
  have hsliceNil : stackObligs S (contSplit F).1 = [] := hslice.2.2.1 S
  have hns2 : StackNoConsumedLoc S (contSplit F).2 := by
    rw [← hF] at hns
    exact stackNoConsumedLoc_drop hns
  have hacc' : LinAccounting S (stackObligs S (contSplit F).2) := by
    have h := hacc
    rw [← hF, stackObligs_append, hsliceNil, List.nil_append] at h
    exact h
  have hstackCov : StackCoverAll S (contSplit F).2 := by
    rw [← hF] at hstk
    exact stackCoverAll_append_right S _ _ hstk
  haveI : ContTableOk (contAlloc K (contSplit F).1) := contTableOk_alloc hTab hslice
  have hnone : K[K.length]? = none := List.getElem?_eq_none (by omega)
  have hbudget0 := hcont.budget K.length
  rw [contUsedFlag_eq_zero_of_none hnone] at hbudget0
  have hsF0 : stackContOcc K.length F = 0 := by
    unfold contOccCfg at hbudget0
    simp only [contOcc, Nat.zero_add] at hbudget0
    omega
  have hcK0 : cellsContOcc K.length K = 0 := by
    unfold contOccCfg at hbudget0
    simp only [contOcc, Nat.zero_add] at hbudget0
    omega
  have hFj : ∀ j, stackContOcc j F
      = stackContOcc j (contSplit F).1 + stackContOcc j (contSplit F).2 := by
    intro j
    rw [show stackContOcc j F
        = stackContOcc j ((contSplit F).1 ++ (contSplit F).2) from by rw [hF]]
    rw [stackContOcc_append]
  have hcont' :
      ContAccounting (.val (.contD K.length)) (contSplit F).2 (contAlloc K (contSplit F).1) := by
    refine ⟨fun j => ?_⟩
    by_cases hj : j = K.length
    · subst hj
      rw [contUsedFlag_alloc_self]
      unfold contOccCfg
      simp only [contOcc]
      rw [cellsContOcc_alloc]
      have hif : (if True then 1 else 0) = 1 := rfl
      rw [hif]
      have hsFsum : stackContOcc K.length (contSplit F).1
          + stackContOcc K.length (contSplit F).2 = 0 := by
        rw [← hFj K.length]
        exact hsF0
      omega
    · have hne : K.length ≠ j := Ne.symm hj
      rw [contUsedFlag_alloc_ne K _ hj]
      have hle' : contOccCfg j (.val (.contD K.length)) (contSplit F).2
            (contAlloc K (contSplit F).1)
          ≤ contOccCfg j (.capture) F K := by
        unfold contOccCfg
        simp only [contOcc, Nat.zero_add]
        rw [show (if K.length = j then 1 else 0) = 0 by simp [hne]]
        rw [cellsContOcc_alloc]
        have hFjj := hFj j
        omega
      exact Nat.le_trans hle' (hcont.budget j)
  exact ConfigTypingLinCov.mk hle hact hstore hsl hsu (.rVal (.rContD hpos)) hstack hacc'
    (by simp [CoverCfgAll, CoverAll]) hstackCov hstc trivial hns2 hcont'

/-- `Step.getOk` for the covered configuration typing: the read-back payload is a droppable
    stored value, so it owns nothing, and the store cover supplies its branch cover. -/
theorem step_getOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {l : Loc} {v : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.get (.loc l)) a)
    (hstack : StackTyping ST bound F a b)
    (hlook : storeLookup S l = .ok v)
    (hacc : LinAccounting S (exprObligs S (n := 0) (.get (.loc l)) ++ stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.get (.loc l)) F K)
    (_hnc : NoConsumedLoc S (n := 0) (.get (.loc l))) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val v) F S K) b := by
  cases hrt with
  | rGet hv =>
      cases hv with
      | rLoc hlt hst hcell hml hwf =>
          have hvT : RTyping ST (l.regId + 1) RCtx.empty v a :=
            storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hml) v hlook
          have hnil : valObligs S v = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf v) v rfl hvT hml
          have hloc : locOblig S l = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf (.loc l : EVal 0)) (.loc l) rfl
              (RTyping.rLoc (Γ := RCtx.empty) hlt hst hcell hml hwf) (a := .ref l.regId a) rfl
          have hcvv : CoverAll S v := by
            obtain ⟨cells', cell', hs', hc', hval'⟩ := storeLookup_ok_inv hlook
            rw [← hval']
            exact hstc l.regId l.cellId cells' cell' hs' hc'
          have hacc0 : LinAccounting S (locOblig S l ++ stackObligs S F) := hacc
          rw [hloc, List.nil_append] at hacc0
          have hacc' : LinAccounting S (valObligs S v ++ stackObligs S F) := by
            rw [hnil, List.nil_append]
            exact hacc0
          have hcont' : ContAccounting (.val v) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hvnil := contOcc_val_nil_of_l0 k (sizeOf v) v rfl hvT hml
                simp only [contOccCfg, contOcc, hvnil]
                omega)
              (fun k => rfl)
          exact ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (RTyping.rVal (rtyping_weaken_bound hvT (by omega))) hstack hacc' hcvv hstk hstc
            (rtyping_val_noConsumedLoc_l0 (t := v) hvT rfl hml hstore hsl) hns hcont'

/-- `Step.projRefFst` for the covered configuration typing. -/
theorem step_projRefFst_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a1 b : RTy} {F : List Frame} {l : Loc} {v1 v2 : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.projRef true (.loc l)) a1)
    (hstack : StackTyping ST bound F a1 b)
    (hlook : storeLookup S l = .ok (.pair v1 v2))
    (hacc : LinAccounting S (exprObligs S (n := 0) (.projRef true (.loc l)) ++ stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.projRef true (.loc l)) F K)
    (_hnc : NoConsumedLoc S (n := 0) (.projRef true (.loc l)))
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val v1) F S K) b := by
  cases hrt with
  | rProjRefFst hv =>
      cases hv with
      | rLoc hlt hst hcell hml hwf =>
          have hvpair : RTyping ST (l.regId + 1) RCtx.empty (.pair v1 v2) _ :=
            storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hml) _ hlook
          obtain ⟨w1, w2, hw, hv1, _⟩ := rtyping_empty_pair_inv hvpair
          cases hw
          have ha1 : a1.modality.lower = .l0 := (rty_modality_prod_l0 hml).1
          have hv1' : RTyping ST bound RCtx.empty v1 a1 := rtyping_weaken_bound hv1 (by omega)
          have hnil : valObligs S v1 = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf v1) v1 rfl hv1' ha1
          have hloc : locOblig S l = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf (.loc l : EVal 0)) (.loc l) rfl
              (RTyping.rLoc (Γ := RCtx.empty) hlt hst hcell hml hwf) rfl
          have hcvr : CoverAll S (.pair v1 v2) := by
            obtain ⟨cells', cell', hs', hc', hval'⟩ := storeLookup_ok_inv hlook
            rw [← hval']
            exact hstc l.regId l.cellId cells' cell' hs' hc'
          have hacc0 : LinAccounting S (locOblig S l ++ stackObligs S F) := hacc
          rw [hloc, List.nil_append] at hacc0
          have hacc' : LinAccounting S (valObligs S v1 ++ stackObligs S F) := by
            rw [hnil, List.nil_append]
            exact hacc0
          have hcont' : ContAccounting (.val v1) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hvnil := contOcc_val_nil_of_l0 k (sizeOf v1) v1 rfl hv1' ha1
                simp only [contOccCfg, contOcc, hvnil]
                omega)
              (fun k => rfl)
          exact ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (RTyping.rVal hv1') hstack hacc' hcvr.1 hstk hstc
            (rtyping_val_noConsumedLoc_l0 (t := v1) hv1' rfl ha1 hstore hsl) hns hcont'

/-- `Step.projRefSnd` for the covered configuration typing. -/
theorem step_projRefSnd_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a2 b : RTy} {F : List Frame} {l : Loc} {v1 v2 : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.projRef false (.loc l)) a2)
    (hstack : StackTyping ST bound F a2 b)
    (hlook : storeLookup S l = .ok (.pair v1 v2))
    (hacc : LinAccounting S (exprObligs S (n := 0) (.projRef false (.loc l)) ++ stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.projRef false (.loc l)) F K)
    (_hnc : NoConsumedLoc S (n := 0) (.projRef false (.loc l)))
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val v2) F S K) b := by
  cases hrt with
  | rProjRefSnd hv =>
      cases hv with
      | rLoc hlt hst hcell hml hwf =>
          have hvpair : RTyping ST (l.regId + 1) RCtx.empty (.pair v1 v2) _ :=
            storeOk_lookup_typing hstore hst hcell (isLinRes_false_of_l0 hml) _ hlook
          obtain ⟨w1, w2, hw, _, hv2⟩ := rtyping_empty_pair_inv hvpair
          cases hw
          have ha2 : a2.modality.lower = .l0 := (rty_modality_prod_l0 hml).2
          have hv2' : RTyping ST bound RCtx.empty v2 a2 := rtyping_weaken_bound hv2 (by omega)
          have hnil : valObligs S v2 = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf v2) v2 rfl hv2' ha2
          have hloc : locOblig S l = [] :=
            valObligs_nil_of_l0 hstore hsl (sizeOf (.loc l : EVal 0)) (.loc l) rfl
              (RTyping.rLoc (Γ := RCtx.empty) hlt hst hcell hml hwf) rfl
          have hcvr : CoverAll S (.pair v1 v2) := by
            obtain ⟨cells', cell', hs', hc', hval'⟩ := storeLookup_ok_inv hlook
            rw [← hval']
            exact hstc l.regId l.cellId cells' cell' hs' hc'
          have hacc0 : LinAccounting S (locOblig S l ++ stackObligs S F) := hacc
          rw [hloc, List.nil_append] at hacc0
          have hacc' : LinAccounting S (valObligs S v2 ++ stackObligs S F) := by
            rw [hnil, List.nil_append]
            exact hacc0
          have hcont' : ContAccounting (.val v2) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                have hvnil := contOcc_val_nil_of_l0 k (sizeOf v2) v2 rfl hv2' ha2
                simp only [contOccCfg, contOcc, hvnil]
                omega)
              (fun k => rfl)
          exact ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (RTyping.rVal hv2') hstack hacc' hcvr.2 hstk hstc
            (rtyping_val_noConsumedLoc_l0 (t := v2) hv2' rfl ha2 hstore hsl) hns hcont'


/-! ### 11.14 The closing (trapping) transitions

Five transitions end in a trap.  Three of them are excluded by the store invariants
(`StoreOk` for a dangling read, `FreshK` for a continuation re-entry) and two by the
accounting plus the obligation bounds (the region-exit leak traps).
-/

/-- `Step.getDangled` is excluded by `StoreOk`: a well-typed location reads back. -/
theorem step_getDangled_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {l : Loc} (hstore : StoreOk ST S)
    [ContTableOk K]
    (hrt : RTyping ST bound RCtx.empty (.get (.loc l)) a)
    (hlook : storeLookup S l = .freed ∨ storeLookup S l = .oob) :
    ConfigTypingLinCov (.trapped .dangled) b := by
  exfalso
  cases hrt with
  | rGet hv =>
      cases hv with
      | rLoc _ hst hcell _ _ =>
          obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
          rw [hw] at hlook
          rcases hlook with h | h <;> cases h

/-- `Step.replaceDangled` is excluded by `StoreOk`. -/
theorem step_replaceDangled_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {l : Loc} {vNew : EVal 0} (hstore : StoreOk ST S)
    [ContTableOk K]
    (hrt : RTyping ST bound RCtx.empty (.replace (.loc l) vNew) a)
    (hlook : storeLookup S l = .freed ∨ storeLookup S l = .oob) :
    ConfigTypingLinCov (.trapped .dangled) b := by
  exfalso
  cases hrt with
  | rReplace hv1 _ =>
      cases hv1 with
      | rLoc _ hst hcell _ _ =>
          obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
          rw [hw] at hlook
          rcases hlook with h | h <;> cases h

/-- `Step.letExitLeaked` is excluded: the accounting plus the obligation bound leaves the
    exiting region without an unconsumed linear cell. -/
theorem step_letExitLeaked_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {F : List Frame} {v : EVal 0} {i : Nat} {cells : List RCell}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hrt : RTyping ST bound RCtx.empty (.val v) a)
    (hstack : StackTyping ST bound (.letMark i :: F) a b)
    (hacc : LinAccounting S (exprObligs S (.val v) ++ stackObligs S (.letMark i :: F)))
    (hlook : S[i]? = some (.active cells)) (hleak : hasUnconsumedLinR cells = true) :
    ConfigTypingLinCov (.trapped .leaked) b := by
  exfalso
  cases hrt with
  | rVal hv =>
      cases hstack with
      | sLetMark hob hilt hfr hAwf htail =>
          have hacc' : LinAccounting S (valObligs S v ++ stackObligs S F) := hacc
          have hno : ∀ l ∈ valObligs S v ++ stackObligs S F, l.regId ≠ i := by
            intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · have hlt := valObligs_oblig_lt
                (rtyping_val_strengthen hv (by omega) hAwf rfl) (by omega) l hl
              omega
            · have hlt := stackTyping_oblig_lt htail (by omega) l hl
              omega
          have hclean := linAccounting_region_clean hacc' hno hlook
          rw [hclean] at hleak
          cases hleak

/-- `Step.promptReturnLeaked` is excluded, symmetrically. -/
theorem step_promptReturnLeaked_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {F : List Frame} {v : EVal 0} {p : Nat} {cells : List RCell}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hrt : RTyping ST bound RCtx.empty (.val v) a)
    (hstack : StackTyping ST bound (.prompt p :: F) a b)
    (hacc : LinAccounting S (exprObligs S (.val v) ++ stackObligs S (.prompt p :: F)))
    (hlook : S[p]? = some (.active cells)) (hleak : hasUnconsumedLinR cells = true) :
    ConfigTypingLinCov (.trapped .leaked) b := by
  exfalso
  cases hrt with
  | rVal hv =>
      cases hstack with
      | sPrompt hob hplt hfr hAwf htail =>
          have hacc' : LinAccounting S (valObligs S v ++ stackObligs S F) := hacc
          have hno : ∀ l ∈ valObligs S v ++ stackObligs S F, l.regId ≠ p := by
            intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · have hlt := valObligs_oblig_lt
                (rtyping_val_strengthen hv (by omega) hAwf rfl) (by omega) l hl
              omega
            · have hlt := stackTyping_oblig_lt htail (by omega) l hl
              omega
          have hclean := linAccounting_region_clean hacc' hno hlook
          rw [hclean] at hleak
          cases hleak


/-! ### 11.16 Linear allocation: transporting the invariants across `storeAllocLinear`

`Step.allocLinOk` appends one fresh `l1` cell at the end of an active region `r < bound`
(the rule `RTyping.rAllocLin` types the allocation at `.linRes r`).  Every field of
`ConfigTypingLinCov` has to be transported across that append:

* the accounting gains exactly the fresh location (`linAccounting_alloc`);
* the stack and store cover, and the stack's obligation list, are unchanged **because no
  typed term can mention the fresh location**: its cell index is the region's current cell
  count, which `StoreOk` pins to the store-typing length, so `rLoc` / `rLinLoc` cannot type
  a reference to it (`avoidLoc_of_rtyping`).

`AvoidLoc p t` is the syntactic "`t` mentions no location `p`" predicate that makes the
obligation function blind to the append (`termObligsσ_alloc_eq`), and
`coverAll_alloc_lin` lifts that blindness to the branch-cover predicate. -/

theorem getElem?_append_singleton_ne {cells : List RCell} {cell : RCell} {c : Nat}
    (h : c ≠ cells.length) : (cells ++ [cell])[c]? = cells[c]? := by
  rcases Nat.lt_or_ge c cells.length with hlt | hge
  · rw [List.getElem?_append_left hlt]
  · have h1 : ([cell] : List RCell).length ≤ c - cells.length := by
      simp only [List.length_singleton]; omega
    have h2 : cells.length ≤ c := by omega
    rw [List.getElem?_append_right h2, List.getElem?_eq_none h1,
      List.getElem?_eq_none h2]

theorem locLin_storeAllocLinear_eq {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) {l : Loc} (hne : l ≠ ⟨r, cells.length⟩) :
    locLin (storeAllocLinear S r) l = locLin S l := by
  by_cases hreg : l.regId = r
  · have hcne : l.cellId ≠ cells.length := by
      intro hc
      apply hne
      cases l with
      | mk rid cid => simp_all
    have hS' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
      storeAllocLinear_getElem?_self hs
    have hkey : (cells ++ [linCell])[l.cellId]? = cells[l.cellId]? :=
      getElem?_append_singleton_ne hcne
    simp only [locLin, hreg, hS', hs, hkey]
  · have hS' : (storeAllocLinear S r)[l.regId]? = S[l.regId]? :=
      storeAllocLinear_getElem?_ne (Ne.symm hreg)
    simp only [locLin, hS']

theorem locOblig_storeAllocLinear_eq {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) {l : Loc} (hne : l ≠ ⟨r, cells.length⟩) :
    locOblig (storeAllocLinear S r) l = locOblig S l := by
  unfold locOblig
  rw [locLin_storeAllocLinear_eq hs hne]

theorem locOblig_storeAllocLinear_self {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) :
    locOblig (storeAllocLinear S r) ⟨r, cells.length⟩ = [⟨r, cells.length⟩] := by
  have hS' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
    storeAllocLinear_getElem?_self hs
  have hcell : (cells ++ [linCell])[cells.length]? = some linCell :=
    list_getElem?_append_singleton_self cells linCell
  unfold locOblig locLin
  simp only [hS', hcell]
  rfl

/-- `AvoidLoc p t`: the term `t` mentions no location `p` anywhere. -/
def AvoidLoc (p : Loc) : {n : Nat} → {s : TermSort} → ETerm s n → Prop
  | _, _, .var _        => True
  | _, _, .unit         => True
  | _, _, .loc l        => l ≠ p
  | _, _, .lam e        => AvoidLoc p e
  | _, _, .recLam _     => True
  | _, _, .capture      => True
  | _, _, .pair v1 v2   => AvoidLoc p v1 ∧ AvoidLoc p v2
  | _, _, .inl v        => AvoidLoc p v
  | _, _, .inr v        => AvoidLoc p v
  | _, _, .roll v       => AvoidLoc p v
  | _, _, .algPass      => True
  | _, _, .algAct       => True
  | _, _, .contP _      => True
  | _, _, .contD _      => True
  | _, _, .val v        => AvoidLoc p v
  | _, _, .app v1 v2    => AvoidLoc p v1 ∧ AvoidLoc p v2
  | _, _, .letReg e1 e2 => AvoidLoc p e1 ∧ AvoidLoc p e2
  | _, _, .split v e    => AvoidLoc p v ∧ AvoidLoc p e
  | _, _, .case v e1 e2 => AvoidLoc p v ∧ AvoidLoc p e1 ∧ AvoidLoc p e2
  | _, _, .unroll v e   => AvoidLoc p v ∧ AvoidLoc p e
  | _, _, .fix v        => AvoidLoc p v
  | _, _, .absurd v     => AvoidLoc p v
  | _, _, .borReg _ e   => AvoidLoc p e
  | _, _, .refNew _ v     => AvoidLoc p v
  | _, _, .get v        => AvoidLoc p v
  | _, _, .replace v1 v2 => AvoidLoc p v1 ∧ AvoidLoc p v2
  | _, _, .projRef _ v  => AvoidLoc p v
  | _, _, .withAlgPass v e => AvoidLoc p v ∧ AvoidLoc p e
  | _, _, .withAlgAct v e  => AvoidLoc p v ∧ AvoidLoc p e
  | _, _, .resume vK _ v => AvoidLoc p vK ∧ AvoidLoc p v
  | _, _, .allocLin _   => True
  | _, _, .consumeLin v => AvoidLoc p v

/-- A term that avoids the fresh location is blind to the append. -/
theorem termObligsσ_alloc_eq {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) {p : Loc} (hp : p = ⟨r, cells.length⟩) :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      AvoidLoc p t → termObligsσ (storeAllocLinear S r) σ t = termObligsσ S σ t
  | _, _, .var _, _, _ => rfl
  | _, _, .unit, _, _ => rfl
  | _, _, .loc l, _, hl => by
      have hl' : l ≠ ⟨r, cells.length⟩ := fun h => hl (h.trans hp.symm)
      exact locOblig_storeAllocLinear_eq hs hl'
  | _, _, .lam e, σ, h => termObligsσ_alloc_eq hs hp e (liftOblig σ) h
  | _, _, .recLam _, _, _ => rfl
  | _, _, .pair v1 v2, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v1
            ++ termObligsσ (storeAllocLinear S r) σ v2
          = termObligsσ S σ v1 ++ termObligsσ S σ v2
      rw [termObligsσ_alloc_eq hs hp v1 σ h1, termObligsσ_alloc_eq hs hp v2 σ h2]
  | _, _, .inl v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .inr v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .roll v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .algPass, _, _ => rfl
  | _, _, .algAct, _, _ => rfl
  | _, _, .contP _, _, _ => rfl
  | _, _, .contD _, _, _ => rfl
  | _, _, .capture, _, _ => rfl
  | _, _, .val v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .app v1 v2, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v1
            ++ termObligsσ (storeAllocLinear S r) σ v2
          = termObligsσ S σ v1 ++ termObligsσ S σ v2
      rw [termObligsσ_alloc_eq hs hp v1 σ h1, termObligsσ_alloc_eq hs hp v2 σ h2]
  | _, _, .letReg e1 e2, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ e1
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e2
          = termObligsσ S σ e1 ++ termObligsσ S (liftOblig σ) e2
      rw [termObligsσ_alloc_eq hs hp e1 σ h1,
        termObligsσ_alloc_eq hs hp e2 (liftOblig σ) h2]
  | _, _, .split v e, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v
            ++ termObligsσ (storeAllocLinear S r) (liftOblig (liftOblig σ)) e
          = termObligsσ S σ v ++ termObligsσ S (liftOblig (liftOblig σ)) e
      rw [termObligsσ_alloc_eq hs hp v σ h1,
        termObligsσ_alloc_eq hs hp e (liftOblig (liftOblig σ)) h2]
  | _, _, .case v e1 e2, σ, h => by
      obtain ⟨h1, h2, h3⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e1
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e2
          = termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e1
            ++ termObligsσ S (liftOblig σ) e2
      rw [termObligsσ_alloc_eq hs hp v σ h1,
        termObligsσ_alloc_eq hs hp e1 (liftOblig σ) h2,
        termObligsσ_alloc_eq hs hp e2 (liftOblig σ) h3]
  | _, _, .unroll v e, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e
          = termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
      rw [termObligsσ_alloc_eq hs hp v σ h1,
        termObligsσ_alloc_eq hs hp e (liftOblig σ) h2]
  | _, _, .fix v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .absurd v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .borReg x e, σ, h => by
      show σ x ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e
          = σ x ++ termObligsσ S (liftOblig σ) e
      rw [termObligsσ_alloc_eq hs hp e (liftOblig σ) h]
  | _, _, .refNew _ v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .get v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .replace v1 v2, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v1
            ++ termObligsσ (storeAllocLinear S r) σ v2
          = termObligsσ S σ v1 ++ termObligsσ S σ v2
      rw [termObligsσ_alloc_eq hs hp v1 σ h1, termObligsσ_alloc_eq hs hp v2 σ h2]
  | _, _, .projRef _ v, σ, h => termObligsσ_alloc_eq hs hp v σ h
  | _, _, .withAlgPass v e, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e
          = termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
      rw [termObligsσ_alloc_eq hs hp v σ h1,
        termObligsσ_alloc_eq hs hp e (liftOblig σ) h2]
  | _, _, .withAlgAct v e, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ v
            ++ termObligsσ (storeAllocLinear S r) (liftOblig σ) e
          = termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e
      rw [termObligsσ_alloc_eq hs hp v σ h1,
        termObligsσ_alloc_eq hs hp e (liftOblig σ) h2]
  | _, _, .resume vK _ v, σ, h => by
      obtain ⟨h1, h2⟩ := h
      show termObligsσ (storeAllocLinear S r) σ vK
            ++ termObligsσ (storeAllocLinear S r) σ v
          = termObligsσ S σ vK ++ termObligsσ S σ v
      rw [termObligsσ_alloc_eq hs hp vK σ h1, termObligsσ_alloc_eq hs hp v σ h2]
  | _, _, .allocLin _, _, _ => rfl
  | _, _, .consumeLin v, σ, h => termObligsσ_alloc_eq hs hp v σ h

/-- Out-of-range facts survive the `withAlgAct` store splicing (`ST.take bound ++ [·]`). -/
theorem out_of_range_take_append {ST : StoreTy} {bound : Nat} {p : Loc}
    (hble : bound ≤ ST.length)
    (hout : ∀ (tys : List RTy), ST[p.regId]? = some (.active tys) → tys.length ≤ p.cellId) :
    ∀ (tys : List RTy),
      (ST.take bound ++ [RegTy.active []])[p.regId]? = some (.active tys) →
        tys.length ≤ p.cellId := by
  intro tys hget
  by_cases hlt : p.regId < bound
  · rw [List.getElem?_append_left (by rw [List.length_take]; omega)] at hget
    rw [List.getElem?_take] at hget
    simp only [hlt, ite_true] at hget
    exact hout tys hget
  · by_cases heq : p.regId = bound
    · subst heq
      rw [List.getElem?_append_right (by rw [List.length_take]; omega),
        List.length_take, Nat.min_eq_left hble, Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq, RegTy.active.injEq] at hget
      subst hget
      simp
    · have hgt : bound < p.regId := by omega
      rw [List.getElem?_append_right (by rw [List.length_take]; omega),
        List.length_take, Nat.min_eq_left hble] at hget
      have hnone : ([RegTy.active []] : StoreTy)[p.regId - bound]? = none := by
        rw [List.getElem?_eq_none]
        simp only [List.length_singleton]
        omega
      rw [hnone] at hget
      cases hget

/-- No typed term mentions a location whose cell index is out of range: `rLoc` / `rLinLoc`
    can only type a cell that the store typing actually holds. -/
theorem avoidLoc_of_rtyping :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) {ST : StoreTy} {bound : Nat} {Γ : RCtx n}
      {a : RTy} {p : Loc},
      bound ≤ ST.length →
      (∀ (tys : List RTy), ST[p.regId]? = some (.active tys) → tys.length ≤ p.cellId) →
      RTyping ST bound Γ t a → AvoidLoc p t
  | _, _, .var _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .unit, _, _, _, _, _, _, _, _ => trivial
  | _, _, .algPass, _, _, _, _, _, _, _, _ => trivial
  | _, _, .algAct, _, _, _, _, _, _, _, _ => trivial
  | _, _, .contP _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .contD _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .allocLin _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .consumeLin v, _, _, _, _, _, hble, hout, h => by
      cases h with
      | rConsumeLin hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .fix v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rFix hrec hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .refNew _ v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rRefNew hlt hst hlin hawf hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .loc l, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rLoc hlt hst hcell hlin hwf =>
          rename_i cellsR aR
          intro heq
          have hst' : ST[p.regId]? = some (.active cellsR) := by rw [← heq]; exact hst
          have hlen := hout cellsR hst'
          have hlt2 : l.cellId < cellsR.length := list_getElem?_some_lt hcell
          have hce : l.cellId = p.cellId := by rw [heq]
          omega
      | rLinLoc hlt hst hcell =>
          rename_i cellsR
          intro heq
          have hst' : ST[p.regId]? = some (.active cellsR) := by rw [← heq]; exact hst
          have hlen := hout cellsR hst'
          have hlt2 : l.cellId < cellsR.length := list_getElem?_some_lt hcell
          have hce : l.cellId = p.cellId := by rw [heq]
          omega
  | _, _, .lam e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rLam hle hwfa hwfb hbody hok =>
          exact avoidLoc_of_rtyping e (Nat.le_trans hle hble) hout hbody
  | _, _, .recLam _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .pair v1 v2, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rPair hv1 hv2 =>
          exact ⟨avoidLoc_of_rtyping v1 hble hout hv1, avoidLoc_of_rtyping v2 hble hout hv2⟩
  | _, _, .inl v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rInl hv hwf => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .inr v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rInr hv hwf => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .roll v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rRoll hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .val v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rVal hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .absurd v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rAbsurd hv hwf => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .get v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rGet hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .projRef _ v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rProjRefFst hv => exact avoidLoc_of_rtyping v hble hout hv
      | rProjRefSnd hv => exact avoidLoc_of_rtyping v hble hout hv
  | _, _, .app v1 v2, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rApp hv1 hv2 =>
          exact ⟨avoidLoc_of_rtyping v1 hble hout hv1, avoidLoc_of_rtyping v2 hble hout hv2⟩
  | _, _, .replace v1 v2, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rReplace hv1 hv2 =>
          exact ⟨avoidLoc_of_rtyping v1 hble hout hv1, avoidLoc_of_rtyping v2 hble hout hv2⟩
  | _, _, .resume vK _ v, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rResume hvK hv =>
          exact ⟨avoidLoc_of_rtyping vK hble hout hvK, avoidLoc_of_rtyping v hble hout hv⟩
  | _, _, .letReg e1 e2, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rLetReg hv hwfa hwfb hb hok =>
          exact ⟨avoidLoc_of_rtyping e1 hble hout hv, avoidLoc_of_rtyping e2 hble hout hb⟩
  | _, _, .split v e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rSplit hv hb hok =>
          exact ⟨avoidLoc_of_rtyping v hble hout hv, avoidLoc_of_rtyping e hble hout hb⟩
  | _, _, .case v e1 e2, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rCase hv hb1 hb2 hok1 hok2 =>
          exact ⟨avoidLoc_of_rtyping v hble hout hv, avoidLoc_of_rtyping e1 hble hout hb1,
            avoidLoc_of_rtyping e2 hble hout hb2⟩
  | _, _, .unroll v e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rUnroll hv hwf hb hok =>
          exact ⟨avoidLoc_of_rtyping v hble hout hv, avoidLoc_of_rtyping e hble hout hb⟩
  | _, _, .borReg _ e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rBorReg hx hwf hb hok => exact avoidLoc_of_rtyping e hble hout hb
  | _, _, .withAlgPass v e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rWithAlgPass hv hb hok =>
          exact ⟨avoidLoc_of_rtyping v hble hout hv, avoidLoc_of_rtyping e hble hout hb⟩
  | _, _, .withAlgAct v e, ST, bound, Γ, a, p, hble, hout, h => by
      cases h with
      | rWithAlgAct _ hv hwf hbody hok =>
          refine ⟨avoidLoc_of_rtyping v hble hout hv, ?_⟩
          have htlen : (ST.take bound).length = bound := by
            simp only [List.length_take]
            omega
          have hbody' := hbody (ST.take bound) bound (Nat.le_refl _) htlen.symm
            (fun j hj => by
              simp only [List.getElem?_take, hj, ite_true]
              exact cellListLe_refl _)
          exact avoidLoc_of_rtyping e
            (by simp only [List.length_append, List.length_singleton]; omega)
            (out_of_range_take_append hble hout) hbody'


/-- The out-of-range fact for the fresh cell: `StoreOk` pins the region's cell count to the
    store-typing length, so no other cell type list can be at `r`. -/
theorem fresh_out_of_range {ST : StoreTy} {r : Nat} {tys : List RTy} {cells : List RCell}
    (hst : ST[r]? = some (.active tys)) (hlen : cells.length = tys.length) :
    ∀ (tys' : List RTy), ST[r]? = some (.active tys') → tys'.length ≤ cells.length := by
  intro tys' hget
  rw [hst] at hget
  simp only [Option.some.injEq, RegTy.active.injEq] at hget
  subst hget
  omega

/-- Every frame body of a well-typed stack avoids the fresh cell of the allocation. -/
theorem stackObligs_alloc_lin {ST : StoreTy} {S : Store} {bound : Nat} {F : List Frame}
    {a b : RTy} {r : Nat} {tys : List RTy} {cells : List RCell}
    (hstack : StackTyping ST bound F a b) (hble : bound ≤ ST.length)
    (hst : ST[r]? = some (.active tys)) (hs : S[r]? = some (.active cells))
    (hlen : cells.length = tys.length) :
    stackObligs (storeAllocLinear S r) F = stackObligs S F := by
  induction hstack with
  | sNil => rfl
  | sLetCont hwfa hwfb hbody hok htail ih =>
      have hp : (⟨r, cells.length⟩ : Loc) = ⟨r, cells.length⟩ := rfl
      have hav : AvoidLoc ⟨r, cells.length⟩ _ :=
        avoidLoc_of_rtyping _ hble (fresh_out_of_range hst hlen) hbody
      have heq := termObligsσ_alloc_eq hs hp _ (fun _ : Fin _ => []) hav
      simp only [stackObligs, exprObligs]
      rw [heq, ih hble]
  | sLetMark hle hlt hfr hwf htail ih => exact ih (Nat.le_trans hle (Nat.le_of_lt hlt))
  | sPrompt hle hlt hfr hwf htail ih => exact ih (Nat.le_trans hle (Nat.le_of_lt hlt))

/-- The store cover survives the allocation append: the new cell's payload is `unit` and
    every other payload is unchanged (cover is store-uniform, so no obligation reasoning is
    involved). -/
theorem storeCoverAll_alloc_lin {ST : StoreTy} {S : Store} {r : Nat} {tys : List RTy}
    {cells : List RCell} (_hst : ST[r]? = some (.active tys))
    (hs : S[r]? = some (.active cells))
    (hstc : StoreCoverAll S) : StoreCoverAll (storeAllocLinear S r) := by
  have hS' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
    storeAllocLinear_getElem?_self hs
  intro j c cds cell hj hc
  by_cases hjr : j = r
  · rw [hjr] at hj
    rw [hS'] at hj
    simp only [Option.some.injEq, RegionState.active.injEq] at hj
    subst hj
    by_cases hcnew : c = cells.length
    · subst hcnew
      rw [list_getElem?_append_singleton_self] at hc
      simp only [Option.some.injEq] at hc
      exact hc ▸ trivial
    · have hcell : cells[c]? = some cell := by
        rwa [getElem?_append_singleton_ne hcnew] at hc
      exact coverAll_store_irrel cell.val (hstc r c cells cell hs hcell)
  · have hcell' : (storeAllocLinear S r)[j]? = S[j]? :=
      storeAllocLinear_getElem?_ne (Ne.symm hjr)
    rw [hcell'] at hj
    exact coverAll_store_irrel cell.val (hstc j c cds cell hj hc)

/-- Appending a cell type keeps every active region below the bound. -/
theorem activeBelow_appendCell {b r : Nat} {ST : StoreTy} {ty : RTy}
    (h : ActiveBelow b ST) : ActiveBelow b (storeTyAppendCell ST r ty) := by
  intro j cds hj
  cases hlt : ST[r]? with
  | none =>
      rw [show storeTyAppendCell ST r ty = ST from by simp only [storeTyAppendCell, hlt]] at hj
      exact h j cds hj
  | some rt =>
      cases rt with
      | freed =>
          rw [show storeTyAppendCell ST r ty = ST from by
            simp only [storeTyAppendCell, hlt]] at hj
          exact h j cds hj
      | active tys =>
          rw [show storeTyAppendCell ST r ty = ST.set r (RegTy.active (tys ++ [ty])) from by
            simp only [storeTyAppendCell, hlt]] at hj
          by_cases hjr : r = j
          · rw [← hjr] at hj ⊢
            exact h r tys hlt
          · rw [List.getElem?_set_ne (l := ST) (i := r) (j := j) hjr] at hj
            exact h j cds hj

/-- `(locOblig S l).filter (· ≠ l) = []`: a location owns at most itself. -/
theorem locOblig_filter_self {S : Store} {l : Loc} :
    (locOblig S l).filter (fun x => decide (x ≠ l)) = [] := by
  unfold locOblig
  cases locLin S l with
  | false => rfl
  | true => simp

/-- The store cover survives consumption: `storeConsumeLinear` only flips the consumed flag,
    so every payload is unchanged. -/
theorem storeCoverAll_consume {S : Store} {l : Loc} (hS : StoreCoverAll S) :
    StoreCoverAll (storeConsumeLinear S l) := by
  intro j c cds cell hj hc
  cases hr : S[l.regId]? with
  | none =>
      have hsu : storeConsumeLinear S l = S := by simp only [storeConsumeLinear, hr]
      rw [hsu] at hj ⊢
      exact hS j c cds cell hj hc
  | some rs =>
    cases rs with
    | freed =>
      have hsu : storeConsumeLinear S l = S := by simp only [storeConsumeLinear, hr]
      rw [hsu] at hj ⊢
      exact hS j c cds cell hj hc
    | active tys =>
      cases hc0 : tys[l.cellId]? with
      | none =>
          have hsu : storeConsumeLinear S l = S := by
            simp only [storeConsumeLinear, hr, hc0]
          rw [hsu] at hj ⊢
          exact hS j c cds cell hj hc
      | some cell0 =>
          have hset : (storeConsumeLinear S l)[l.regId]? =
              some (.active (tys.set l.cellId { cell0 with consumed := true })) :=
            storeConsumeLinear_getElem?_self hr hc0
          by_cases hjr : j = l.regId
          · rw [hjr] at hj
            rw [hset] at hj
            simp only [Option.some.injEq, RegionState.active.injEq] at hj
            rw [← hj] at hc
            by_cases hcl : c = l.cellId
            · subst hcl
              rw [List.getElem?_set_self (list_getElem?_some_lt hc0)] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              exact coverAll_store_irrel _ (hS l.regId l.cellId tys cell0 hr hc0)
            · rw [List.getElem?_set_ne (l := tys) (i := l.cellId) (j := c)
                (Ne.symm hcl)] at hc
              exact coverAll_store_irrel _ (hS l.regId c tys cell hr hc)
          · have hdef : storeConsumeLinear S l =
                S.set l.regId (RegionState.active (tys.set l.cellId
                  { cell0 with consumed := true })) := by
              simp only [storeConsumeLinear, hr, hc0]
            rw [hdef] at hj
            rw [List.getElem?_set_ne (l := S) (a := RegionState.active _)
              (i := l.regId) (j := j) (Ne.symm hjr)] at hj
            exact coverAll_store_irrel _ (hS j c cds cell hj hc)

/-- `Step.consumeLinOk`: consuming a linear capability discharges its obligation.  The store
    cover is unchanged (only a flag flips), the stack cover is store-uniform, and the
    accounting loses exactly the consumed location. -/
theorem step_consumeLinOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell}
    {bound : Nat} {a b : RTy} {F : List Frame} {l : Loc}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.consumeLin (.loc l)) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (n := 0) (.consumeLin (.loc l))
      ++ stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.consumeLin (.loc l)) F K)
    (hnc : NoConsumedLoc S (n := 0) (.consumeLin (.loc l)))
    (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val .unit) F (storeConsumeLinear S l) K) b := by
  cases hrt with
  | rConsumeLin hv =>
      cases hv with
      | rLinLoc hlt hst hcell =>
          obtain ⟨cells, hs, hlen⟩ := storeOk_store_active hstore hst
          have hlt2 : l.cellId < cells.length := by
            rw [hlen]
            exact list_getElem?_some_lt hcell
          obtain ⟨cell, hcellS⟩ := list_exists_getElem?_of_lt hlt2
          have hcons : LinAccounting (storeConsumeLinear S l)
              ((locOblig S l ++ stackObligs S F).filter (fun x => decide (x ≠ l))) :=
            linAccounting_consume hacc hs hcellS
          have hsplit : (locOblig S l ++ stackObligs S F).filter
              (fun x => decide (x ≠ l))
              = (stackObligs S F).filter (fun x => decide (x ≠ l)) := by
            rw [List.filter_append, locOblig_filter_self, List.nil_append]
          have hacc' : LinAccounting (storeConsumeLinear S l)
              ((stackObligs S F).filter (fun x => decide (x ≠ l))) := by
            rw [hsplit] at hcons
            exact hcons
          have hmod : cell.mod.lower = Lower.l1 :=
            (hsl.2 _ _ _ _ _ _ hst hcell hs hcellS).1 rfl
          have hncell : cell.consumed = false := hnc cells cell hs hcellS hmod
          have hlin : locLin S l = true := by simp [locLin, hs, hcellS, hmod, hncell]
          have hmem : l ∈ exprObligs S (n := 0) (.consumeLin (.loc l)) := by
            simp [exprObligs, termObligsσ, locOblig, hlin]
          have hns' : StackNoConsumedLoc (storeConsumeLinear S l) F :=
            stackNoConsumedLoc_storeConsumeLinear F hns hacc.1 hmem hlin
              (StackRecLamNoLoc_of_stackTyping hstack hle)
          refine ConfigTypingLinCov.mk (ST := ST) (bound := bound) (a := .unit) (b := b)
            hle hact (storeOk_storeConsumeLinear hstore l) (storeLin_consume hsl l)
            (storeUnlocked_consumeLinear hsu l) (.rVal .rUnit) hstack ?_ trivial ?_ ?_ ?_ ?_
            (ContAccounting.of_le hcont (fun k => by simp [contOccCfg, contOcc]) (fun k => rfl))
          · show LinAccounting (storeConsumeLinear S l)
              ([] ++ stackObligs (storeConsumeLinear S l) F)
            rw [List.nil_append, stackObligs_storeConsumeLinear]
            exact hacc'
          · exact stackCoverAll_store_irrel F hstk
          · exact storeCoverAll_consume hstc
          · trivial
          · exact hns'

/-- `Step.consumeLinDangled` is excluded by `StoreOk`: the capability's own typing names an
    active cell, so its region cannot be missing from the runtime store. -/
theorem step_consumeLinDangled_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {l : Loc} (hstore : StoreOk ST S)
    [ContTableOk K]
    (hrt : RTyping ST bound RCtx.empty (.consumeLin (.loc l)) a)
    (hlook : S[l.regId]? = none ∨ S[l.regId]? = some RegionState.freed ∨
      ∃ cells, S[l.regId]? = some (RegionState.active cells) ∧ cells[l.cellId]? = none) :
    ConfigTypingLinCov (.trapped .dangled) b := by
  exfalso
  cases hrt with
  | rConsumeLin hv =>
      cases hv with
      | rLinLoc hlt hst hcell =>
          obtain ⟨cells, hs, hlen⟩ := storeOk_store_active hstore hst
          rcases hlook with hl | hl | ⟨cells', hl, hnone⟩
          · rw [hl] at hs; cases hs
          · rw [hl] at hs; cases hs
          · exfalso
            obtain ⟨hlen2, -⟩ : cells'.length = _ ∧ _ := by
              have hcl := hstore.2 l.regId
              rw [hst, hl] at hcl
              exact hcl
            have hpos : l.cellId < cells'.length := by
              rw [hlen2]
              exact list_getElem?_some_lt hcell
            obtain ⟨cell', hcell'⟩ := list_exists_getElem?_of_lt hpos
            rw [hnone] at hcell'
            cases hcell'

/-- `Step.consumeLinConsumed` is excluded by the freshness invariant `NoConsumedLoc`: the
    capability's own typing names the linear cell, and `StoreLin` makes that cell `l1`, so
    `LocFresh` forces it to be unconsumed. -/
theorem step_consumeLinConsumed_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {l : Loc} {cells : List RCell} {c : RCell} (hsl : StoreLin ST S)
    [ContTableOk K]
    (hrt : RTyping ST bound RCtx.empty (.consumeLin (.loc l)) a)
    (hnc : NoConsumedLoc S (n := 0) (.consumeLin (.loc l)))
    (hlook : S[l.regId]? = some (RegionState.active cells))
    (hcell : cells[l.cellId]? = some c)
    (_hlock : c.locked = false) (hcons : c.consumed = true) :
    ConfigTypingLinCov (.trapped .reentered) b := by
  exfalso
  cases hrt with
  | rConsumeLin hv =>
      cases hv with
      | rLinLoc hlt hst hcellT =>
          have hmod : c.mod.lower = Lower.l1 :=
            (hsl.2 l.regId l.cellId _ (.linRes l.regId) _ _ hst hcellT hlook hcell).1 rfl
          have hfresh : c.consumed = false := hnc cells c hlook hcell hmod
          rw [hfresh] at hcons
          cases hcons

/-- `Step.consumeLinLeaked` is excluded by `StoreUnlocked`. -/
theorem step_consumeLinLeaked_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {l : Loc} {cells : List RCell} {cell : RCell} (hsu : StoreUnlocked S)
    [ContTableOk K]
    (_hrt : RTyping ST bound RCtx.empty (.consumeLin (.loc l)) a)
    (hlook : S[l.regId]? = some (.active cells)) (hcell : cells[l.cellId]? = some cell)
    (hlock : cell.locked = true) : ConfigTypingLinCov (.trapped .leaked) b := by
  exfalso
  have hfalse := hsu l.regId l.cellId cells cell hlook hcell
  rw [hlock] at hfalse
  cases hfalse

/-- `Step.allocLinOk`: allocating a fresh linear cell preserves the covered configuration
    typing.  The region's cell type is appended to the store typing, the store gains one
    `l1` cell, and the accounting gains exactly the fresh location. -/
theorem step_allocLinOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {r : Nat} {cells : List RCell}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.allocLin r) a)
    (hstack : StackTyping ST bound F a b)
    (hs : S[r]? = some (.active cells))
    (hacc : LinAccounting S (exprObligs S (n := 0) (.allocLin r) ++ stackObligs S F))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.allocLin r) F K)
    (_hnc : NoConsumedLoc S (n := 0) (.allocLin r)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val (.loc ⟨r, cells.length⟩)) F (storeAllocLinear S r) K) b := by
  cases hrt with
  | rAllocLin hrlt hst =>
      rename_i tys
      have hlen : cells.length = tys.length := by
        have hty := hstore.2 r
        simp only [hst, hs] at hty
        exact hty.1
      have hST' : (storeTyAppendCell ST r (.linRes r))[r]? =
          some (.active (tys ++ [.linRes r])) :=
        storeTyAppendCell_getElem?_self hst
      have hcell' : (tys ++ [.linRes r])[cells.length]? = some (.linRes r) := by
        rw [hlen]
        exact list_getElem?_append_singleton_self tys (.linRes r)
      have haccS : LinAccounting S (stackObligs S F) := hacc
      have hnc' : NoConsumedLoc (storeAllocLinear S r) (.val (.loc ⟨r, cells.length⟩)) :=
        (noConsumedLoc_storeAllocLinear (noConsumedLoc_val_loc (n := 0) (locFresh_freshCell hs)))
      have hns' : StackNoConsumedLoc (storeAllocLinear S r) F :=
        stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeAllocLinear ht) hns
      refine ConfigTypingLinCov.mk (ST := storeTyAppendCell ST r (.linRes r))
        (bound := bound) (a := .linRes r) (b := b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial ?_ ?_ ?_ ?_ ?_
      · rw [storeTyAppendCell_length]; exact hle
      · exact activeBelow_appendCell hact
      · exact storeOk_allocLinear hstore hst hs hlen
      · exact storeLin_alloc_lin hsl hst hs hlen
      · exact storeUnlocked_allocLinear hsu r
      · exact .rVal (.rLinLoc hrlt hST' hcell')
      · exact stackTyping_cells_mono
          (stCellsLeBelow_of_cellsLe (stCellsLe_appendCell ST r (.linRes r)) hle)
          (by rw [storeTyAppendCell_length]) hstack
      · have hself : exprObligs (storeAllocLinear S r) (n := 0) (.val (.loc ⟨r, cells.length⟩))
            = [⟨r, cells.length⟩] := locOblig_storeAllocLinear_self hs
        rw [hself, stackObligs_alloc_lin hstack hle hst hs hlen]
        exact linAccounting_perm (linAccounting_alloc haccS hs)
          (List.perm_append_comm (l₁ := stackObligs S F) (l₂ := [⟨r, cells.length⟩]))
      · exact stackCoverAll_store_irrel F hstk
      · exact storeCoverAll_alloc_lin hst hs hstc
      · exact hnc'
      · exact hns'
      · exact ContAccounting.of_le hcont (fun k => by simp [contOccCfg, contOcc]) (fun k => rfl)

/-- `Step.allocLinDangled` is excluded by `StoreOk`: the rule `rAllocLin` names an active
    region of the store typing, so the runtime store cannot be missing it. -/
theorem step_allocLinDangled_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {r : Nat} (hstore : StoreOk ST S)
    [ContTableOk K]
    (hrt : RTyping ST bound RCtx.empty (.allocLin r) a)
    (hlook : S[r]? = some RegionState.freed ∨ S[r]? = none) :
    ConfigTypingLinCov (.trapped .dangled) b := by
  exfalso
  cases hrt with
  | rAllocLin hrlt hst =>
      have hty := hstore.2 r
      rcases hlook with hl | hl
      · rw [hl, hst] at hty
        exact hty
      · rw [hl, hst] at hty
        exact hty


/-! ### 11.15b Mutable-reference allocation (`refNew`) and recursive fixed points (`fix`)

`refNew` appends one droppable (`l0`) cell holding the initial payload to the region `0` of the
store, so the store typing grows by exactly one cell type in the same region.  Because the new
cell is droppable it contributes **no** linear obligation: the exact-accounting invariant is
carried across untouched.  `fix` unfolds into the recursive closure `recLam`, which owns
exactly the obligations of its body, so the unfolding is accounting-neutral as well.
-/

/-- Appending the allocated cell at region `r` is the only change `refNew` makes. -/
theorem storeAllocRef_getElem?_self {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) :
    (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) := by
  simp only [storeAllocRef, hs]
  exact List.getElem?_set_self (by
    apply Nat.lt_of_not_le
    intro hge
    rw [List.getElem?_eq_none hge] at hs
    cases hs)

theorem storeAllocRef_getElem?_ne {S : Store} {r : Nat} {v : EVal 0} {j : Nat} (h : r ≠ j) :
    (storeAllocRef S r v)[j]? = S[j]? := by
  simp only [storeAllocRef]
  cases hs : S[r]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          exact List.getElem?_set_ne (a := RegionState.active (cells ++ [refCell v])) h

theorem storeAllocRef_length (S : Store) (r : Nat) (v : EVal 0) :
    (storeAllocRef S r v).length = S.length := by
  simp only [storeAllocRef]
  cases hs : S[r]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells => simp [List.length_set]

set_option linter.unusedSimpArgs false in
theorem storeAllocRef_getElem?_rel {S : Store} {r : Nat} {v : EVal 0} {j : Nat} :
    (storeAllocRef S r v)[j]? =
      match S[r]? with
      | some (.active cells) =>
          if j = r then some (.active (cells ++ [refCell v])) else S[j]?
      | _ => S[j]? := by
  unfold storeAllocRef
  cases hs : S[r]? with
  | none => simp [hs]
  | some rs =>
      cases rs with
      | freed => simp [hs]
      | active cells =>
          simp only [hs]
          by_cases hj : j = r
          · rw [hj]
            rw [List.getElem?_set_self (list_getElem?_some_lt hs)]
            simp
          · rw [List.getElem?_set_ne (Ne.symm hj)]
            simp [hj]

/-- The fresh cell of a reference allocation is droppable, so it owns no obligation: the
    obligation list of the freshly created location is empty. -/
theorem locLin_storeAllocRef_self {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) :
    locLin (storeAllocRef S r v) ⟨r, cells.length⟩ = false := by
  have hS' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
    storeAllocRef_getElem?_self hs
  simp only [locLin, hS', list_getElem?_append_singleton_self]
  rfl

theorem locLin_storeAllocRef_eq {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) {l : Loc} (hne : l ≠ ⟨r, cells.length⟩) :
    locLin (storeAllocRef S r v) l = locLin S l := by
  by_cases hreg : l.regId = r
  · have hcne : l.cellId ≠ cells.length := by
      intro hc
      apply hne
      cases l with
      | mk rid cid => simp_all
    have hS' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
      storeAllocRef_getElem?_self hs
    have hkey : (cells ++ [refCell v])[l.cellId]? = cells[l.cellId]? :=
      getElem?_append_singleton_ne hcne
    simp only [locLin, hreg, hS', hs, hkey]
  · have hS' : (storeAllocRef S r v)[l.regId]? = S[l.regId]? :=
      storeAllocRef_getElem?_ne (Ne.symm hreg)
    simp only [locLin, hS']

/-- **Reference allocation adds no obligation.**  The fresh cell is droppable and every other
    cell is unchanged, so `locOblig` is literally the same function before and after. -/
theorem locOblig_storeAllocRef_eq {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) (l : Loc) :
    locOblig (storeAllocRef S r v) l = locOblig S l := by
  unfold locOblig
  by_cases hne : l = ⟨r, cells.length⟩
  · subst hne
    have hnone : cells[cells.length]? = none := List.getElem?_eq_none (by omega)
    have hs' : locLin S ⟨r, cells.length⟩ = false := by
      simp only [locLin, hs, hnone]
    rw [locLin_storeAllocRef_self hs, hs']
  · rw [locLin_storeAllocRef_eq hs hne]

theorem termObligsσ_storeAllocRef_eq {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      termObligsσ (storeAllocRef S r v) σ t = termObligsσ S σ t
  | _, _, .var x, _ => rfl
  | _, _, .unit, _ => rfl
  | _, _, .loc l, _ => locOblig_storeAllocRef_eq hs l
  | _, _, .lam e, σ => termObligsσ_storeAllocRef_eq hs e (liftOblig σ)
  | _, _, .recLam _, _ => rfl
  | _, _, .pair v1 v2, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs v1 σ,
        termObligsσ_storeAllocRef_eq hs v2 σ]
  | _, _, .inl w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .inr w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .roll w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .algPass, _ => rfl
  | _, _, .algAct, _ => rfl
  | _, _, .contP _, _ => rfl
  | _, _, .contD _, _ => rfl
  | _, _, .capture, _ => rfl
  | _, _, .val w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .app v1 v2, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs v1 σ,
        termObligsσ_storeAllocRef_eq hs v2 σ]
  | _, _, .letReg e1 e2, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs e1 σ,
        termObligsσ_storeAllocRef_eq hs e2 (liftOblig σ)]
  | _, _, .split w e, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs w σ,
        termObligsσ_storeAllocRef_eq hs e (liftOblig (liftOblig σ))]
  | _, _, .case w e1 e2, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs w σ,
        termObligsσ_storeAllocRef_eq hs e1 (liftOblig σ),
        termObligsσ_storeAllocRef_eq hs e2 (liftOblig σ)]
  | _, _, .unroll w e, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs w σ,
        termObligsσ_storeAllocRef_eq hs e (liftOblig σ)]
  | _, _, .fix w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .absurd w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .borReg x e, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs e (liftOblig σ)]
  | _, _, .refNew _ w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .get w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .replace v1 v2, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs v1 σ,
        termObligsσ_storeAllocRef_eq hs v2 σ]
  | _, _, .projRef _ w, σ => termObligsσ_storeAllocRef_eq hs w σ
  | _, _, .withAlgPass w e, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs w σ,
        termObligsσ_storeAllocRef_eq hs e (liftOblig σ)]
  | _, _, .withAlgAct w e, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs w σ,
        termObligsσ_storeAllocRef_eq hs e (liftOblig σ)]
  | _, _, .resume vK _ w, σ => by
      simp only [termObligsσ, termObligsσ_storeAllocRef_eq hs vK σ,
        termObligsσ_storeAllocRef_eq hs w σ]
  | _, _, .allocLin _, _ => rfl
  | _, _, .consumeLin w, σ => termObligsσ_storeAllocRef_eq hs w σ

/-- The pending stack owns the same obligations before and after a reference allocation. -/
theorem stackObligs_storeAllocRef {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) :
    ∀ (F : List Frame), stackObligs (storeAllocRef S r v) F = stackObligs S F
  | [] => rfl
  | .letCont e2 :: F => by
      simp only [stackObligs]
      rw [show exprObligs (storeAllocRef S r v) e2 = exprObligs S e2 from
        termObligsσ_storeAllocRef_eq hs e2 (fun _ => [])]
      rw [stackObligs_storeAllocRef hs F]
  | .letMark _ :: F => stackObligs_storeAllocRef hs F
  | .prompt _ :: F => stackObligs_storeAllocRef hs F

/-- The fresh cell of a reference allocation is unprejudiced by linear accounting: it is
    droppable, so it is never an undischarged `l1` obligation on either side. -/
theorem isUnconsumedLinR_storeAllocRef_iff {S : Store} {r : Nat} {cells : List RCell}
    {v : EVal 0} (hs : S[r]? = some (.active cells)) (l : Loc) :
    IsUnconsumedLinR (storeAllocRef S r v) l ↔ IsUnconsumedLinR S l := by
  have hS' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
    storeAllocRef_getElem?_self hs
  have hmod : (refCell v).mod.lower = .l0 := rfl
  constructor
  · rintro ⟨cs, c, hcs, hc, hm, hcon⟩
    by_cases hreg : l.regId = r
    · subst hreg
      rw [hS'] at hcs
      cases hcs
      by_cases hcell : l.cellId = cells.length
      · rw [hcell, list_getElem?_append_singleton_self] at hc
        simp only [Option.some.injEq] at hc
        rw [← hc, hmod] at hm
        cases hm
      · rw [getElem?_append_singleton_ne hcell] at hc
        exact ⟨cells, c, hs, hc, hm, hcon⟩
    · rw [storeAllocRef_getElem?_ne (Ne.symm hreg)] at hcs
      exact ⟨cs, c, hcs, hc, hm, hcon⟩
  · rintro ⟨cs, c, hcs, hc, hm, hcon⟩
    by_cases hreg : l.regId = r
    · subst hreg
      rw [hs] at hcs
      cases hcs
      by_cases hcell : l.cellId = cells.length
      · rw [hcell] at hc
        rw [List.getElem?_eq_none (by omega)] at hc
        cases hc
      · refine ⟨cells ++ [refCell v], c, hS', ?_, hm, hcon⟩
        rw [getElem?_append_singleton_ne hcell]
        exact hc
    · refine ⟨cs, c, ?_, hc, hm, hcon⟩
      rw [storeAllocRef_getElem?_ne (Ne.symm hreg)]
      exact hcs

/-- **Exact accounting is invariant under a reference allocation** — the new cell is
    droppable, so it joins neither the ownership list nor the unowned pool. -/
theorem linAccounting_alloc_l0 {S : Store} {O : List Loc} (h : LinAccounting S O)
    {r : Nat} {cells : List RCell} {v : EVal 0} (hs : S[r]? = some (.active cells)) :
    LinAccounting (storeAllocRef S r v) O :=
  ⟨h.1, fun l => (isUnconsumedLinR_storeAllocRef_iff hs l).trans (h.2 l)⟩

/-- `StoreOk` survives a reference allocation: the store and the store typing grow by one cell
    in the same region, the old cells keep their types (prefix property), and the fresh cell
    holds the payload, which is typed at the region's interior bound `r + 1`. -/
theorem storeOk_alloc_l0 {ST : StoreTy} {S : Store} (h : StoreOk ST S)
    {r : Nat} {tys : List RTy} {cells : List RCell} {v : EVal 0} {a : RTy}
    (hst : ST[r]? = some (RegTy.active tys))
    (hs : S[r]? = some (RegionState.active cells))
    (hlen : cells.length = tys.length)
    (hawf : a.wf (r + 1))
    (hal0 : a.modality.lower = .l0)
    (hv : RTyping ST (r + 1) RCtx.empty v a) :
    StoreOk (storeTyAppendCell ST r a) (storeAllocRef S r v) := by
  obtain ⟨hSlen, hclause⟩ := h
  have hrlt : r < ST.length := (List.getElem?_eq_some_iff.mp hst).1
  have hS' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
    storeAllocRef_getElem?_self hs
  have hST' : (storeTyAppendCell ST r a)[r]? = some (RegTy.active (tys ++ [a])) :=
    storeTyAppendCell_getElem?_self hst
  have hmono : STCellsLeBelow ST.length ST (storeTyAppendCell ST r a) :=
    stCellsLeBelow_of_cellsLe (stCellsLe_appendCell ST r a) (Nat.le_refl _)
  have hmono' : ∀ j, j < ST.length → STCellsLeBelow (j + 1) ST (storeTyAppendCell ST r a) :=
    fun j hj => stCellsLeBelow_mono (Nat.succ_le_of_lt hj) hmono
  refine ⟨by rw [storeAllocRef_length, storeTyAppendCell_length, hSlen], ?_⟩
  intro j
  have hc := hclause j
  by_cases hj : j = r
  · subst j
    rw [hST', hS']
    have hc0 : cells.length = tys.length ∧
        ∀ (c : Nat) (a' : RTy) (cell : RCell), tys[c]? = some a' → cells[c]? = some cell →
          RTy.wf (r + 1) a' ∧ RTyping ST (r + 1) RCtx.empty cell.val a'.payloadTy := by
      rw [hst, hs] at hc
      exact hc
    obtain ⟨hclen, hcells⟩ := hc0
    refine ⟨by simp only [List.length_append, List.length_singleton, hclen], ?_⟩
    intro c a' cell hty hcell
    by_cases hclt : c < tys.length
    · rw [List.getElem?_append_left (l₂ := [a]) hclt] at hty
      rw [List.getElem?_append_left (l₂ := [refCell v]) (by omega)] at hcell
      obtain ⟨hwf, htyped⟩ := hcells c a' cell hty hcell
      exact ⟨hwf, rtyping_cells_mono (hmono' r hrlt) htyped⟩
    · have hclen2 : c < (tys ++ [a]).length := (List.getElem?_eq_some_iff.mp hty).1
      have hceq : c = tys.length := by
        simp only [List.length_append, List.length_singleton] at hclen2
        omega
      subst hceq
      have hty' : (tys ++ [a])[tys.length]? = some a := by
        rw [List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      have hcell' : (cells ++ [refCell v])[tys.length]? = some (refCell v) := by
        rw [List.getElem?_append_right (by omega)]
        have h0 : tys.length - cells.length = 0 := by omega
        rw [h0]
        rfl
      rw [hty'] at hty
      rw [hcell'] at hcell
      have ha : a' = a := by simpa using hty.symm
      have hce : cell = refCell v := by simpa using hcell.symm
      subst ha
      subst hce
      refine ⟨hawf, ?_⟩
      rw [payloadTy_of_not_linRes (isLinRes_false_of_l0 hal0)]
      exact rtyping_cells_mono (hmono' r hrlt) hv
  · have hSTj : (storeTyAppendCell ST r a)[j]? = ST[j]? :=
      storeTyAppendCell_getElem?_ne (by omega) a
    have hSj : (storeAllocRef S r v)[j]? = S[j]? := storeAllocRef_getElem?_ne (by omega)
    rw [hSTj, hSj]
    cases h1 : ST[j]? with
    | none =>
        rw [h1] at hc
        cases h2 : S[j]? with
        | none => rw [h2] at hc; exact hc
        | some rs => rw [h2] at hc; exact hc
    | some rt =>
        cases rt with
        | freed =>
            rw [h1] at hc
            cases h2 : S[j]? with
            | none => rw [h2] at hc; exact hc
            | some rs =>
                cases rs with
                | freed => rw [h2] at hc; exact hc
                | active _ => rw [h2] at hc; exact hc
        | active tys2 =>
            rw [h1] at hc
            have hjlt : j < ST.length := (List.getElem?_eq_some_iff.mp h1).1
            cases h2 : S[j]? with
            | none => rw [h2] at hc; exact hc
            | some rs =>
                cases rs with
                | freed => rw [h2] at hc; exact hc
                | active cells2 =>
                    rw [h2] at hc
                    have hc0 : cells2.length = tys2.length ∧
                        ∀ (c : Nat) (a' : RTy) (cell : RCell), tys2[c]? = some a' →
                          cells2[c]? = some cell →
                          RTy.wf (j + 1) a' ∧
                            RTyping ST (j + 1) RCtx.empty cell.val a'.payloadTy := by
                      simpa using hc
                    obtain ⟨hcl2, hcells2⟩ := hc0
                    refine ⟨hcl2, ?_⟩
                    intro c a' cell hty hcell
                    obtain ⟨hwf, htyped⟩ := hcells2 c a' cell hty hcell
                    exact ⟨hwf, rtyping_cells_mono (hmono' j hjlt) htyped⟩

/-- `StoreLin` survives a reference allocation: the fresh cell's type is droppable (`l0`) and
    the fresh runtime cell has `l0` modality, which is exactly what `StoreLin` demands. -/
theorem storeLin_alloc_l0 {ST : StoreTy} {S : Store} (h : StoreLin ST S)
    {r : Nat} {tys : List RTy} {cells : List RCell} {v : EVal 0} {a : RTy}
    (hst : ST[r]? = some (.active tys)) (hs : S[r]? = some (.active cells))
    (hlen : cells.length = tys.length) (hal0 : a.modality.lower = .l0) :
    StoreLin (storeTyAppendCell ST r a) (storeAllocRef S r v) := by
  refine ⟨by rw [storeAllocRef_length, storeTyAppendCell_length]; exact h.1, ?_⟩
  intro j c tys' a' cells' cell hst' hc' hs' hcl'
  by_cases hjr : j = r
  · rw [hjr] at hst' hs'
    have hst'' : (storeTyAppendCell ST r a)[r]? = some (.active (tys ++ [a])) :=
      storeTyAppendCell_getElem?_self hst
    have hs'' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
      storeAllocRef_getElem?_self hs
    rw [hst''] at hst'
    rw [hs''] at hs'
    simp only [Option.some.injEq, RegionState.active.injEq] at hst' hs'
    cases hst'
    cases hs'
    by_cases hclt : c < tys.length
    · have hc0 : tys[c]? = some a' := by
        rw [List.getElem?_append_left (l₂ := [a]) hclt] at hc'
        exact hc'
      have hcl0 : cells[c]? = some cell := by
        rw [List.getElem?_append_left (l₂ := [refCell v]) (by omega)] at hcl'
        exact hcl'
      exact h.2 r c tys a' cells cell hst hc0 hs hcl0
    · by_cases hceq : c = tys.length
      · rw [hceq] at hc' hcl'
        rw [List.getElem?_append_right (by omega), Nat.sub_self] at hc'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        rw [List.getElem?_append_right (by omega)] at hcl'
        have h0 : tys.length - cells.length = 0 := by omega
        rw [h0] at hcl'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hcl'
        cases hc'
        cases hcl'
        refine ⟨?_, ?_⟩
        · intro hh
          rw [isLinRes_false_of_l0 hal0] at hh
          cases hh
        · intro _
          rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at hc'
        cases hc'
  · have hst'' : (storeTyAppendCell ST r a)[j]? = ST[j]? :=
      storeTyAppendCell_getElem?_ne (by omega) a
    have hs'' : (storeAllocRef S r v)[j]? = S[j]? := storeAllocRef_getElem?_ne (by omega)
    rw [hst''] at hst'
    rw [hs''] at hs'
    exact h.2 j c tys' a' cells' cell hst' hc' hs' hcl'

/-- `StoreUnlocked` survives a reference allocation: the fresh cell is created unlocked. -/
theorem storeUnlocked_alloc_l0 {S : Store} (h : StoreUnlocked S) (r : Nat) (v : EVal 0) :
    StoreUnlocked (storeAllocRef S r v) := by
  intro j c cells cell hs hc
  rw [storeAllocRef_getElem?_rel] at hs
  cases hs0 : S[r]? with
  | none => simp only [hs0] at hs; exact h j c cells cell hs hc
  | some rs =>
      cases rs with
      | freed => simp only [hs0] at hs; exact h j c cells cell hs hc
      | active cells0 =>
          simp only [hs0] at hs
          split at hs
          · cases hs
            by_cases hclt : c < cells0.length
            · rw [List.getElem?_append_left (l₂ := [refCell v]) hclt] at hc
              exact h r c cells0 cell hs0 hc
            · by_cases hceq : c = cells0.length
              · rw [hceq] at hc
                rw [List.getElem?_append_right (by omega), Nat.sub_self] at hc
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
                cases hc
                rfl
              · rw [List.getElem?_eq_none (by simp; omega)] at hc
                cases hc
          · exact h j c cells cell hs hc

/-- The store cover survives a reference allocation: the fresh payload is covered by the
    control term's cover (it *is* the allocated value), every old payload is unchanged. -/
theorem storeCoverAll_alloc_l0 {S : Store} {r : Nat} {cells : List RCell} {v : EVal 0}
    (hs : S[r]? = some (.active cells)) (hv : CoverAll S v) (hstc : StoreCoverAll S) :
    StoreCoverAll (storeAllocRef S r v) := by
  have hS' : (storeAllocRef S r v)[r]? = some (.active (cells ++ [refCell v])) :=
    storeAllocRef_getElem?_self hs
  intro j c cds cell hj hc
  by_cases hjr : j = r
  · subst j
    rw [hS'] at hj
    simp only [Option.some.injEq, RegionState.active.injEq] at hj
    subst hj
    by_cases hcnew : c = cells.length
    · subst hcnew
      rw [list_getElem?_append_singleton_self] at hc
      simp only [Option.some.injEq] at hc
      subst hc
      exact coverAll_store_irrel v hv
    · have hcell : cells[c]? = some cell := by rwa [getElem?_append_singleton_ne hcnew] at hc
      exact coverAll_store_irrel cell.val (hstc r c cells cell hs hcell)
  · have hcell' : (storeAllocRef S r v)[j]? = S[j]? :=
      storeAllocRef_getElem?_ne (Ne.symm hjr)
    rw [hcell'] at hj
    exact coverAll_store_irrel cell.val (hstc j c cds cell hj hc)

/-- `Step.refNewOk` for the covered configuration typing: the fresh cell is droppable, so the
    exact-accounting invariant is untouched (the allocation adds no obligation), the store
    typing grows by one cell type in region `0`, and the resulting location is typed by
    `rLoc` at `.ref 0 a`. -/
theorem step_refNewOk_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {r : Nat} {v : EVal 0} {cells : List RCell}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.refNew r v) (.ref r a))
    (hstack : StackTyping ST bound F (.ref r a) b)
    (hs : S[r]? = some (.active cells))
    (hacc : LinAccounting S (exprObligs S (n := 0) (.refNew r v) ++ stackObligs S F))
    (hcv : CoverAll S (.refNew r v))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.refNew r v) F K)
    (_hnc : NoConsumedLoc S (.refNew r v)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.val (.loc ⟨r, cells.length⟩)) F (storeAllocRef S r v) K)
      b := by
  cases hrt with
  | rRefNew hrlt hst hal0 hawf hv =>
      rename_i tys
      have hlen : cells.length = tys.length := by
        have hty := hstore.2 r
        simp only [hst, hs] at hty
        exact hty.1
      have hST' : (storeTyAppendCell ST r a)[r]? = some (.active (tys ++ [a])) :=
        storeTyAppendCell_getElem?_self hst
      have hcell' : (tys ++ [a])[cells.length]? = some a := by
        rw [hlen]
        exact list_getElem?_append_singleton_self tys a
      have hval : RTyping (storeTyAppendCell ST r a) bound RCtx.empty
          (.loc ⟨r, cells.length⟩) (.ref r a) :=
        .rLoc hrlt hST' hcell' hal0 hawf
      have haccS : LinAccounting S (stackObligs S F) := by
        have hval0 : valObligs S v = [] :=
          valObligs_nil_of_l0 hstore hsl (sizeOf v) v rfl hv hal0
        have h : LinAccounting S (valObligs S v ++ stackObligs S F) := hacc
        rw [hval0, List.nil_append] at h
        exact h
      have hacc' : LinAccounting (storeAllocRef S r v) (stackObligs S F) :=
        linAccounting_alloc_l0 haccS hs
      have hself : exprObligs (storeAllocRef S r v) (n := 0)
          (.val (.loc ⟨r, cells.length⟩)) = [] := by
        show locOblig (storeAllocRef S r v) ⟨r, cells.length⟩ = []
        unfold locOblig
        rw [locLin_storeAllocRef_self hs]
      have hnc1 : NoConsumedLoc S (n := 0) (.val (.loc ⟨r, cells.length⟩)) :=
        noConsumedLoc_val_loc (n := 0) (locFresh_freshCell hs)
      have hnc' : NoConsumedLoc (storeAllocRef S r v) (.val (.loc ⟨r, cells.length⟩)) :=
        noConsumedLoc_storeAllocRef hnc1
      have hns' : StackNoConsumedLoc (storeAllocRef S r v) F :=
        stackNoConsumedLoc_mono (fun t ht => noConsumedLoc_storeAllocRef ht) hns
      refine ConfigTypingLinCov.mk (ST := storeTyAppendCell ST r a)
        (bound := bound) (a := .ref r a) (b := b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial ?_ ?_ ?_ ?_ ?_
      · rw [storeTyAppendCell_length]; exact hle
      · exact activeBelow_appendCell hact
      · exact storeOk_alloc_l0 hstore hst hs hlen hawf hal0
          (rtyping_val_strengthen hv (Nat.succ_le_of_lt hrlt) hawf rfl)
      · exact storeLin_alloc_l0 hsl hst hs hlen hal0
      · exact storeUnlocked_alloc_l0 hsu r v
      · exact .rVal hval
      · exact stackTyping_cells_mono
          (stCellsLeBelow_of_cellsLe (stCellsLe_appendCell ST r a) hle)
          (by rw [storeTyAppendCell_length]) hstack
      · rw [hself, List.nil_append, stackObligs_storeAllocRef hs]
        exact hacc'
      · exact stackCoverAll_store_irrel F hstk
      · exact storeCoverAll_alloc_l0 hs hcv hstc
      · exact hnc'
      · exact hns'
      · exact ContAccounting.of_le hcont
          (fun k => by
            have hvnil := contOcc_val_nil_of_l0 k (sizeOf v) v rfl hv hal0
            simp only [contOccCfg, contOcc, hvnil]
            omega)
          (fun k => rfl)

/-- `Step.refNewDangled` is excluded by `StoreOk`: `rRefNew` names its region `r` as active in
    the store typing, so the runtime store cannot have freed it (nor lost it). -/
theorem step_refNewDangled_lin_cov {ST : StoreTy} {S : Store} {bound : Nat} {a b : RTy}
    {r : Nat} {v : EVal 0}
    [ContTableOk K]
    (hstore : StoreOk ST S)
    (hrt : RTyping ST bound RCtx.empty (.refNew r v) a)
    (hlook : S[r]? = some RegionState.freed ∨ S[r]? = none) :
    ConfigTypingLinCov (.trapped .dangled) b := by
  exfalso
  cases hrt with
  | rRefNew hrlt hst hal0 hawf hv =>
      rename_i tys
      have hty := hstore.2 r
      rcases hlook with hl | hl
      · rw [hl, hst] at hty
        exact hty
      · rw [hl, hst] at hty
        exact hty

/-- `Step.fixBeta` for the covered configuration typing.  The unfolding replaces the recursion
    variable by the recursive closure `recLam e`, which owns exactly the obligations of the
    body it is substituted into: `lin_subst0_perm` therefore replays the accounting, and
    `coverAll_subst0` replays the cover. -/
theorem step_fixBeta_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {e : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.fix (.lam e)) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.fix (.lam e)) ++ stackObligs S F))
    (hcv : CoverAll S (.fix (.lam e)))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.fix (.lam e)) F K)
    (hnc : NoConsumedLoc S (.fix (.lam e))) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (subst0 (.recLam e) e) F S K) b := by
  cases hrt with
  | rFix hrec hv =>
      cases hv with
      | rLam hrle hawf _ hbody hok =>
          have hrec' : RTyping ST bound RCtx.empty (.recLam e) a :=
            .rRecLam (rty_wf_mono hrle hawf) hawf hrec
              (rtyping_weaken_bound hbody (Nat.zero_le _)) hok
          have hacc0 : LinAccounting S
              (valObligs S (.recLam e) ++ exprObligs S e ++ stackObligs S F) := by
            have h := hacc
            rw [show exprObligs S (.fix (.lam e)) = valObligs S (.lam e) from rfl,
              valObligs_lam] at h
            exact h
          have hperm : List.Perm (exprObligs S (subst0 (.recLam e) e) ++ stackObligs S F)
              (valObligs S (.recLam e) ++ exprObligs S e ++ stackObligs S F) :=
            (lin_subst0_perm hstore hsl (.recLam e) e hrec' hok).append_right _
          have hcont' : ContAccounting (subst0 (.recLam e) e) F K :=
            ContAccounting.of_le hcont
              (fun k => by
                simp only [contOccCfg, contOcc,
                  contOcc_subst0_eq_zero (e := e) (v := .recLam e) (k := k) (by rfl)]
                omega)
              (fun k => rfl)
          refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (rtyping_subst0 (rtyping_weaken_bound hbody hrle) rctx_extend_zero hrec')
            hstack ?_ ?_ hstk hstc ?_ ?_ hcont'
          · exact linAccounting_perm hacc0 hperm.symm
          · exact coverAll_subst0 (.recLam e) e hcv hcv
          · exact noConsumedLoc_subst0 hnc hnc
          · exact hns

/-- **`Step.fixRecBeta`**: unfolding `fix (recLam e)` into a `letReg` whose body re-enters the
    fixed point.  The recursive closure owns no obligation (`valObligs (.recLam e) = []`) and
    its body is typed at runtime bound `0`, so it contains no location literal
    (`exprObligs_nil_of_noLoc`) and no continuation handle (`contOcc_typing_zero`); every
    configuration invariant is therefore carried across untouched. -/
theorem step_fixRecBeta_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {a b : RTy} {F : List Frame} {e : EExpr 1}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.fix (.recLam e)) a)
    (hstack : StackTyping ST bound F a b)
    (hacc : LinAccounting S (exprObligs S (.fix (.recLam e)) ++ stackObligs S F))
    (hcv : CoverAll S (.fix (.recLam e)))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.fix (.recLam e)) F K)
    (hnc : NoConsumedLoc S (.fix (.recLam e))) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running (.letReg (subst0 (.recLam e) e) (.fix (.var 0))) F S K) b := by
  cases hrt with
  | rFix hrecOk hv =>
      cases hv with
      | rRecLam hwf hwf0 _ hbody hok =>
          have hrec' : RTyping ST bound RCtx.empty (.recLam e) (.arrow 0 a a) :=
            .rRecLam hwf hwf0 rfl hbody hok
          have hA : RTyping ST bound RCtx.empty (subst0 (.recLam e) e) (.arrow 0 a a) :=
            rtyping_subst0 (rtyping_weaken_bound hbody (Nat.zero_le bound)) rctx_extend_zero hrec'
          have hawf0 : a.wf 0 := by
            have := hwf0
            simpa [RTy.wf, RTy.wfB, Bool.and_eq_true] using this
          have hawfb : a.wf bound := rty_wf_mono (Nat.zero_le bound) hawf0
          have hbody2 : RTyping ST bound (RCtx.extend (.arrow 0 a a) RCtx.empty)
              (.fix (.var 0)) a :=
            .rFix hrecOk (.rVar rctx_extend_zero hwf)
          have hbinder : BinderOK (.arrow 0 a a) (.fix (.var 0)) := binderOK_l0 (n := 0) _ rfl
          have hnoe : exprObligs S e = [] := by
            refine exprObligs_nil_of_noLoc (t := e) ?_
            exact noLoc_of_rtyping_zero hbody rfl
          have hperm : List.Perm (exprObligs S (subst0 (.recLam e) e))
              (valObligs S (.recLam e) ++ exprObligs S e) :=
            lin_subst0_perm hstore hsl (.recLam e) e hrec' hok
          have hAnil : exprObligs S (subst0 (.recLam e) e) = [] := by
            have hlen := hperm.length_eq
            rw [show valObligs S (.recLam e) = ([] : List Loc) from rfl, hnoe,
              List.nil_append] at hlen
            exact List.eq_nil_of_length_eq_zero hlen
          have hself : exprObligs S (.letReg (subst0 (.recLam e) e) (.fix (.var 0)))
              = exprObligs S (subst0 (.recLam e) e) := by
            simp [exprObligs, termObligsσ, liftOblig]
          refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
            (.rLetReg hA hwf hawfb hbody2 hbinder) hstack ?_ ?_ hstk hstc ?_ hns ?_
          · rw [hself, hAnil, List.nil_append]
            have h := hacc
            rw [show exprObligs S (.fix (.recLam e)) = valObligs S (.recLam e) from rfl,
              show valObligs S (.recLam e) = ([] : List Loc) from rfl,
              List.nil_append] at h
            exact h
          · exact ⟨coverAll_subst0 (.recLam e) e hcv hcv, trivial⟩
          · exact ⟨noConsumedLoc_subst0 hnc hnc, trivial⟩
          · refine ContAccounting.of_le hcont (fun k => ?_) (fun k => rfl)
            have hz : contOcc k (subst0 (.recLam e) e) = 0 := by
              rw [contOcc_subst0_eq_zero (e := e) (v := .recLam e) (k := k) (by rfl)]
              exact contOcc_typing_zero k hbody rfl
            have hdst : contOcc k
                (.letReg (subst0 (.recLam e) e) (.fix (.var (0 : Fin 1)))) = 0 := by
              show contOcc k (subst0 (.recLam e) e)
                  + contOcc k (.fix (.var (0 : Fin 1))) = 0
              rw [hz]
              rfl
            have hsrc2 : contOcc k (.fix (.recLam e)) = 0 := rfl
            simp only [contOccCfg, hdst, hsrc2]
            omega

/-- `CoverAll` is stable under arbitrary variable renaming.  (The `.case` obligation-flow
    clauses are re-indexed through `termObligsσ_ren` and the fact that `liftOblig` commutes
    with `liftRen`.) -/
theorem coverAll_ren {S : Store} :
    ∀ {n m : Nat} (ρ : Fin n → Fin m) {s : TermSort} (t : ETerm s n),
      CoverAll S t → CoverAll S (renETerm ρ t)
  | _, _, _, _, .var _ => fun _ => trivial
  | _, _, _, _, .unit => fun _ => trivial
  | _, _, _, _, .loc _ => fun _ => trivial
  | _, _, _, _, .algPass => fun _ => trivial
  | _, _, _, _, .algAct => fun _ => trivial
  | _, _, _, _, .contP _ => fun _ => trivial
  | _, _, _, _, .contD _ => fun _ => trivial
  | _, _, _, _, .capture => fun _ => trivial
  | _, _, _, _, .allocLin _ => fun _ => trivial
  | _, _, ρ, _, .lam e => fun h => coverAll_ren (liftRen ρ) e h
  | _, _, ρ, _, .recLam e => fun h => coverAll_ren (liftRen ρ) e h
  | _, _, ρ, _, .borReg _ e => fun h => coverAll_ren (liftRen ρ) e h
  | _, _, ρ, _, .pair v1 v2 => fun h => ⟨coverAll_ren ρ v1 h.1, coverAll_ren ρ v2 h.2⟩
  | _, _, ρ, _, .app v1 v2 => fun h => ⟨coverAll_ren ρ v1 h.1, coverAll_ren ρ v2 h.2⟩
  | _, _, ρ, _, .replace v1 v2 => fun h => ⟨coverAll_ren ρ v1 h.1, coverAll_ren ρ v2 h.2⟩
  | _, _, ρ, _, .letReg e1 e2 => fun h =>
      ⟨coverAll_ren ρ e1 h.1, coverAll_ren (liftRen ρ) e2 h.2⟩
  | _, _, ρ, _, .split v e => fun h =>
      ⟨coverAll_ren ρ v h.1, coverAll_ren (liftRen (liftRen ρ)) e h.2⟩
  | _, _, ρ, _, .unroll v e => fun h =>
      ⟨coverAll_ren ρ v h.1, coverAll_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .withAlgPass v e => fun h =>
      ⟨coverAll_ren ρ v h.1, coverAll_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .withAlgAct v e => fun h =>
      ⟨coverAll_ren ρ v h.1, coverAll_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .resume vK _ v => fun h =>
      ⟨coverAll_ren ρ vK h.1, coverAll_ren ρ v h.2⟩
  | _, _, ρ, _, .inl v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .inr v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .roll v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .val v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .fix v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .absurd v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .refNew _ v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .get v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .projRef _ v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .consumeLin v => fun h => coverAll_ren ρ v h
  | _, _, ρ, _, .case v e1 e2 => fun h =>
      ⟨coverAll_ren ρ v h.1,
       coverAll_ren (liftRen ρ) e1 h.2.1,
       coverAll_ren (liftRen ρ) e2 h.2.2.1,
       fun S' σ' l hl => by
         have hc : (fun x => liftOblig σ' (liftRen ρ x)) = liftOblig (fun y => σ' (ρ y)) := by
           funext x
           cases x using Fin.cases with
           | zero => rfl
           | succ k => rfl
         rw [termObligsσ_ren (S := S') (liftRen ρ) (fun x => rfl) e1, hc] at hl
         have hv' := h.2.2.2.1 S' (fun y => σ' (ρ y)) l hl
         rw [termObligsσ_ren (S := S') ρ (fun x => rfl) v,
           termObligsσ_ren (S := S') (liftRen ρ) (fun x => rfl) e2, hc]
         exact hv',
       fun S' σ' l hl => by
         have hc : (fun x => liftOblig σ' (liftRen ρ x)) = liftOblig (fun y => σ' (ρ y)) := by
           funext x
           cases x using Fin.cases with
           | zero => rfl
           | succ k => rfl
         rw [termObligsσ_ren (S := S') (liftRen ρ) (fun x => rfl) e2, hc] at hl
         have hv' := h.2.2.2.2 S' (fun y => σ' (ρ y)) l hl
         rw [termObligsσ_ren (S := S') ρ (fun x => rfl) v,
           termObligsσ_ren (S := S') (liftRen ρ) (fun x => rfl) e1, hc]
         exact hv'⟩

/-- `NoConsumedLoc` is stable under arbitrary variable renaming (renaming never touches a
    location literal). -/
theorem noConsumedLoc_ren {S : Store} :
    ∀ {n m : Nat} (ρ : Fin n → Fin m) {s : TermSort} (t : ETerm s n),
      NoConsumedLoc S t → NoConsumedLoc S (renETerm ρ t)
  | _, _, _, _, .var _ => fun _ => trivial
  | _, _, _, _, .unit => fun _ => trivial
  | _, _, _, _, .loc _ => fun h => h
  | _, _, _, _, .algPass => fun _ => trivial
  | _, _, _, _, .algAct => fun _ => trivial
  | _, _, _, _, .contP _ => fun _ => trivial
  | _, _, _, _, .contD _ => fun _ => trivial
  | _, _, _, _, .capture => fun _ => trivial
  | _, _, _, _, .allocLin _ => fun _ => trivial
  | _, _, ρ, _, .lam e => fun h => noConsumedLoc_ren (liftRen ρ) e h
  | _, _, ρ, _, .recLam e => fun h => noConsumedLoc_ren (liftRen ρ) e h
  | _, _, ρ, _, .borReg _ e => fun h => noConsumedLoc_ren (liftRen ρ) e h
  | _, _, ρ, _, .pair v1 v2 => fun h => ⟨noConsumedLoc_ren ρ v1 h.1, noConsumedLoc_ren ρ v2 h.2⟩
  | _, _, ρ, _, .app v1 v2 => fun h => ⟨noConsumedLoc_ren ρ v1 h.1, noConsumedLoc_ren ρ v2 h.2⟩
  | _, _, ρ, _, .replace v1 v2 => fun h =>
      ⟨noConsumedLoc_ren ρ v1 h.1, noConsumedLoc_ren ρ v2 h.2⟩
  | _, _, ρ, _, .letReg e1 e2 => fun h =>
      ⟨noConsumedLoc_ren ρ e1 h.1, noConsumedLoc_ren (liftRen ρ) e2 h.2⟩
  | _, _, ρ, _, .split v e => fun h =>
      ⟨noConsumedLoc_ren ρ v h.1, noConsumedLoc_ren (liftRen (liftRen ρ)) e h.2⟩
  | _, _, ρ, _, .unroll v e => fun h =>
      ⟨noConsumedLoc_ren ρ v h.1, noConsumedLoc_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .withAlgPass v e => fun h =>
      ⟨noConsumedLoc_ren ρ v h.1, noConsumedLoc_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .withAlgAct v e => fun h =>
      ⟨noConsumedLoc_ren ρ v h.1, noConsumedLoc_ren (liftRen ρ) e h.2⟩
  | _, _, ρ, _, .resume vK _ v => fun h =>
      ⟨noConsumedLoc_ren ρ vK h.1, noConsumedLoc_ren ρ v h.2⟩
  | _, _, ρ, _, .inl v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .inr v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .roll v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .val v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .fix v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .absurd v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .refNew _ v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .get v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .projRef _ v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .consumeLin v => fun h => noConsumedLoc_ren ρ v h
  | _, _, ρ, _, .case v e1 e2 => fun h =>
      ⟨noConsumedLoc_ren ρ v h.1, noConsumedLoc_ren (liftRen ρ) e1 h.2.1,
       noConsumedLoc_ren (liftRen ρ) e2 h.2.2⟩

/-- **`Step.appRecBeta`**: applying a recursive closure `recLam e` to `v` unfolds one step into
    a `letReg` that binds the unfolded body and re-applies it to `v`.  The closure's body is
    typed at runtime bound `0`, hence contains no location literal and no continuation handle;
    `rRecLam` also forces the arrow's region to be `0` (from `a.wf 0`), so the `letReg` binder
    is droppable and every invariant is carried across untouched. -/
theorem step_appRecBeta_lin_cov {ST : StoreTy} {S : Store} {K : List ContCell} {bound : Nat}
    {b c : RTy} {F : List Frame} {e : EExpr 1} {v : EVal 0}
    [ContTableOk K]
    (hle : bound ≤ ST.length) (hact : ActiveBelow bound ST)
    (hstore : StoreOk ST S) (hsl : StoreLin ST S) (hsu : StoreUnlocked S)
    (hrt : RTyping ST bound RCtx.empty (.app (.recLam e) v) c)
    (hstack : StackTyping ST bound F c b)
    (hacc : LinAccounting S (exprObligs S (.app (.recLam e) v) ++ stackObligs S F))
    (hcv : CoverAll S (.app (.recLam e) v))
    (hstk : StackCoverAll S F) (hstc : StoreCoverAll S)
    (hcont : ContAccounting (.app (.recLam e) v) F K)
    (hnc : NoConsumedLoc S (.app (.recLam e) v)) (hns : StackNoConsumedLoc S F) :
    ConfigTypingLinCov (.running
      (.letReg (subst0 (.recLam e) e) (.app (.var 0) (renETerm Fin.succ v))) F S K) b := by
  obtain ⟨r, a0, hv1, hv2⟩ :
      ∃ (r : Nat) (a0 : RTy),
        RTyping ST bound RCtx.empty (.recLam e) (RTy.arrow r a0 c) ∧
        RTyping ST bound RCtx.empty v a0 := by
    cases hrt with
    | rApp h1 h2 => exact ⟨_, _, h1, h2⟩
  cases hv1 with
  | rRecLam hwf hwf0 _ hbody hok =>
      -- `rRecLam` requires the arrow type to be well formed at bound `0`, which forces its
      -- region to be `0`; the `letReg` binder is then droppable (`l0`).
      have hr0 : r = 0 := by
        have h : (decide (r ≤ 0) && a0.wfB r && c.wfB r) = true := hwf0
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        have h1 : decide (r ≤ 0) = true := h.1.1
        rw [decide_eq_true_eq] at h1
        omega
      subst hr0
      have ha0wf0 : a0.wf 0 := by
        have h : (decide (0 ≤ bound) && a0.wfB 0 && c.wfB 0) = true := hwf
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        exact h.1.2
      have hcwf0 : c.wf 0 := by
        have h : (decide (0 ≤ bound) && a0.wfB 0 && c.wfB 0) = true := hwf
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        exact h.2
      have hrle : 0 ≤ bound := Nat.zero_le bound
      have hcwf : c.wf bound := rty_wf_mono hrle hcwf0
      have hrec' : RTyping ST bound RCtx.empty (.recLam e) (.arrow 0 a0 c) :=
        .rRecLam hwf hwf0 rfl hbody hok
      have hA : RTyping ST bound RCtx.empty (subst0 (.recLam e) e) (.arrow 0 a0 c) :=
        rtyping_subst0 (rtyping_weaken_bound hbody (Nat.zero_le bound)) rctx_extend_zero hrec'
      have hrv : RTyping ST bound (RCtx.extend (.arrow 0 a0 c) RCtx.empty)
          (renETerm Fin.succ v) a0 :=
        rtyping_ren (ST := ST) (bound := bound) (Γ := RCtx.empty) (Γ' := RCtx.extend (.arrow 0 a0 c) RCtx.empty) (a := a0)
          Fin.succ hv2 (fun x => Fin.elim0 x)
      have hB : RTyping ST bound (RCtx.extend (.arrow 0 a0 c) RCtx.empty)
          (.app (.var 0) (renETerm Fin.succ v)) c :=
        .rApp (.rVar rctx_extend_zero hwf) hrv
      have hbinder : BinderOK (.arrow 0 a0 c) (.app (.var 0) (renETerm Fin.succ v)) :=
        binderOK_l0 (n := 0) _ rfl
      have hnoe : exprObligs S e = [] :=
        exprObligs_nil_of_noLoc (noLoc_of_rtyping_zero hbody rfl)
      have hperm : List.Perm (exprObligs S (subst0 (.recLam e) e))
          (valObligs S (.recLam e) ++ exprObligs S e) :=
        lin_subst0_perm hstore hsl (.recLam e) e hrec' hok
      have hAnil : exprObligs S (subst0 (.recLam e) e) = [] := by
        have hlen := hperm.length_eq
        rw [show valObligs S (.recLam e) = ([] : List Loc) from rfl, hnoe,
          List.nil_append] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      have hren : termObligsσ S (liftOblig (fun _ => ([] : List Loc)))
          (renETerm Fin.succ v) = valObligs S v := by
        rw [termObligsσ_ren (S := S) (Fin.succ) (fun x => rfl)]
        have hnil : (fun x : Fin 0 => liftOblig (fun _ => ([] : List Loc)) (Fin.succ x))
            = (fun _ : Fin 0 => ([] : List Loc)) := by
          funext x
          exact Fin.elim0 x
        rw [hnil]
        rfl
      have hself : exprObligs S
          (.letReg (subst0 (.recLam e) e) (.app (.var 0) (renETerm Fin.succ v)))
          = exprObligs S (subst0 (.recLam e) e) ++ valObligs S v := by
        simp [exprObligs, termObligsσ, liftOblig, hren]
      have hsrc : exprObligs S (.app (.recLam e) v) = valObligs S v := by
        simp [exprObligs, termObligsσ, valObligs]
      have hncA : NoConsumedLoc S (subst0 (.recLam e) e) :=
        noConsumedLoc_subst0 hnc.1 hnc.1
      have hncV : NoConsumedLoc S (renETerm Fin.succ v) := noConsumedLoc_ren Fin.succ v hnc.2
      have hcvA : CoverAll S (subst0 (.recLam e) e) :=
        coverAll_subst0 (.recLam e) e hcv.1 hcv.1
      have hcvV : CoverAll S (renETerm Fin.succ v) := coverAll_ren Fin.succ v hcv.2
      refine ConfigTypingLinCov.mk hle hact hstore hsl hsu
        (.rLetReg hA hwf hcwf hB hbinder) hstack ?_ ?_ hstk hstc ?_ hns ?_
      · rw [hself, hAnil, List.nil_append]
        rw [hsrc] at hacc
        exact hacc
      · exact ⟨hcvA, ⟨trivial, hcvV⟩⟩
      · exact ⟨hncA, ⟨trivial, hncV⟩⟩
      · refine ContAccounting.of_le hcont (fun k => ?_) (fun k => rfl)
        have hz : contOcc k (subst0 (.recLam e) e) = 0 := by
          rw [contOcc_subst0_eq_zero (e := e) (v := .recLam e) (k := k) (by rfl)]
          exact contOcc_typing_zero k hbody rfl
        have hfix : contOcc k (.app (.var (0 : Fin 1)) (renETerm Fin.succ v) : EExpr 1)
            = contOcc k v := by
          simp only [contOcc, contOcc_ren k Fin.succ v]
          omega
        have hdst : contOcc k
            (.letReg (subst0 (.recLam e) e) (.app (.var (0 : Fin 1)) (renETerm Fin.succ v)))
            = contOcc k v := by
          show contOcc k (subst0 (.recLam e) e)
              + contOcc k (.app (.var (0 : Fin 1)) (renETerm Fin.succ v)) = contOcc k v
          rw [hz, hfix, Nat.zero_add]
        have hsrc2 : contOcc k (.app (.recLam e) v) = contOcc k v := by simp [contOcc]
        simp only [contOccCfg, hdst, hsrc2]
        omega

/-! ### 11.15 Single-step preservation, multi-step preservation and type safety -/

/-- **Single-step preservation** for the covered, exactly-accounted configuration typing.
    Every transition is one of the `_cov` helpers above: the store-access forms
    (`refNew`, `get`, `replace`, `projRef`) through the region-aware `StoreOk`/`StoreLin`
    invariants, the linear forms (`allocLin`, `consumeLin`) through cell-level monotonicity,
    the fixed-point unfolding `fixBeta` through the accounting-neutral recursive closure, and
    the three trap transitions by ruling them out. -/
theorem step_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → Step st st' → ConfigTypingLinCov st' b := by
  intro hc hstep
  cases hc with
  | mk hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hnc hns hcont =>
    cases hstep with
    | letPush =>
        exact step_letPush_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | letBind =>
        cases hrt with
        | rVal hv =>
            exact step_letBind_lin_cov hle hact hstore hsl hsu hv hstack hacc hcv
              hstk.1 hstk.2 hstc hcont hnc hns
    | letExit =>
        cases hrt with
        | rVal hv =>
            exact step_letExit_lin_cov hle hact hstore hsl hsu hv hstack hacc
              (noLive_of_letMark hle (.rVal hv) hstack hacc) hcv hstk hstc hcont hnc hns
    | appBeta =>
        exact step_appBeta_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | splitPair =>
        exact step_splitPair_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | caseInl =>
        exact step_caseInl_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | caseInr =>
        exact step_caseInr_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | unrollRoll =>
        exact step_unrollRoll_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | projRefFst hlook =>
        exact step_projRefFst_lin_cov hle hact hstore hsl hsu hrt hstack hlook hacc hstk hstc
          hcont hnc hns
    | projRefSnd hlook =>
        exact step_projRefSnd_lin_cov hle hact hstore hsl hsu hrt hstack hlook hacc hstk hstc
          hcont hnc hns
    | resumeContD hkc hused =>
        exact step_resumeContD_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc
          hkc hused hcont hnc hns
    | resumeReentered hkc hused =>
        exact (resume_reentered_unreachable hcont hkc hused).elim
    | resumeDangled hnone =>
        exact (resume_dangled_unreachable hcont hnone).elim
    | captureOk =>
        cases hrt
    | getOk hlook =>
        exact step_getOk_lin_cov hle hact hstore hsl hsu hrt hstack hlook hacc hstk hstc hcont
          hnc hns
    | getDangled hlook =>
        exact step_getDangled_lin_cov hstore hrt hlook
    | replaceOk hlook =>
        cases hrt with
        | rReplace hv1 hv2 =>
            cases hv1 with
            | rLoc hlt hst hcell hml hwf =>
                refine step_replaceOk_lin_cov hle hact hstore hsl hsu
                  (.rLoc hlt hst hcell hml hwf) hv2 hstack hlook ?_ hcv.2 hstk hstc hcont
                  hnc hns
                rw [exprObligs_replace, List.append_assoc] at hacc
                exact hacc
    | replaceDangled hlook =>
        exact step_replaceDangled_lin_cov hstore hrt hlook
    | withAlgPassEnter =>
        exact step_withAlgPassEnter_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv
          hstk hstc hcont hnc hns
    | withAlgActEnter =>
        refine step_withAlgActEnter_lin_cov hle hact hstore hsl hsu hrt hstack ?_
          hcv.2 hstk hstc hcont hnc hns
        rw [exprObligs_withAlgAct] at hacc
        exact hacc
    | promptReturn =>
        cases hrt with
        | rVal hv =>
            exact step_promptReturn_lin_cov hle hact hstore hsl hsu hv hstack hacc
              (noLive_of_prompt hle (.rVal hv) hstack hacc) hcv hstk hstc hcont hnc hns
    | letExitLeaked hlook hleak =>
        exact step_letExitLeaked_lin_cov hle hrt hstack hacc hlook hleak
    | promptReturnLeaked hlook hleak =>
        exact step_promptReturnLeaked_lin_cov hle hrt hstack hacc hlook hleak
    | refNewOk hs =>
        cases hrt with
        | rRefNew hrlt hst hal0 hawf hv =>
            refine step_refNewOk_lin_cov hle hact hstore hsl hsu ?_ hstack hs hacc hcv hstk
              hstc hcont hnc hns
            exact .rRefNew hrlt hst hal0 hawf hv
    | refNewDangled hlook =>
        exact step_refNewDangled_lin_cov hstore hrt hlook
    | fixBeta =>
        exact step_fixBeta_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | fixRecBeta =>
        exact step_fixRecBeta_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | appRecBeta =>
        exact step_appRecBeta_lin_cov hle hact hstore hsl hsu hrt hstack hacc hcv hstk hstc hcont
          hnc hns
    | allocLinOk hs =>
        exact step_allocLinOk_lin_cov hle hact hstore hsl hsu hrt hstack hs hacc hstk hstc hcont
          hnc hns
    | allocLinDangled hlook =>
        exact step_allocLinDangled_lin_cov hstore hrt hlook
    | consumeLinOk =>
        exact step_consumeLinOk_lin_cov hle hact hstore hsl hsu hrt hstack hacc hstk hstc hcont
          hnc hns
    | consumeLinDangled hlook =>
        exact step_consumeLinDangled_lin_cov hstore hrt hlook
    | consumeLinLeaked hlook hcell hlock =>
        exact step_consumeLinLeaked_lin_cov hsu hrt hlook hcell hlock
    | consumeLinConsumed hlook hcell hlock hcons =>
        exact step_consumeLinConsumed_lin_cov hsl hrt hnc hlook hcell hlock hcons
  | captureMk hle hact hstore hsl hsu hpos hstack hslice hacc hstk hstc hns hcont =>
      cases hstep with
      | captureOk =>
          exact step_captureOk_lin_cov hle hact hstore hsl hsu hpos hstack hslice hacc
            hstk hstc hcont hns

/-- **Multi-step preservation.** -/
theorem stepStar_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → StepStar st st' → ConfigTypingLinCov st' b := by
  intro hc hstar
  suffices h : ∀ {a c : MachineState}, StepStar a c → ConfigTypingLinCov a b →
      ConfigTypingLinCov c b from h hstar hc
  intro a c hstar'
  induction hstar' with
  | refl => exact id
  | tail hstep _ ih => exact fun hc => ih (step_preservation_lin_cov hc hstep)

/-- **Type safety of the exactly-accounted layer**: a covered, exactly-accounted
    configuration never reaches a trapped state, so `.dangled`, `.leaked` and `.reentered`
    are all unreachable from it. -/

theorem type_safety_no_trap_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → StepStar st st' → ¬ st'.isTrapped := by
  intro hc hstar htrap
  have hpres := stepStar_preservation_lin_cov hc hstar
  match st' with
  | .running e F S K => simp [MachineState.isTrapped] at htrap
  | .trapped t => exact ConfigTypingLinCov.notTrapped hpres

end Irinquia.Proofs
