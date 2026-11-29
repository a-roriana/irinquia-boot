import Runtime
import Proofs.LinAccounting
import Proofs.RValOblig

set_option linter.unusedSimpArgs false

/-!
# Computable linear obligations for the erased Layer 1 runtime

This file supplies the **obligation function** half of the Layer 1.5 ownership merge in its
workable (computable) form.  The Layer 1.5 judgment `LValTyping … O` *outputs* the obligation
list, and its substitution algebra is easy only because that calculus has no binders.  On the
Layer 1 runtime syntax a purely syntactic `subObligs` is not well-defined: whether `.loc l`
owns `[l]` depends on whether the cell at `l` is a live `l1` cell, which is a property of the
*store*, not of the term.  Making the obligation type-directed would require re-indexing
every `RTyping` derivation; keeping it *store-relative* keeps it computable.

We define, for the existing (affine) `RTyping`/`StackTyping`:

* `locLin S l` / `locOblig S l` -- `l` is a live `l1` cell / its obligation list `[l]` or `[]`;
* `termObligsσ σ t` -- the obligations of the live value subterms of `t` under the
  per-variable assignment `σ` (the bound variable of every binder owns nothing, i.e. `σ` is
  lifted by `liftOblig`);
* `exprObligs`/`stackObligs` -- the closed forms (`σ ≡ []`).

The identities proved here are the ones a preservation proof consumes:

* `mem_locOblig`        -- membership is exactly `IsUnconsumedLinR`;
* `…_append_region`     -- appending a fresh empty region does not change obligations;
* `termObligs_lt`       -- every obligation of a typeable term lies below the typing bound;
* `rtyping_oblig_lt`, `stackTyping_oblig_lt` -- the closed, `letMark`-aware forms used at
  region exit (the computable counterparts of Layer 1.5's `lval_oblig_lt`/`lstack_oblig_lt`).

`rval_l0_empty` records the droppability fact at the value level: a value typed `l0` owns
nothing (in the `RValO` judgment of `Proofs/RValOblig.lean`).  In the full linearized
`ConfigTyping`, this is the lemma that lets a droppable binder be dropped without losing an
obligation.
-/

namespace Irinquia.Proofs

/-! ## 1. Store-relative location obligations -/

/-- Decidable form: `l` is an unconsumed linear (`l1`) cell of the store. -/


theorem locLin_iff (S : Store) (l : Loc) :
    locLin S l = true ↔ IsUnconsumedLinR S l := by
  unfold locLin IsUnconsumedLinR
  cases hs : S[l.regId]? with
  | none => simp
  | some rs =>
      cases rs with
      | freed => simp
      | active cells =>
          cases hc : cells[l.cellId]? with
          | none => simp [hc]
          | some cell =>
              simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨cells, cell, rfl, hc, h1, h2⟩
              · rintro ⟨cells', cell', hs', hc', h1, h2⟩
                cases hs'
                rw [hc] at hc'
                cases hc'
                exact ⟨h1, h2⟩

theorem mem_locOblig {S : Store} {l l' : Loc} :
    l' ∈ locOblig S l ↔ l' = l ∧ IsUnconsumedLinR S l := by
  unfold locOblig
  cases h : locLin S l with
  | false =>
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨-, hun⟩
      exact absurd ((locLin_iff S l).mpr hun) (by simp [h])
  | true =>
      simp only [List.mem_singleton]
      exact ⟨fun he => ⟨he, (locLin_iff S l).mp h⟩, fun ⟨he, _⟩ => he⟩

/-! ## 2. Value and expression obligation functions -/

/-! ## 3. Region-append invariance -/

theorem locLin_append_region (S : Store) (l : Loc) :
    locLin (S ++ [RegionState.active []]) l = locLin S l := by
  unfold locLin
  by_cases hlt : l.regId < S.length
  · rw [List.getElem?_append_left hlt]
  · have hge : S.length ≤ l.regId := by omega
    rw [List.getElem?_append_right hge]
    rw [List.getElem?_eq_none hge]
    by_cases h0 : l.regId - S.length = 0
    · rw [h0]
      simp only [List.getElem?_cons_zero, List.getElem?_nil]
    · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]

theorem locOblig_append_region (S : Store) (l : Loc) :
    locOblig (S ++ [RegionState.active []]) l = locOblig S l := by
  unfold locOblig
  rw [locLin_append_region]

theorem termObligsσ_append_region (S : Store) {n : Nat} (σ : Fin n → List Loc) :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ (S ++ [RegionState.active []]) σ t = termObligsσ S σ t
  | _, .var _        => rfl
  | _, .unit         => rfl
  | _, .loc l        => locOblig_append_region S l
  | _, .lam e        => termObligsσ_append_region S (liftOblig σ) e
  | _, .recLam _     => rfl
  | _, .capture      => rfl
  | _, .pair v1 v2   => by
      simp only [termObligsσ, termObligsσ_append_region S σ v1,
        termObligsσ_append_region S σ v2]
  | _, .inl v        => termObligsσ_append_region S σ v
  | _, .inr v        => termObligsσ_append_region S σ v
  | _, .roll v       => termObligsσ_append_region S σ v
  | _, .algPass      => rfl
  | _, .algAct       => rfl
  | _, .contP _      => rfl
  | _, .contD _      => rfl
  | _, .val v        => termObligsσ_append_region S σ v
  | _, .app v1 v2    => by
      simp only [termObligsσ, termObligsσ_append_region S σ v1,
        termObligsσ_append_region S σ v2]
  | _, .letReg e1 e2 => by
      simp only [termObligsσ, termObligsσ_append_region S σ e1,
        termObligsσ_append_region S (liftOblig σ) e2]
  | _, .split v e    => by
      simp only [termObligsσ, termObligsσ_append_region S σ v,
        termObligsσ_append_region S (liftOblig (liftOblig σ)) e]
  | _, .case v e1 e2 => by
      simp only [termObligsσ, termObligsσ_append_region S σ v,
        termObligsσ_append_region S (liftOblig σ) e1,
        termObligsσ_append_region S (liftOblig σ) e2]
  | _, .unroll v e   => by
      simp only [termObligsσ, termObligsσ_append_region S σ v,
        termObligsσ_append_region S (liftOblig σ) e]
  | _, .fix v        => termObligsσ_append_region S σ v
  | _, .absurd v     => termObligsσ_append_region S σ v
  | _, .borReg _ e   => by
      simp only [termObligsσ, termObligsσ_append_region S (liftOblig σ) e]
  | _, .refNew v     => termObligsσ_append_region S σ v
  | _, .get v        => termObligsσ_append_region S σ v
  | _, .replace v1 v2 => by
      simp only [termObligsσ, termObligsσ_append_region S σ v1,
        termObligsσ_append_region S σ v2]
  | _, .projRef _ v  => termObligsσ_append_region S σ v
  | _, .withAlgPass v e => by
      simp only [termObligsσ, termObligsσ_append_region S σ v,
        termObligsσ_append_region S (liftOblig σ) e]
  | _, .withAlgAct v e => by
      simp only [termObligsσ, termObligsσ_append_region S σ v,
        termObligsσ_append_region S (liftOblig σ) e]
  | _, .resume vK _ v => by
      simp only [termObligsσ, termObligsσ_append_region S σ vK,
        termObligsσ_append_region S σ v]
  | _, .allocLin _   => rfl
  | _, .consumeLin v => termObligsσ_append_region S σ v

theorem stackObligs_append_region (S : Store) (F : List Frame) :
    stackObligs (S ++ [RegionState.active []]) F = stackObligs S F := by
  induction F with
  | nil => rfl
  | cons f rest ih =>
      cases f with
      | letCont e2 =>
          simp only [stackObligs, exprObligs, ih]
          rw [termObligsσ_append_region]
      | letMark i => simp only [stackObligs, ih]
      | prompt p => simp only [stackObligs, ih]

/-! ## 4. Obligations lie below the typing bound -/

theorem liftOblig_zero {n : Nat} :
    @liftOblig n (fun _ => ([] : List Loc)) = (fun (_ : Fin (n + 1)) => []) := by
  funext x
  cases x using Fin.cases with
  | zero => simp [liftOblig]
  | succ x => simp [liftOblig, Fin.cases_succ]

theorem termObligs_lt :
    ∀ (m : Nat) {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat} {Γ : RCtx n}
      {t : ETerm s n} {a : RTy} {S : Store},
      sizeOf t = m → bound ≤ ST.length → RTyping ST bound Γ t a →
      ∀ l ∈ termObligsσ S (fun _ => []) t,
        l.regId < bound ∧ ∃ (cells : List RTy) (a' : RTy),
          ST[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = some a' := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro ST bound s n Γ t a S hm hble h
    cases h with
    | rVar hx hwf => intro l hl; simp [termObligsσ] at hl
    | rUnit => intro l hl; simp [termObligsσ] at hl
    | rAllocLin hlt hst => intro l hl; simp [termObligsσ] at hl
    | rConsumeLin hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.consumeLin.sizeOf_spec] at hm; omega)
          rfl hble hv l hl
    | rAlgPass hwf => intro l hl; simp [termObligsσ] at hl
    | rAlgAct hwf => intro l hl; simp [termObligsσ] at hl
    | rContP hp => intro l hl; simp [termObligsσ] at hl
    | rContD hwf => intro l hl; simp [termObligsσ] at hl
    | rLam hle hwfa hwfb hbody hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        obtain ⟨hlt, cells, a', hst, hcell⟩ :=
          ih (sizeOf _) (by rw [ETerm.lam.sizeOf_spec] at hm; omega) rfl
            (by omega) hbody l hl
        exact ⟨by omega, cells, a', hst, hcell⟩
    | rLoc hlt hst hcell hml hwf =>
        intro l hl
        obtain ⟨rfl, -⟩ := mem_locOblig.mp hl
        exact ⟨hlt, _, _, hst, hcell⟩
    | rLinLoc hlt hst hcell =>
        intro l hl
        obtain ⟨rfl, -⟩ := mem_locOblig.mp hl
        exact ⟨hlt, _, _, hst, hcell⟩
    | rPair hv1 hv2 =>
        intro l hl
        simp only [termObligsσ, List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) rfl hble hv1 l h1
        · exact ih (sizeOf _) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) rfl hble hv2 l h2
    | rInl hv hwf =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.inl.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rInr hv hwf =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.inr.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rRoll hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rVal hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.val.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rAbsurd hv hwf =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.absurd.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rGet hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.get.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rProjRefFst hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.projRef.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rProjRefSnd hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.projRef.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rApp hv1 hv2 =>
        intro l hl
        simp only [termObligsσ, List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.app.sizeOf_spec] at hm; omega) rfl hble hv1 l h1
        · exact ih (sizeOf _) (by rw [ETerm.app.sizeOf_spec] at hm; omega) rfl hble hv2 l h2
    | rReplace hv1 hv2 =>
        intro l hl
        simp only [termObligsσ, List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) rfl hble hv1 l h1
        · exact ih (sizeOf _) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) rfl hble hv2 l h2
    | rResume hvK hv =>
        intro l hl
        simp only [termObligsσ, List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) rfl hble hvK l h1
        · exact ih (sizeOf _) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) rfl hble hv l h2
    | rLetReg hv hwa hwb hb hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) rfl hble hv l h1
        · exact ih (sizeOf _) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) rfl hble hb l h2
    | rUnroll hv hwf hb hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) rfl hble hv l h1
        · exact ih (sizeOf _) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) rfl hble hb l h2
    | rWithAlgPass hv hb hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) rfl hble hv l h1
        · exact ih (sizeOf _) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) rfl hble hb l h2
    | rSplit hv hb hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero, liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.split.sizeOf_spec] at hm; omega) rfl hble hv l h1
        · exact ih (sizeOf _) (by rw [ETerm.split.sizeOf_spec] at hm; omega) rfl hble hb l h2
    | rCase hv hb1 hb2 hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h12 | h3
        · rcases h12 with h1 | h2
          · exact ih (sizeOf _) (by rw [ETerm.case.sizeOf_spec] at hm; omega) rfl hble hv l h1
          · exact ih (sizeOf _) (by rw [ETerm.case.sizeOf_spec] at hm; omega) rfl hble hb1 l h2
        · exact ih (sizeOf _) (by rw [ETerm.case.sizeOf_spec] at hm; omega) rfl hble hb2 l h3
    | rBorReg hx hwf hb hok =>
        intro l hl
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        exact ih (sizeOf _) (by rw [ETerm.borReg.sizeOf_spec] at hm; omega) rfl hble hb l hl
    | rWithAlgAct _ hv hwf hbody hok =>
        intro l hl
        have htlen : (ST.take bound).length = bound := by
          simp only [List.length_take]
          omega
        have hagree : STCellsLeBelow bound ST (ST.take bound) := by
          intro j hj
          have hget : (ST.take bound)[j]? = ST[j]? := by
            simp only [List.getElem?_take]
            simp [hj]
          rw [hget]
          exact cellListLe_refl _
        have hbody' := hbody (ST.take bound) bound (Nat.le_refl _) htlen.symm hagree
        have hble' : bound + 1 ≤ (ST.take bound ++ [RegTy.active []]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [termObligsσ] at hl
        rw [liftOblig_zero] at hl
        simp only [List.mem_append] at hl
        rcases hl with h1 | h2
        · exact ih (sizeOf _) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) rfl hble hv l h1
        · have hres := ih (sizeOf _) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega)
            rfl hble' hbody' l h2
          obtain ⟨hlt, cells, a', hst, hcell⟩ := hres
          have hget : (ST.take bound ++ [RegTy.active []])[bound]? = some (RegTy.active []) := by
            have hb0 : bound - (ST.take bound).length = 0 := by omega
            rw [List.getElem?_append_right (by omega), hb0]
            simp
          have hne : l.regId ≠ bound := by
            intro heq
            rw [heq] at hst
            rw [hget] at hst
            cases hst
            simp at hcell
          have hlt' : l.regId < bound := by omega
          refine ⟨hlt', cells, a', ?_, hcell⟩
          have htake : (ST.take bound)[l.regId]? = ST[l.regId]? := by
            simp only [List.getElem?_take]
            have hltb : l.regId < bound := by omega
            simp [hltb]
          rw [List.getElem?_append_left (by omega)] at hst
          rw [← htake]
          exact hst
    | rRecLam hwf hwa hrec hbody hok => intro l hl; simp [termObligsσ] at hl
    | rFix hrec hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.fix.sizeOf_spec] at hm; omega) rfl hble hv l hl
    | rRefNew hlt hst hlin hawf hv =>
        intro l hl
        exact ih (sizeOf _) (by rw [ETerm.refNew.sizeOf_spec] at hm; omega) rfl hble hv l hl

theorem rtyping_oblig_lt {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy} {S : Store}
    (h : RTyping ST bound Γ t a) (hble : bound ≤ ST.length) :
    ∀ l ∈ termObligsσ S (fun _ => []) t, l.regId < bound :=
  fun l hl => (termObligs_lt (sizeOf t) rfl hble h l hl).1

/-- Every obligation carried by the evaluation stack lies in a region below the stack's
    typing bound.  At a `letMark i` frame the stack below is typed at the frame's outer
    bound `outerBound ≤ i < i + 1`, so no obligation of the freed region `i` can survive
    here: this is what rules out an undischarged `l1` cell at region exit. -/
theorem stackTyping_oblig_lt :
    ∀ {ST : StoreTy} {bound : Nat} {F : List Frame} {a b : RTy} {S : Store},
      StackTyping ST bound F a b → bound ≤ ST.length →
      ∀ l ∈ stackObligs S F, l.regId < bound := by
  intro ST bound F a b S h hble
  induction h with
  | sNil => intro l hl; simp [stackObligs] at hl
  | sLetCont hwfa hwfb hbody _ _ ih =>
      intro l hl
      simp only [stackObligs, List.mem_append] at hl
      rcases hl with h1 | h2
      · exact rtyping_oblig_lt hbody hble l h1
      · exact ih hble l h2
  | sLetMark hle hlt hfr hwf _ ih =>
      intro l hl
      have := ih (by omega) l hl
      omega
  | sPrompt hle hlt hfr hwf _ ih =>
      intro l hl
      have := ih (by omega) l hl
      omega

/-! ## 5. `rval_l0_empty` for the value-level obligation judgment -/

/-- A value typed at a droppable (`l0`) type owns no linear obligation.  This is the
    `rval_l0_empty` shape used at the discard positions of the linearized typing rules. -/
theorem rval_l0_empty {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n}
    {a : RTy} {O : List Loc} (h : RValO ST bound Γ v a O)
    (hl0 : a.modality.lower = .l0) : O = [] := by
  induction h with
  | var => rfl
  | unit => rfl
  | loc => rfl
  | linLoc => simp [RTy.modality, Modality.lin] at hl0
  | lam => rfl
  | recLam => rfl
  | pair _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := modality_meet_lower_l0 hl0
      rw [ih1 h1, ih2 h2]
      rfl
  | inl _ _ ih => exact ih (rty_modality_sum_l0 hl0).1
  | inr _ _ ih => exact ih (rty_modality_sum_l0 hl0).2
  | roll _ ih => exact ih hl0
  | algPass => rfl
  | algAct => rfl
  | contP => rfl
  | contD => simp [RTy.modality, Modality.lin] at hl0

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 6. Pointwise cell helpers and `storeUpdate` invariance -/

theorem RCell.withVal_getElem?_self {cells : List RCell} {c : Nat} {cell : RCell} {v : EVal 0}
    (hc : cells[c]? = some cell) :
    (RCell.withVal cells c v)[c]? = some { cell with val := v } := by
  unfold RCell.withVal
  rw [hc]
  exact List.getElem?_set_self (list_getElem?_some_lt hc)

theorem RCell.withVal_getElem?_ne {cells : List RCell} {c i : Nat} {v : EVal 0}
    (h : c ≠ i) : (RCell.withVal cells c v)[i]? = cells[i]? := by
  unfold RCell.withVal
  cases hc : cells[c]? with
  | none => rfl
  | some cell =>
      exact List.getElem?_set_ne (a := { cell with val := v }) h

theorem RCell.withVal_locLin {cells : List RCell} {c i : Nat} {v : EVal 0} :
    (match (RCell.withVal cells c v)[i]? with
     | some cell => decide (cell.mod.lower = Lower.l1) && decide (cell.consumed = false)
     | none => false) =
    (match cells[i]? with
     | some cell => decide (cell.mod.lower = Lower.l1) && decide (cell.consumed = false)
     | none => false) := by
  by_cases h : i = c
  · rw [h]
    cases hc : cells[c]? with
    | none => simp [RCell.withVal, hc]
    | some cell =>
        rw [RCell.withVal_getElem?_self hc]
  · rw [RCell.withVal_getElem?_ne (Ne.symm h)]

theorem locLin_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {l' : Loc} :
    locLin (storeUpdate S l v) l' = locLin S l' := by
  unfold locLin
  by_cases hr : l'.regId = l.regId
  · rw [hr]
    cases hs : S[l.regId]? with
    | none => simp [storeUpdate, hs]
    | some rs =>
        cases rs with
        | freed => simp [storeUpdate, hs]
        | active cells =>
            cases hc : cells[l.cellId]? with
            | none =>
                rw [show storeUpdate S l v = S.set l.regId (.active cells) from by
                  simp [storeUpdate, hs, hc, RCell.withVal]]
                have hset : (S.set l.regId (.active cells))[l.regId]? =
                    some (.active cells) :=
                  List.getElem?_set_self (list_getElem?_some_lt hs)
                simp only [hset, hs]
            | some cell =>
                rw [show (storeUpdate S l v)[l.regId]? =
                    some (.active (cells.set l.cellId { cell with val := v })) from by
                  rw [storeUpdate_getElem?_self hs hc (list_getElem?_some_lt hs)]]
                simp only [hs, hc]
                by_cases hce : l'.cellId = l.cellId
                · rw [hce]
                  rw [List.getElem?_set_self (list_getElem?_some_lt hc)]
                  simp [hc]
                · rw [List.getElem?_set_ne (Ne.symm hce)]
  · rw [show (storeUpdate S l v)[l'.regId]? = S[l'.regId]? from
      storeUpdate_getElem?_ne hr]

theorem locOblig_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {l' : Loc} :
    locOblig (storeUpdate S l v) l' = locOblig S l' := by
  unfold locOblig
  rw [locLin_storeUpdate]

theorem termObligsσ_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {n : Nat}
    (σ : Fin n → List Loc) :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ (storeUpdate S l v) σ t = termObligsσ S σ t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .loc l' => by
      simp only [termObligsσ]
      exact locOblig_storeUpdate
  | _, .pair v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v1, termObligsσ_storeUpdate σ v2]
  | _, .inl v => termObligsσ_storeUpdate σ v
  | _, .inr v => termObligsσ_storeUpdate σ v
  | _, .roll v => termObligsσ_storeUpdate σ v
  | _, .lam e => termObligsσ_storeUpdate (liftOblig σ) e
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => termObligsσ_storeUpdate σ v
  | _, .app v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v1, termObligsσ_storeUpdate σ v2]
  | _, .letReg e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ e1,
        termObligsσ_storeUpdate (liftOblig σ) e2]
  | _, .split v e => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v,
        termObligsσ_storeUpdate (liftOblig (liftOblig σ)) e]
  | _, .case v e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v,
        termObligsσ_storeUpdate (liftOblig σ) e1, termObligsσ_storeUpdate (liftOblig σ) e2]
  | _, .unroll v e => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v,
        termObligsσ_storeUpdate (liftOblig σ) e]
  | _, .fix v => termObligsσ_storeUpdate σ v
  | _, .absurd v => termObligsσ_storeUpdate σ v
  | _, .borReg _ e => by
      simp only [termObligsσ, termObligsσ_storeUpdate (liftOblig σ) e]
  | _, .refNew v => termObligsσ_storeUpdate σ v
  | _, .get v => termObligsσ_storeUpdate σ v
  | _, .replace v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v1, termObligsσ_storeUpdate σ v2]
  | _, .projRef _ v => termObligsσ_storeUpdate σ v
  | _, .withAlgPass v e => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v,
        termObligsσ_storeUpdate (liftOblig σ) e]
  | _, .withAlgAct v e => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ v,
        termObligsσ_storeUpdate (liftOblig σ) e]
  | _, .resume vK _ v => by
      simp only [termObligsσ, termObligsσ_storeUpdate σ vK, termObligsσ_storeUpdate σ v]
  | _, .allocLin _ => rfl
  | _, .consumeLin v => termObligsσ_storeUpdate σ v

theorem exprObligs_storeUpdate {S : Store} {l : Loc} {v : EVal 0} {n : Nat}
    (e : EExpr n) : exprObligs (storeUpdate S l v) e = exprObligs S e := by
  unfold exprObligs
  exact termObligsσ_storeUpdate (fun _ => []) e

theorem stackObligs_storeUpdate {S : Store} (l : Loc) (v : EVal 0) (F : List Frame) :
    stackObligs (storeUpdate S l v) F = stackObligs S F := by
  induction F with
  | nil => rfl
  | cons f rest ih =>
      cases f with
      | letCont e2 =>
          simp only [stackObligs, exprObligs_storeUpdate, ih]
      | letMark i => simp only [stackObligs, ih]
      | prompt p => simp only [stackObligs, ih]

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 7. `storeFree` invariance and accounting filtering -/

theorem liftOblig_filter {n : Nat} (σ : Fin n → List Loc) (i : Nat) :
    liftOblig (fun x => (σ x).filter (fun l => decide (l.regId ≠ i))) =
      fun y => (liftOblig σ y).filter (fun l => decide (l.regId ≠ i)) := by
  funext y
  cases y using Fin.cases with
  | zero => simp [liftOblig]
  | succ y => simp [liftOblig]

theorem locLin_storeFree {S : Store} {i : Nat} {l : Loc} :
    locLin (storeFree S i) l = if l.regId = i then false else locLin S l := by
  unfold locLin
  by_cases h : l.regId = i
  · rw [h]
    by_cases hlt : i < S.length
    · rw [storeFree_getElem?_self hlt]
      simp
    · rw [storeFree_getElem?]
      simp [hlt]
  · rw [storeFree_getElem?_ne (Ne.symm h)]
    simp [h]

theorem locOblig_storeFree {S : Store} {i : Nat} {l : Loc} :
    locOblig (storeFree S i) l = if l.regId = i then [] else locOblig S l := by
  unfold locOblig
  rw [locLin_storeFree]
  by_cases h : l.regId = i <;> simp [h]

theorem termObligsσ_storeFree {S : Store} {i : Nat} {n : Nat} (σ : Fin n → List Loc) :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ (storeFree S i) (fun x => (σ x).filter (fun l => decide (l.regId ≠ i))) t
        = (termObligsσ S σ t).filter (fun l => decide (l.regId ≠ i))
  | _, .var x => rfl
  | _, .unit => rfl
  | _, .loc l => by
      simp only [termObligsσ]
      rw [locOblig_storeFree]
      cases hl : locLin S l with
      | false =>
          have h0 : locOblig S l = [] := by simp [locOblig, hl]
          rw [h0]
          by_cases h : l.regId = i <;> simp [h]
      | true =>
          have h0 : locOblig S l = [l] := by simp [locOblig, hl]
          rw [h0]
          by_cases h : l.regId = i <;> simp [h]
  | _, .pair v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree σ v1, termObligsσ_storeFree σ v2,
        List.filter_append]
  | _, .inl v => termObligsσ_storeFree σ v
  | _, .inr v => termObligsσ_storeFree σ v
  | _, .roll v => termObligsσ_storeFree σ v
  | _, .lam e => by
      simp only [termObligsσ]
      rw [liftOblig_filter]
      exact termObligsσ_storeFree (liftOblig σ) e
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => termObligsσ_storeFree σ v
  | _, .app v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree σ v1, termObligsσ_storeFree σ v2,
        List.filter_append]
  | _, .letReg e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeFree σ e1, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e2, List.filter_append]
  | _, .split v e => by
      simp only [termObligsσ, termObligsσ_storeFree σ v, liftOblig_filter,
        termObligsσ_storeFree (liftOblig (liftOblig σ)) e, List.filter_append]
  | _, .case v e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeFree σ v, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e1, termObligsσ_storeFree (liftOblig σ) e2,
        List.filter_append]
  | _, .unroll v e => by
      simp only [termObligsσ, termObligsσ_storeFree σ v, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e, List.filter_append]
  | _, .fix v => termObligsσ_storeFree σ v
  | _, .absurd v => termObligsσ_storeFree σ v
  | _, .borReg _ e => by
      simp only [termObligsσ, List.filter_append, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e]
  | _, .refNew v => termObligsσ_storeFree σ v
  | _, .get v => termObligsσ_storeFree σ v
  | _, .replace v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeFree σ v1, termObligsσ_storeFree σ v2,
        List.filter_append]
  | _, .projRef _ v => termObligsσ_storeFree σ v
  | _, .withAlgPass v e => by
      simp only [termObligsσ, termObligsσ_storeFree σ v, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e, List.filter_append]
  | _, .withAlgAct v e => by
      simp only [termObligsσ, termObligsσ_storeFree σ v, liftOblig_filter,
        termObligsσ_storeFree (liftOblig σ) e, List.filter_append]
  | _, .resume vK _ v => by
      simp only [termObligsσ, termObligsσ_storeFree σ vK, termObligsσ_storeFree σ v,
        List.filter_append]
  | _, .allocLin _ => rfl
  | _, .consumeLin v => termObligsσ_storeFree σ v

theorem exprObligs_storeFree {S : Store} {i : Nat} {n : Nat} (e : EExpr n) :
    exprObligs (storeFree S i) e =
      (exprObligs S e).filter (fun l => decide (l.regId ≠ i)) := by
  unfold exprObligs
  exact termObligsσ_storeFree (fun _ => []) e

theorem stackObligs_storeFree {S : Store} (i : Nat) (F : List Frame) :
    stackObligs (storeFree S i) F =
      (stackObligs S F).filter (fun l => decide (l.regId ≠ i)) := by
  induction F with
  | nil => rfl
  | cons f rest ih =>
      cases f with
      | letCont e2 =>
          simp only [stackObligs, exprObligs_storeFree, ih, List.filter_append]
      | letMark i => simp only [stackObligs, ih]
      | prompt p => simp only [stackObligs, ih]

theorem linAccounting_perm {S : Store} {O O' : List Loc} (h : LinAccounting S O)
    (hp : List.Perm O O') : LinAccounting S O' :=
  ⟨hp.nodup_iff.mp h.1, fun l => (h.2 l).trans hp.mem_iff⟩

theorem linAccounting_filter_free {S : Store} {O : List Loc} (h : LinAccounting S O)
    (i : Nat) :
    LinAccounting (storeFree S i) (O.filter (fun l => decide (l.regId ≠ i))) := by
  refine ⟨h.1.filter _, fun l => ?_⟩
  rw [List.mem_filter]
  constructor
  · rintro ⟨cells, cell, hs, hc, hm, hcon⟩
    rw [storeFree_getElem?] at hs
    split at hs
    · split at hs <;> cases hs
    · rename_i hne
      exact ⟨(h.2 l).mp ⟨cells, cell, hs, hc, hm, hcon⟩,
        decide_eq_true (fun hh => hne hh.symm)⟩
  · rintro ⟨hmem, hp⟩
    obtain ⟨cells, cell, hs, hc, hm, hcon⟩ := (h.2 l).mpr hmem
    refine ⟨cells, cell, ?_, hc, hm, hcon⟩
    have hne : i ≠ l.regId := fun hh => (of_decide_eq_true hp) hh.symm
    rw [storeFree_getElem?_ne hne]
    exact hs

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 8. `storeConsumeLinear` invariance -/

theorem locLin_storeConsumeLinear_self {S : Store} {l : Loc} :
    locLin (storeConsumeLinear S l) l = false := by
  unfold locLin
  cases hs : S[l.regId]? with
  | none => simp [storeConsumeLinear, hs]
  | some rs =>
      cases rs with
      | freed => simp [storeConsumeLinear, hs]
      | active cells =>
          cases hc : cells[l.cellId]? with
          | none => simp [storeConsumeLinear, hs, hc]
          | some cell =>
              rw [storeConsumeLinear_getElem?_self hs hc]
              have hset : (cells.set l.cellId { cell with consumed := true })[l.cellId]? =
                  some { cell with consumed := true } :=
                List.getElem?_set_self (list_getElem?_some_lt hc)
              simp only [hset]
              simp

theorem locLin_storeConsumeLinear_ne {S : Store} {l l' : Loc} (h : l' ≠ l) :
    locLin (storeConsumeLinear S l) l' = locLin S l' := by
  unfold locLin
  by_cases hr : l'.regId = l.regId
  · rw [hr]
    cases hs : S[l.regId]? with
    | none => simp [storeConsumeLinear, hs]
    | some rs =>
        cases rs with
        | freed => simp [storeConsumeLinear, hs]
        | active cells =>
            cases hc : cells[l.cellId]? with
            | none => simp [storeConsumeLinear, hs, hc]
            | some cell =>
                have hce : l'.cellId ≠ l.cellId := by
                  intro hh
                  exact h (by cases l'; cases l; simp_all)
                rw [storeConsumeLinear_getElem?_self hs hc]
                simp only [List.getElem?_set_ne (Ne.symm hce)]
  · rw [storeConsumeLinear_getElem?_ne (l' := ⟨l'.regId, 0⟩) (Ne.symm hr)]

theorem locOblig_storeConsumeLinear_self {S : Store} {l : Loc} :
    locOblig (storeConsumeLinear S l) l = [] := by
  unfold locOblig
  rw [locLin_storeConsumeLinear_self]

theorem locOblig_storeConsumeLinear_ne {S : Store} {l l' : Loc} (h : l' ≠ l) :
    locOblig (storeConsumeLinear S l) l' = locOblig S l' := by
  unfold locOblig
  rw [locLin_storeConsumeLinear_ne h]

theorem liftOblig_filter_consume {n : Nat} (σ : Fin n → List Loc) (l : Loc) :
    liftOblig (fun x => (σ x).filter (fun l' => decide (l' ≠ l))) =
      fun y => (liftOblig σ y).filter (fun l' => decide (l' ≠ l)) := by
  funext y
  cases y using Fin.cases with
  | zero => simp [liftOblig]
  | succ y => simp [liftOblig]

theorem termObligsσ_storeConsumeLinear {S : Store} {l : Loc} {n : Nat}
    (σ : Fin n → List Loc) :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ (storeConsumeLinear S l)
          (fun x => (σ x).filter (fun l' => decide (l' ≠ l))) t
        = (termObligsσ S σ t).filter (fun l' => decide (l' ≠ l))
  | _, .var x => rfl
  | _, .unit => rfl
  | _, .loc l' => by
      simp only [termObligsσ]
      by_cases h : l' = l
      · rw [h]
        rw [locOblig_storeConsumeLinear_self]
        cases hl : locLin S l with
        | false => simp [locOblig, hl]
        | true =>
            have h0 : locOblig S l = [l] := by simp [locOblig, hl]
            rw [h0]
            simp [ne_eq]
      · rw [locOblig_storeConsumeLinear_ne h]
        cases hl : locLin S l' with
        | false => simp [locOblig, hl]
        | true =>
            have h0 : locOblig S l' = [l'] := by simp [locOblig, hl]
            rw [h0]
            simp [h]
  | _, .pair v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v1,
        termObligsσ_storeConsumeLinear σ v2, List.filter_append]
  | _, .inl v => termObligsσ_storeConsumeLinear σ v
  | _, .inr v => termObligsσ_storeConsumeLinear σ v
  | _, .roll v => termObligsσ_storeConsumeLinear σ v
  | _, .lam e => by
      simp only [termObligsσ]
      rw [liftOblig_filter_consume]
      exact termObligsσ_storeConsumeLinear (liftOblig σ) e
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => termObligsσ_storeConsumeLinear σ v
  | _, .app v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v1,
        termObligsσ_storeConsumeLinear σ v2, List.filter_append]
  | _, .letReg e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ e1,
        liftOblig_filter_consume, termObligsσ_storeConsumeLinear (liftOblig σ) e2,
        List.filter_append]
  | _, .split v e => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v,
        liftOblig_filter_consume,
        termObligsσ_storeConsumeLinear (liftOblig (liftOblig σ)) e, List.filter_append]
  | _, .case v e1 e2 => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v,
        liftOblig_filter_consume, termObligsσ_storeConsumeLinear (liftOblig σ) e1,
        termObligsσ_storeConsumeLinear (liftOblig σ) e2, List.filter_append]
  | _, .unroll v e => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v,
        liftOblig_filter_consume, termObligsσ_storeConsumeLinear (liftOblig σ) e,
        List.filter_append]
  | _, .fix v => termObligsσ_storeConsumeLinear σ v
  | _, .absurd v => termObligsσ_storeConsumeLinear σ v
  | _, .borReg _ e => by
      simp only [termObligsσ, List.filter_append, liftOblig_filter_consume,
        termObligsσ_storeConsumeLinear (liftOblig σ) e]
  | _, .refNew v => termObligsσ_storeConsumeLinear σ v
  | _, .get v => termObligsσ_storeConsumeLinear σ v
  | _, .replace v1 v2 => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v1,
        termObligsσ_storeConsumeLinear σ v2, List.filter_append]
  | _, .projRef _ v => termObligsσ_storeConsumeLinear σ v
  | _, .withAlgPass v e => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v,
        liftOblig_filter_consume, termObligsσ_storeConsumeLinear (liftOblig σ) e,
        List.filter_append]
  | _, .withAlgAct v e => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ v,
        liftOblig_filter_consume, termObligsσ_storeConsumeLinear (liftOblig σ) e,
        List.filter_append]
  | _, .resume vK _ v => by
      simp only [termObligsσ, termObligsσ_storeConsumeLinear σ vK,
        termObligsσ_storeConsumeLinear σ v, List.filter_append]
  | _, .allocLin _ => rfl
  | _, .consumeLin v => termObligsσ_storeConsumeLinear σ v

theorem exprObligs_storeConsumeLinear {S : Store} {l : Loc} {n : Nat} (e : EExpr n) :
    exprObligs (storeConsumeLinear S l) e =
      (exprObligs S e).filter (fun l' => decide (l' ≠ l)) := by
  unfold exprObligs
  exact termObligsσ_storeConsumeLinear (fun _ => []) e

theorem stackObligs_storeConsumeLinear {S : Store} (l : Loc) (F : List Frame) :
    stackObligs (storeConsumeLinear S l) F =
      (stackObligs S F).filter (fun l' => decide (l' ≠ l)) := by
  induction F with
  | nil => rfl
  | cons f rest ih =>
      cases f with
      | letCont e2 =>
          simp only [stackObligs, exprObligs_storeConsumeLinear, ih, List.filter_append]
      | letMark i => simp only [stackObligs, ih]
      | prompt p => simp only [stackObligs, ih]

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 9. Unlocked stores -/

theorem storeAllocLinear_getElem?_rel {S : Store} {r j : Nat} :
    (storeAllocLinear S r)[j]? =
      match S[r]? with
      | some (.active cells) =>
          if j = r then some (.active (cells ++ [linCell])) else S[j]?
      | _ => S[j]? := by
  unfold storeAllocLinear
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

end Irinquia.Proofs

namespace Irinquia.Proofs


theorem storeUnlocked_append_region {S : Store} (h : StoreUnlocked S) :
    StoreUnlocked (S ++ [RegionState.active []]) := by
  intro j c cells cell hs hc
  rw [List.getElem?_append] at hs
  split at hs
  · exact h j c cells cell hs hc
  · have h0 : j - S.length = 0 := list_getElem?_singleton hs
    rw [h0] at hs
    simp only [List.getElem?_cons_zero, Option.some.injEq, RegionState.active.injEq] at hs
    cases hs
    simp at hc

theorem storeUnlocked_free {S : Store} (h : StoreUnlocked S) (i : Nat) :
    StoreUnlocked (storeFree S i) := by
  intro j c cells cell hs hc
  rw [storeFree_getElem?] at hs
  split at hs
  · split at hs <;> cases hs
  · exact h j c cells cell hs hc

theorem storeUnlocked_allocLinear {S : Store} (h : StoreUnlocked S) (r : Nat) :
    StoreUnlocked (storeAllocLinear S r) := by
  intro j c cells cell hs hc
  rw [storeAllocLinear_getElem?_rel] at hs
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
            · rw [List.getElem?_append_left (l₂ := [linCell]) hclt] at hc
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

theorem storeUnlocked_consumeLinear {S : Store} (h : StoreUnlocked S) (l : Loc) :
    StoreUnlocked (storeConsumeLinear S l) := by
  intro j c cells cell hs hc
  by_cases hjr : j = l.regId
  · rw [hjr] at hs
    cases hs0 : S[l.regId]? with
    | none =>
        rw [show storeConsumeLinear S l = S from by simp [storeConsumeLinear, hs0]] at hs
        exact h l.regId c cells cell hs hc
    | some rs =>
        cases rs with
        | freed =>
            rw [show storeConsumeLinear S l = S from by simp [storeConsumeLinear, hs0]] at hs
            exact h l.regId c cells cell hs hc
        | active cells0 =>
            cases hc0 : cells0[l.cellId]? with
            | none =>
                rw [show storeConsumeLinear S l = S from by
                  simp [storeConsumeLinear, hs0, hc0]] at hs
                exact h l.regId c cells cell hs hc
            | some cell0 =>
                rw [storeConsumeLinear_getElem?_self hs0 hc0] at hs
                have hcells : cells = cells0.set l.cellId { cell0 with consumed := true } := by
                  injection hs with h1
                  injection h1 with h2
                  exact h2.symm
                rw [hcells] at hc
                by_cases hce : c = l.cellId
                · rw [hce] at hc
                  have hcellset : (cells0.set l.cellId { cell0 with consumed := true })[l.cellId]? =
                      some { cell0 with consumed := true } :=
                    List.getElem?_set_self (list_getElem?_some_lt hc0)
                  simp only [hcellset, Option.some.injEq] at hc
                  cases hc
                  show cell0.locked = false
                  exact h l.regId l.cellId cells0 cell0 hs0 hc0
                · rw [List.getElem?_set_ne (Ne.symm hce)] at hc
                  exact h l.regId c cells0 cell hs0 hc
  · rw [storeConsumeLinear_getElem?_ne (l' := ⟨j, 0⟩) (Ne.symm hjr)] at hs
    exact h j c cells cell hs hc

theorem storeUnlocked_update {S : Store} (h : StoreUnlocked S) (l : Loc) (v : EVal 0) :
    StoreUnlocked (storeUpdate S l v) := by
  intro j c cells cell hs hc
  cases hs0 : S[l.regId]? with
  | none =>
      rw [show storeUpdate S l v = S from by simp [storeUpdate, hs0]] at hs
      exact h j c cells cell hs hc
  | some rs =>
      cases rs with
      | freed =>
          rw [show storeUpdate S l v = S from by simp [storeUpdate, hs0]] at hs
          exact h j c cells cell hs hc
      | active cells0 =>
          by_cases hjr : j = l.regId
          · rw [hjr] at hs
            cases hc0 : cells0[l.cellId]? with
            | none =>
                have hval : storeUpdate S l v = S.set l.regId (.active cells0) := by
                  simp [storeUpdate, hs0, hc0, RCell.withVal]
                rw [hval] at hs
                have hset : (S.set l.regId (.active cells0))[l.regId]? =
                    some (.active cells0) :=
                  List.getElem?_set_self (list_getElem?_some_lt hs0)
                simp only [hset] at hs
                have hcells : cells = cells0 := by
                  injection hs with h1
                  injection h1 with h2
                  exact h2.symm
                rw [hcells] at hc
                exact h l.regId c cells0 cell hs0 hc
            | some cell0 =>
                rw [storeUpdate_getElem?_self hs0 hc0 (list_getElem?_some_lt hs0)] at hs
                have hcells : cells = cells0.set l.cellId { cell0 with val := v } := by
                  injection hs with h1
                  injection h1 with h2
                  exact h2.symm
                rw [hcells] at hc
                by_cases hce : c = l.cellId
                · rw [hce] at hc
                  have hcellset : (cells0.set l.cellId { cell0 with val := v })[l.cellId]? =
                      some { cell0 with val := v } :=
                    List.getElem?_set_self (list_getElem?_some_lt hc0)
                  simp only [hcellset, Option.some.injEq] at hc
                  cases hc
                  show cell0.locked = false
                  exact h l.regId l.cellId cells0 cell0 hs0 hc0
                · rw [List.getElem?_set_ne (Ne.symm hce)] at hc
                  exact h l.regId c cells0 cell hs0 hc
          · rw [storeUpdate_getElem?_ne hjr] at hs
            exact h j c cells cell hs hc

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 10. Obligation algebra under substitution -/

/-- A renaming agrees with an obligation assignment on one binder level. -/
theorem liftOblig_agree {n m : Nat} {ρ : Fin n → Fin m} {σ : Fin n → List Loc}
    {τ : Fin m → List Loc} (h : ∀ x, τ (ρ x) = σ x) :
    ∀ y : Fin (n + 1), liftOblig τ (liftRen ρ y) = liftOblig σ y := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact h k

/-- Obligations are invariant under a renaming whose obligation assignment matches the
    source one along the renaming.  This is the general form needed once closures are
    traversed: their bodies live under `liftRen`/`liftOblig`, which the companion
    `liftOblig_agree` handles. -/
theorem termObligsσ_ren {S : Store} :
    ∀ {n m : Nat} (ρ : Fin n → Fin m) {σ : Fin n → List Loc} {τ : Fin m → List Loc},
      (∀ x, τ (ρ x) = σ x) →
      ∀ {s : TermSort} (t : ETerm s n), termObligsσ S τ (renETerm ρ t) = termObligsσ S σ t
  | _, _, _, _, _, h, _, .var y => h y
  | _, _, _, _, _, _, _, .unit => rfl
  | _, _, _, _, _, _, _, .loc _ => rfl
  | _, _, ρ, _, _, h, _, .lam e => by
      simp only [renETerm, termObligsσ]
      exact termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e
  | _, _, _, _, _, _, _, .recLam _ => rfl
  | _, _, _, _, _, _, _, .capture => rfl
  | _, _, ρ, _, _, h, _, .pair v1 v2 => by
      simp only [renETerm, termObligsσ, termObligsσ_ren ρ h v1, termObligsσ_ren ρ h v2]
  | _, _, ρ, _, _, h, _, .inl v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .inr v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .roll v => termObligsσ_ren ρ h v
  | _, _, _, _, _, _, _, .algPass => rfl
  | _, _, _, _, _, _, _, .algAct => rfl
  | _, _, _, _, _, _, _, .contP _ => rfl
  | _, _, _, _, _, _, _, .contD _ => rfl
  | _, _, ρ, _, _, h, _, .val v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .app v1 v2 => by
      simp only [renETerm, termObligsσ, termObligsσ_ren ρ h v1, termObligsσ_ren ρ h v2]
  | _, _, ρ, _, _, h, _, .letReg e1 e2 => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h e1]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e2]
  | _, _, ρ, _, _, h, _, .split v e => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h v]
      rw [termObligsσ_ren (liftRen (liftRen ρ)) (liftOblig_agree (liftOblig_agree h)) e]
  | _, _, ρ, _, _, h, _, .case v e1 e2 => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h v]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e1]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e2]
  | _, _, ρ, _, _, h, _, .unroll v e => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h v]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e]
  | _, _, ρ, _, _, h, _, .fix v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .absurd v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .borReg x e => by
      simp only [renETerm, termObligsσ]
      rw [h x]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e]
  | _, _, ρ, _, _, h, _, .refNew v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .get v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .replace v1 v2 => by
      simp only [renETerm, termObligsσ, termObligsσ_ren ρ h v1, termObligsσ_ren ρ h v2]
  | _, _, ρ, _, _, h, _, .projRef _ v => termObligsσ_ren ρ h v
  | _, _, ρ, _, _, h, _, .withAlgPass v e => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h v]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e]
  | _, _, ρ, _, _, h, _, .withAlgAct v e => by
      simp only [renETerm, termObligsσ]
      rw [termObligsσ_ren ρ h v]
      rw [termObligsσ_ren (liftRen ρ) (liftOblig_agree h) e]
  | _, _, ρ, _, _, h, _, .resume vK _ v => by
      simp only [renETerm, termObligsσ, termObligsσ_ren ρ h vK, termObligsσ_ren ρ h v]
  | _, _, _, _, _, _, _, .allocLin _ => rfl
  | _, _, ρ, _, _, h, _, .consumeLin v => termObligsσ_ren ρ h v

theorem termObligsσ_ren_succ_lift {S : Store} {m : Nat} (σ : Fin m → List Loc) :
    ∀ (v : EVal m), termObligsσ S (liftOblig σ) (renETerm Fin.succ v) = termObligsσ S σ v :=
  fun v => termObligsσ_ren (S := S) (σ := σ) (τ := liftOblig σ) Fin.succ (fun _ => rfl) v

theorem termObligsσ_liftSub {S : Store} {n m : Nat} {τ : Fin n → EVal m}
    {σ : Fin m → List Loc} :
    (fun y : Fin (n + 1) => termObligsσ S (liftOblig σ) (liftSub τ y)) =
      liftOblig (fun x => termObligsσ S σ (τ x)) := by
  funext y
  cases y using Fin.cases with
  | zero => rfl
  | succ y =>
      show termObligsσ S (liftOblig σ) (renETerm Fin.succ (τ y)) = termObligsσ S σ (τ y)
      exact termObligsσ_ren_succ_lift σ (τ y)

theorem termObligsσ_subETerm {S : Store} {n m : Nat} {τ : Fin n → EVal m}
    {σ : Fin m → List Loc} :
    ∀ {s : TermSort} (t : ETerm s n),
      termObligsσ S σ (subETerm τ t) =
        termObligsσ S (fun x => termObligsσ S σ (τ x)) t
  | _, .var x => rfl
  | _, .unit => rfl
  | _, .loc _ => rfl
  | _, .lam e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e]
      rw [termObligsσ_liftSub (σ := σ) (τ := τ)]
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .pair v1 v2 => by
      simp only [subETerm, termObligsσ, termObligsσ_subETerm v1, termObligsσ_subETerm v2]
  | _, .inl v => termObligsσ_subETerm v
  | _, .inr v => termObligsσ_subETerm v
  | _, .roll v => termObligsσ_subETerm v
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => termObligsσ_subETerm v
  | _, .app v1 v2 => by
      simp only [subETerm, termObligsσ, termObligsσ_subETerm v1, termObligsσ_subETerm v2]
  | _, .letReg e1 e2 => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) e1]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e2]
      rw [termObligsσ_liftSub]
  | _, .split v e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) v]
      rw [termObligsσ_subETerm (σ := liftOblig (liftOblig σ))
        (τ := liftSub (liftSub τ)) e]
      rw [termObligsσ_liftSub (σ := liftOblig σ) (τ := liftSub τ)]
      rw [termObligsσ_liftSub (σ := σ) (τ := τ)]
  | _, .case v e1 e2 => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) v]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e1]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e2]
      rw [termObligsσ_liftSub]
  | _, .unroll v e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) v]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e]
      rw [termObligsσ_liftSub]
  | _, .fix v => termObligsσ_subETerm v
  | _, .absurd v => termObligsσ_subETerm v
  | _, .borReg x e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e]
      rw [termObligsσ_liftSub]
  | _, .refNew v => termObligsσ_subETerm v
  | _, .get v => termObligsσ_subETerm v
  | _, .replace v1 v2 => by
      simp only [subETerm, termObligsσ, termObligsσ_subETerm v1, termObligsσ_subETerm v2]
  | _, .projRef _ v => termObligsσ_subETerm v
  | _, .withAlgPass v e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) v]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e]
      rw [termObligsσ_liftSub]
  | _, .withAlgAct v e => by
      simp only [subETerm, termObligsσ]
      rw [termObligsσ_subETerm (σ := σ) v]
      rw [termObligsσ_subETerm (σ := liftOblig σ) (τ := liftSub τ) e]
      rw [termObligsσ_liftSub]
  | _, .resume vK _ v => by
      simp only [subETerm, termObligsσ, termObligsσ_subETerm vK, termObligsσ_subETerm v]
  | _, .allocLin _ => rfl
  | _, .consumeLin v => termObligsσ_subETerm v

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 11. Occurrence counts and point updates (substitution permutations, part 1) -/

/-- `oblCount t x`: owning occurrences of the variable at index `x`, using the same traversal
    as `termObligsσ` (so a closure body is counted too). -/
def oblCount : {s : TermSort} → {n : Nat} → ETerm s n → Fin n → Nat
  | _, _, .var y, x => bit (y.val == x.val)
  | _, _, .unit, _ => 0
  | _, _, .loc _, _ => 0
  | _, _, .lam e, x => oblCount e x.succ
  | _, _, .recLam _, _ => 0
  | _, _, .capture, _ => 0
  | _, _, .pair v1 v2, x => oblCount v1 x + oblCount v2 x
  | _, _, .inl v, x => oblCount v x
  | _, _, .inr v, x => oblCount v x
  | _, _, .roll v, x => oblCount v x
  | _, _, .algPass, _ => 0
  | _, _, .algAct, _ => 0
  | _, _, .contP _, _ => 0
  | _, _, .contD _, _ => 0
  | _, _, .val v, x => oblCount v x
  | _, _, .app v1 v2, x => oblCount v1 x + oblCount v2 x
  | _, _, .letReg e1 e2, x => oblCount e1 x + oblCount e2 x.succ
  | _, _, .split v e, x => oblCount v x + oblCount e x.succ.succ
  | _, _, .case v e1 e2, x => oblCount v x + oblCount e1 x.succ + oblCount e2 x.succ
  | _, _, .unroll v e, x => oblCount v x + oblCount e x.succ
  | _, _, .fix v, x => oblCount v x
  | _, _, .absurd v, x => oblCount v x
  | _, _, .borReg y e, x => bit (y.val == x.val) + oblCount e x.succ
  | _, _, .refNew v, x => oblCount v x
  | _, _, .get v, x => oblCount v x
  | _, _, .replace v1 v2, x => oblCount v1 x + oblCount v2 x
  | _, _, .projRef _ v, x => oblCount v x
  | _, _, .withAlgPass v e, x => oblCount v x + oblCount e x.succ
  | _, _, .withAlgAct v e, x => oblCount v x + oblCount e x.succ
  | _, _, .resume vK _ v, x => oblCount vK x + oblCount v x
  | _, _, .allocLin _, _ => 0
  | _, _, .consumeLin v, x => oblCount v x

theorem oblCount_withAlgAct {n : Nat} (v : EVal n) (e : EExpr (n + 1)) (k : Fin n) :
    oblCount (ETerm.withAlgAct v e) k = oblCount v k + oblCount e k.succ := rfl

/-- Point update of an obligation assignment. -/
def oblUpd {n : Nat} (σ : Fin n → List Loc) (x : Fin n) (Ov : List Loc) : Fin n → List Loc :=
  fun y => match y.val == x.val with
    | true => Ov
    | false => σ y

theorem bit_eq_zero_iff {b : Bool} : bit b = 0 ↔ b = false := by
  cases b <;> simp [bit]

theorem bit_eq_one_iff {b : Bool} : bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

theorem count_split_zero {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 :=
  ⟨by omega, by omega⟩

theorem count_split_one {a b : Nat} (h : a + b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  cases a with
  | zero => exact Or.inr ⟨rfl, by omega⟩
  | succ a =>
      cases a with
      | zero => exact Or.inl ⟨rfl, by omega⟩
      | succ a => exfalso; omega

theorem perm_rotate {X Y Z : List Loc} :
    List.Perm (X ++ (Y ++ Z)) (Y ++ (X ++ Z)) := by
  refine (List.Perm.of_eq (List.append_assoc X Y Z).symm).trans ?_
  refine (List.perm_append_comm (l₁ := X) (l₂ := Y)).append_right Z |>.trans ?_
  exact List.Perm.of_eq (List.append_assoc Y X Z)

theorem oblique_liftOblig {n : Nat} (σ : Fin n → List Loc) (x : Fin n) (Ov : List Loc) :
    liftOblig (oblUpd σ x Ov) = oblUpd (liftOblig σ) x.succ Ov := by
  funext y
  cases y using Fin.cases with
  | zero => simp [liftOblig, oblUpd]
  | succ y => simp [liftOblig, oblUpd]

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 12. Substitution permutations (`subst0` / `subst00`) -/

theorem termObligsσ_update_eq {S : Store} :
    ∀ (m : Nat) {n : Nat} {σ : Fin n → List Loc} {s : TermSort} (t : ETerm s n),
      sizeOf t = m → ∀ (x : Fin n) (Ov : List Loc), oblCount t x = 0 →
        termObligsσ S (oblUpd σ x Ov) t = termObligsσ S σ t := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro n σ s t hm x Ov h
    cases t with
    | var y =>
        simp only [oblCount] at h
        have hbf : (y.val == x.val) = false := bit_eq_zero_iff.mp h
        simp [termObligsσ, oblUpd, hbf]
    | unit => rfl
    | loc _ => rfl
    | lam e =>
        simp only [oblCount] at h
        simp only [termObligsσ]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e) (by rw [ETerm.lam.sizeOf_spec] at hm; omega) e rfl
          (σ := liftOblig σ) x.succ Ov h]
    | recLam _ => rfl
    | capture => rfl
    | algPass => rfl
    | algAct => rfl
    | contP _ => rfl
    | contD _ => rfl
    | allocLin _ => rfl
    | pair v1 v2 =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v1) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v1 rfl x Ov h1,
            ih (sizeOf v2) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v2 rfl x Ov h2]
    | inl v => exact ih (sizeOf v) (by rw [ETerm.inl.sizeOf_spec] at hm; omega) v rfl x Ov h
    | inr v => exact ih (sizeOf v) (by rw [ETerm.inr.sizeOf_spec] at hm; omega) v rfl x Ov h
    | roll v => exact ih (sizeOf v) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) v rfl x Ov h
    | val v => exact ih (sizeOf v) (by rw [ETerm.val.sizeOf_spec] at hm; omega) v rfl x Ov h
    | fix v => exact ih (sizeOf v) (by rw [ETerm.fix.sizeOf_spec] at hm; omega) v rfl x Ov h
    | absurd v => exact ih (sizeOf v) (by rw [ETerm.absurd.sizeOf_spec] at hm; omega) v rfl x Ov h
    | refNew v => exact ih (sizeOf v) (by rw [ETerm.refNew.sizeOf_spec] at hm; omega) v rfl x Ov h
    | get v => exact ih (sizeOf v) (by rw [ETerm.get.sizeOf_spec] at hm; omega) v rfl x Ov h
    | projRef _ v => exact ih (sizeOf v) (by rw [ETerm.projRef.sizeOf_spec] at hm; omega) v rfl x Ov h
    | consumeLin v => exact ih (sizeOf v) (by rw [ETerm.consumeLin.sizeOf_spec] at hm; omega) v rfl x Ov h
    | withAlgAct v e2 =>
        have h' : oblCount v x + oblCount e2 x.succ = 0 := by
          rw [← oblCount_withAlgAct v e2 x]
          exact h
        obtain ⟨h1, h2⟩ := count_split_zero h'
        simp only [termObligsσ]
        rw [oblique_liftOblig]
        rw [ih (sizeOf v) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) v rfl x Ov h1]
        rw [ih (sizeOf e2) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) e2 rfl
          (σ := liftOblig σ) x.succ Ov h2]
    | app v1 v2 =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v1) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v1 rfl x Ov h1,
            ih (sizeOf v2) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v2 rfl x Ov h2]
    | replace v1 v2 =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v1) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v1 rfl x Ov h1,
            ih (sizeOf v2) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v2 rfl x Ov h2]
    | resume vK _ v =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf vK) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) vK rfl x Ov h1,
            ih (sizeOf v) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) v rfl x Ov h2]
    | letReg e1 e2 =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf e1) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e1 rfl x Ov h1]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e2) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e2 rfl
          (σ := liftOblig σ) x.succ Ov h2]
    | split v e =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v) (by rw [ETerm.split.sizeOf_spec] at hm; omega) v rfl x Ov h1]
        rw [oblique_liftOblig, oblique_liftOblig]
        rw [ih (sizeOf e) (by rw [ETerm.split.sizeOf_spec] at hm; omega) e rfl
          (σ := liftOblig (liftOblig σ)) x.succ.succ Ov h2]
    | case v e1 e2 =>
        simp only [oblCount] at h
        obtain ⟨h12, h3⟩ := count_split_zero h
        obtain ⟨h1, h2⟩ := count_split_zero h12
        simp only [termObligsσ]
        rw [ih (sizeOf v) (by rw [ETerm.case.sizeOf_spec] at hm; omega) v rfl x Ov h1]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e1) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e1 rfl
          (σ := liftOblig σ) x.succ Ov h2]
        rw [ih (sizeOf e2) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e2 rfl
          (σ := liftOblig σ) x.succ Ov h3]
    | unroll v e =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) v rfl x Ov h1]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) e rfl
          (σ := liftOblig σ) x.succ Ov h2]
    | borReg y e =>
        simp only [oblCount] at h
        obtain ⟨hb, h2⟩ := count_split_zero h
        have hbf : (y.val == x.val) = false := bit_eq_zero_iff.mp hb
        simp [termObligsσ, oblUpd, hbf]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e) (by rw [ETerm.borReg.sizeOf_spec] at hm; omega) e rfl
          (σ := liftOblig σ) x.succ Ov h2]
    | withAlgPass v e =>
        simp only [oblCount] at h
        obtain ⟨h1, h2⟩ := count_split_zero h
        simp only [termObligsσ]
        rw [ih (sizeOf v) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) v rfl x Ov h1]
        rw [oblique_liftOblig]
        rw [ih (sizeOf e) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) e rfl
          (σ := liftOblig σ) x.succ Ov h2]

end Irinquia.Proofs

namespace Irinquia.Proofs

theorem perm_append_congr {X X' Y Y' : List Loc} (h1 : List.Perm X X') (h2 : List.Perm Y Y') :
    List.Perm (X ++ Y) (X' ++ Y') :=
  (h1.append_right Y).trans (h2.append_left X')

end Irinquia.Proofs

namespace Irinquia.Proofs

theorem oblUpd_self {n : Nat} (σ : Fin n → List Loc) (x : Fin n) (Ov : List Loc) :
    oblUpd σ x Ov x = Ov := by
  have hbe : (x.val == x.val) = true := Nat.beq_eq.mpr rfl
  simp only [oblUpd, hbe]

theorem oblUpd_other {n : Nat} (σ : Fin n → List Loc) (x y : Fin n) (Ov : List Loc)
    (h : (y.val == x.val) = false) : oblUpd σ x Ov y = σ y := by
  simp only [oblUpd, h]

theorem perm_assoc_shift (P X Y Z : List Loc) :
    List.Perm (((P ++ X) ++ Y) ++ Z) (P ++ (X ++ Y ++ Z)) :=
  (List.Perm.of_eq (List.append_assoc (P ++ X) Y Z)).trans
    ((List.Perm.of_eq (List.append_assoc P X (Y ++ Z))).trans
      (List.Perm.of_eq (congrArg (fun z => P ++ z) (List.append_assoc X Y Z).symm)))

theorem perm_swap_shift (Y P X Z : List Loc) :
    List.Perm ((Y ++ (P ++ X)) ++ Z) (P ++ ((Y ++ X) ++ Z)) :=
  ((perm_rotate (X := Y) (Y := P) (Z := X)).append_right Z).trans
    (List.Perm.of_eq (List.append_assoc P (Y ++ X) Z))

theorem termObligsσ_update_perm {S : Store} :
    ∀ (m : Nat) {n : Nat} {σ : Fin n → List Loc} {s : TermSort} (t : ETerm s n),
      sizeOf t = m → ∀ (x : Fin n) (Ov : List Loc), σ x = [] → oblCount t x = 1 →
        List.Perm (termObligsσ S (oblUpd σ x Ov) t) (Ov ++ termObligsσ S σ t) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro n σ s t hm x Ov hσx h
    cases t with
    | var y =>
        simp only [oblCount] at h
        have hbt : (y.val == x.val) = true := bit_eq_one_iff.mp h
        have hyx : y = x := Fin.ext (Nat.beq_eq.mp hbt)
        rw [hyx] at *
        simp only [termObligsσ]
        rw [oblUpd_self, hσx]
        exact List.Perm.of_eq (List.append_nil Ov).symm
    | unit => simp only [oblCount] at h; exact absurd h (by decide)
    | loc _ => simp only [oblCount] at h; exact absurd h (by decide)
    | lam e =>
        simp only [oblCount] at h
        simp only [termObligsσ]
        exact (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e)
          (oblique_liftOblig σ x Ov))).trans
          (ih (sizeOf e) (by rw [ETerm.lam.sizeOf_spec] at hm; omega) e rfl
            (σ := liftOblig σ) x.succ Ov hσx h)
    | recLam _ => simp only [oblCount] at h; exact absurd h (by decide)
    | capture => simp only [oblCount] at h; exact absurd h (by decide)
    | algPass => simp only [oblCount] at h; exact absurd h (by decide)
    | algAct => simp only [oblCount] at h; exact absurd h (by decide)
    | contP _ => simp only [oblCount] at h; exact absurd h (by decide)
    | contD _ => simp only [oblCount] at h; exact absurd h (by decide)
    | allocLin _ => simp only [oblCount] at h; exact absurd h (by decide)
    | inl v => exact ih (sizeOf v) (by rw [ETerm.inl.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | inr v => exact ih (sizeOf v) (by rw [ETerm.inr.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | roll v => exact ih (sizeOf v) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | val v => exact ih (sizeOf v) (by rw [ETerm.val.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | fix v => exact ih (sizeOf v) (by rw [ETerm.fix.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | absurd v => exact ih (sizeOf v) (by rw [ETerm.absurd.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | refNew v => exact ih (sizeOf v) (by rw [ETerm.refNew.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | get v => exact ih (sizeOf v) (by rw [ETerm.get.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | projRef _ v =>
        exact ih (sizeOf v) (by rw [ETerm.projRef.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | consumeLin v =>
        exact ih (sizeOf v) (by rw [ETerm.consumeLin.sizeOf_spec] at hm; omega) v rfl x Ov hσx h
    | withAlgAct v e2 =>
        have h' : oblCount v x + oblCount e2 x.succ = 1 := by
          rw [← oblCount_withAlgAct v e2 x]
          exact h
        rcases count_split_one h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1p : List.Perm (termObligsσ S (oblUpd σ x Ov) v) (Ov ++ termObligsσ S σ v) :=
            ih (sizeOf v) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) v rfl x Ov hσx h1
          simp only [termObligsσ]
          rw [oblique_liftOblig,
            termObligsσ_update_eq (S := S) (sizeOf e2) e2 rfl (σ := liftOblig σ) x.succ Ov h2]
          exact (perm_append_congr h1p (List.Perm.refl _)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v)
              (termObligsσ S (liftOblig σ) e2)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (S := S) (sizeOf v) v rfl x Ov h1
          have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e2)
              (Ov ++ termObligsσ S (liftOblig σ) e2) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e2)
              (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e2) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) e2 rfl
                (σ := liftOblig σ) x.succ Ov hσx h2)
          simp only [termObligsσ]
          rw [h1e]
          exact (perm_append_congr (List.Perm.refl _) h2p).trans
            (perm_rotate (X := termObligsσ S σ v) (Y := Ov) (Z := termObligsσ S (liftOblig σ) e2))
    | pair v1 v2 =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (oblUpd σ x Ov) v2 = termObligsσ S σ v2 :=
            termObligsσ_update_eq (sizeOf v2) v2 rfl x Ov h2
          have h1p := ih (sizeOf v1) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v1 rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v1) (termObligsσ S σ v2)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v1 = termObligsσ S σ v1 :=
            termObligsσ_update_eq (sizeOf v1) v1 rfl x Ov h1
          have h2p := ih (sizeOf v2) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v2 rfl x Ov hσx h2
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v1) (Y := Ov) (Z := termObligsσ S σ v2))
    | app v1 v2 =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (oblUpd σ x Ov) v2 = termObligsσ S σ v2 :=
            termObligsσ_update_eq (sizeOf v2) v2 rfl x Ov h2
          have h1p := ih (sizeOf v1) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v1 rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v1) (termObligsσ S σ v2)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v1 = termObligsσ S σ v1 :=
            termObligsσ_update_eq (sizeOf v1) v1 rfl x Ov h1
          have h2p := ih (sizeOf v2) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v2 rfl x Ov hσx h2
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v1) (Y := Ov) (Z := termObligsσ S σ v2))
    | replace v1 v2 =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (oblUpd σ x Ov) v2 = termObligsσ S σ v2 :=
            termObligsσ_update_eq (sizeOf v2) v2 rfl x Ov h2
          have h1p := ih (sizeOf v1) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v1 rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v1) (termObligsσ S σ v2)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v1 = termObligsσ S σ v1 :=
            termObligsσ_update_eq (sizeOf v1) v1 rfl x Ov h1
          have h2p := ih (sizeOf v2) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v2 rfl x Ov hσx h2
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v1) (Y := Ov) (Z := termObligsσ S σ v2))
    | resume vK _ v =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (sizeOf v) v rfl x Ov h2
          have h1p := ih (sizeOf vK) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) vK rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ vK) (termObligsσ S σ v)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) vK = termObligsσ S σ vK :=
            termObligsσ_update_eq (sizeOf vK) vK rfl x Ov h1
          have h2p := ih (sizeOf v) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) v rfl x Ov hσx h2
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ vK) (Y := Ov) (Z := termObligsσ S σ v))
    | letReg e1 e2 =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e2 =
              termObligsσ S (liftOblig σ) e2 :=
            (congrArg (fun r => termObligsσ S r e2) (oblique_liftOblig σ x Ov)).trans
              (termObligsσ_update_eq (sizeOf e2) e2 rfl (σ := liftOblig σ) x.succ Ov h2)
          have h1p := ih (sizeOf e1) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e1 rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ e1)
              (termObligsσ S (liftOblig σ) e2)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) e1 = termObligsσ S σ e1 :=
            termObligsσ_update_eq (sizeOf e1) e1 rfl x Ov h1
          have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e2)
              (Ov ++ termObligsσ S (liftOblig σ) e2) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e2) (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e2) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e2 rfl
                (σ := liftOblig σ) x.succ Ov hσx h2)
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ e1) (Y := Ov) (Z := termObligsσ S (liftOblig σ) e2))
    | unroll v e =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e =
              termObligsσ S (liftOblig σ) e :=
            (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov)).trans
              (termObligsσ_update_eq (S := S) (sizeOf e) e rfl (σ := liftOblig σ) x.succ Ov h2)
          have h1p := ih (sizeOf v) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) v rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v)
              (termObligsσ S (liftOblig σ) e)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (sizeOf v) v rfl x Ov h1
          have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e)
              (Ov ++ termObligsσ S (liftOblig σ) e) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) e rfl
                (σ := liftOblig σ) x.succ Ov hσx h2)
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v) (Y := Ov) (Z := termObligsσ S (liftOblig σ) e))
    | withAlgPass v e =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e =
              termObligsσ S (liftOblig σ) e :=
            (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov)).trans
              (termObligsσ_update_eq (S := S) (sizeOf e) e rfl (σ := liftOblig σ) x.succ Ov h2)
          have h1p := ih (sizeOf v) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) v rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v)
              (termObligsσ S (liftOblig σ) e)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (sizeOf v) v rfl x Ov h1
          have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e)
              (Ov ++ termObligsσ S (liftOblig σ) e) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) e rfl
                (σ := liftOblig σ) x.succ Ov hσx h2)
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v) (Y := Ov) (Z := termObligsσ S (liftOblig σ) e))
    | split v e =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlift : liftOblig (liftOblig (oblUpd σ x Ov)) =
              oblUpd (liftOblig (liftOblig σ)) x.succ.succ Ov :=
            (congrArg liftOblig (oblique_liftOblig σ x Ov)).trans
              (oblique_liftOblig (liftOblig σ) x.succ Ov)
          have h2e : termObligsσ S (liftOblig (liftOblig (oblUpd σ x Ov))) e =
              termObligsσ S (liftOblig (liftOblig σ)) e :=
            (congrArg (fun r => termObligsσ S r e) hlift).trans
              (termObligsσ_update_eq (S := S) (sizeOf e) e rfl (σ := liftOblig (liftOblig σ)) x.succ.succ Ov h2)
          have h1p := ih (sizeOf v) (by rw [ETerm.split.sizeOf_spec] at hm; omega) v rfl x Ov hσx h1
          exact (perm_append_congr h1p (List.Perm.of_eq h2e)).trans
            (List.Perm.of_eq (List.append_assoc Ov (termObligsσ S σ v)
              (termObligsσ S (liftOblig (liftOblig σ)) e)))
        · have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (sizeOf v) v rfl x Ov h1
          have h2p : List.Perm (termObligsσ S (liftOblig (liftOblig (oblUpd σ x Ov))) e)
              (Ov ++ termObligsσ S (liftOblig (liftOblig σ)) e) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e)
              ((congrArg liftOblig (oblique_liftOblig σ x Ov)).trans
                (oblique_liftOblig (liftOblig σ) x.succ Ov)))).trans
              (ih (sizeOf e) (by rw [ETerm.split.sizeOf_spec] at hm; omega) e rfl
                (σ := liftOblig (liftOblig σ)) x.succ.succ Ov hσx h2)
          exact (perm_append_congr (List.Perm.of_eq h1e) h2p).trans
            (perm_rotate (X := termObligsσ S σ v) (Y := Ov)
              (Z := termObligsσ S (liftOblig (liftOblig σ)) e))
    | borReg y e =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨hb, h2⟩ | ⟨hb, h2⟩
        · have hbt : (y.val == x.val) = true := bit_eq_one_iff.mp hb
          have hyx : y = x := Fin.ext (Nat.beq_eq.mp hbt)
          rw [hyx] at *
          have hupd : oblUpd σ x Ov x = Ov := oblUpd_self σ x Ov
          have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e =
              termObligsσ S (liftOblig σ) e :=
            (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov)).trans
              (termObligsσ_update_eq (S := S) (sizeOf e) e rfl (σ := liftOblig σ) x.succ Ov h2)
          simp only [termObligsσ]
          rw [hupd, hσx]
          exact List.Perm.of_eq (congrArg (fun z => Ov ++ z) h2e)
        · have hbf : (y.val == x.val) = false := bit_eq_zero_iff.mp hb
          have hupd : oblUpd σ x Ov y = σ y := oblUpd_other σ x y Ov hbf
          have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e)
              (Ov ++ termObligsσ S (liftOblig σ) e) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e) (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e) (by rw [ETerm.borReg.sizeOf_spec] at hm; omega) e rfl
                (σ := liftOblig σ) x.succ Ov hσx h2)
          exact (List.Perm.of_eq (congrArg
              (fun z => z ++ termObligsσ S (liftOblig (oblUpd σ x Ov)) e) hupd)).trans
            ((h2p.append_left (σ y)).trans
              (perm_rotate (X := σ y) (Y := Ov) (Z := termObligsσ S (liftOblig σ) e)))

    | case v e1 e2 =>
        simp only [oblCount] at h
        rcases count_split_one h with ⟨h12, h3⟩ | ⟨h12, h3⟩
        · rcases count_split_one h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e1 =
                termObligsσ S (liftOblig σ) e1 :=
              (congrArg (fun r => termObligsσ S r e1) (oblique_liftOblig σ x Ov)).trans
                (termObligsσ_update_eq (sizeOf e1) e1 rfl (σ := liftOblig σ) x.succ Ov h2)
            have h3e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e2 =
                termObligsσ S (liftOblig σ) e2 :=
              (congrArg (fun r => termObligsσ S r e2) (oblique_liftOblig σ x Ov)).trans
                (termObligsσ_update_eq (sizeOf e2) e2 rfl (σ := liftOblig σ) x.succ Ov h3)
            have h1p := ih (sizeOf v) (by rw [ETerm.case.sizeOf_spec] at hm; omega) v rfl x Ov hσx h1
            exact (perm_append_congr (perm_append_congr h1p (List.Perm.of_eq h2e))
                (List.Perm.of_eq h3e)).trans
              (perm_assoc_shift Ov (termObligsσ S σ v) (termObligsσ S (liftOblig σ) e1)
                (termObligsσ S (liftOblig σ) e2))
          · have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
              termObligsσ_update_eq (sizeOf v) v rfl x Ov h1
            have h3e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e2 =
                termObligsσ S (liftOblig σ) e2 :=
              (congrArg (fun r => termObligsσ S r e2) (oblique_liftOblig σ x Ov)).trans
                (termObligsσ_update_eq (sizeOf e2) e2 rfl (σ := liftOblig σ) x.succ Ov h3)
            have h2p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e1)
                (Ov ++ termObligsσ S (liftOblig σ) e1) :=
              (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e1) (oblique_liftOblig σ x Ov))).trans
                (ih (sizeOf e1) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e1 rfl
                  (σ := liftOblig σ) x.succ Ov hσx h2)
            exact (perm_append_congr (perm_append_congr (List.Perm.of_eq h1e) h2p)
                (List.Perm.of_eq h3e)).trans
              (perm_swap_shift (termObligsσ S σ v) Ov (termObligsσ S (liftOblig σ) e1)
                (termObligsσ S (liftOblig σ) e2))
        · obtain ⟨h1, h2⟩ := count_split_zero h12
          have h1e : termObligsσ S (oblUpd σ x Ov) v = termObligsσ S σ v :=
            termObligsσ_update_eq (sizeOf v) v rfl x Ov h1
          have h2e : termObligsσ S (liftOblig (oblUpd σ x Ov)) e1 =
              termObligsσ S (liftOblig σ) e1 :=
            (congrArg (fun r => termObligsσ S r e1) (oblique_liftOblig σ x Ov)).trans
              (termObligsσ_update_eq (sizeOf e1) e1 rfl (σ := liftOblig σ) x.succ Ov h2)
          have h3p : List.Perm (termObligsσ S (liftOblig (oblUpd σ x Ov)) e2)
              (Ov ++ termObligsσ S (liftOblig σ) e2) :=
            (List.Perm.of_eq (congrArg (fun r => termObligsσ S r e2) (oblique_liftOblig σ x Ov))).trans
              (ih (sizeOf e2) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e2 rfl
                (σ := liftOblig σ) x.succ Ov hσx h3)
          exact (perm_append_congr (perm_append_congr (List.Perm.of_eq h1e) (List.Perm.of_eq h2e))
              h3p).trans
            (perm_rotate (X := termObligsσ S σ v ++ termObligsσ S (liftOblig σ) e1) (Y := Ov)
              (Z := termObligsσ S (liftOblig σ) e2))

end Irinquia.Proofs

namespace Irinquia.Proofs

theorem beq_sub_rev {N a b : Nat} (ha : a < N) (hb : b < N) :
    ((a == b) = true) ↔ ((N - 1 - a == N - 1 - b) = true) := by
  constructor
  · intro h
    have hab : a = b := Nat.beq_eq.mp h
    exact Nat.beq_eq.mpr (by omega)
  · intro h
    have hab : N - 1 - a = N - 1 - b := Nat.beq_eq.mp h
    exact Nat.beq_eq.mpr (by omega)

theorem oblCount_eq_usesLevel :
    ∀ (m : Nat) {N : Nat} {s : TermSort} (t : ETerm s N), sizeOf t = m → ∀ (k : Fin N),
      oblCount t k = usesLevel N t (N - 1 - k.val) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro N s t hm k
    cases t with
    | var y =>
        apply bit_eq_iff
        constructor
        · intro h; omega
        · intro h; omega
    | unit => rfl
    | loc _ => rfl
    | lam e =>
        have h2 := ih (sizeOf e) (by rw [ETerm.lam.sizeOf_spec] at hm; omega) e rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount e k.succ = usesLevel (N + 1) e (N - 1 - k.val)
        rw [h2, hlv]
    | recLam _ => rfl
    | capture => rfl
    | algPass => rfl
    | algAct => rfl
    | contP _ => rfl
    | contD _ => rfl
    | allocLin _ => rfl
    | inl v => exact ih (sizeOf v) (by rw [ETerm.inl.sizeOf_spec] at hm; omega) v rfl k
    | inr v => exact ih (sizeOf v) (by rw [ETerm.inr.sizeOf_spec] at hm; omega) v rfl k
    | roll v => exact ih (sizeOf v) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) v rfl k
    | val v => exact ih (sizeOf v) (by rw [ETerm.val.sizeOf_spec] at hm; omega) v rfl k
    | fix v => exact ih (sizeOf v) (by rw [ETerm.fix.sizeOf_spec] at hm; omega) v rfl k
    | absurd v => exact ih (sizeOf v) (by rw [ETerm.absurd.sizeOf_spec] at hm; omega) v rfl k
    | refNew v => exact ih (sizeOf v) (by rw [ETerm.refNew.sizeOf_spec] at hm; omega) v rfl k
    | get v => exact ih (sizeOf v) (by rw [ETerm.get.sizeOf_spec] at hm; omega) v rfl k
    | projRef _ v =>
        exact ih (sizeOf v) (by rw [ETerm.projRef.sizeOf_spec] at hm; omega) v rfl k
    | consumeLin v =>
        exact ih (sizeOf v) (by rw [ETerm.consumeLin.sizeOf_spec] at hm; omega) v rfl k
    | withAlgAct v e =>
        have hv := ih (sizeOf v) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) v rfl k
        have he := ih (sizeOf e) (by rw [ETerm.withAlgAct.sizeOf_spec] at hm; omega) e rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        rw [oblCount_withAlgAct, usesLevel_withAlgAct, hv, he, hlv]
    | pair v1 v2 =>
        have h1 := ih (sizeOf v1) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v1 rfl k
        have h2 := ih (sizeOf v2) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v2 rfl k
        show oblCount v1 k + oblCount v2 k =
          usesLevel N v1 (N - 1 - k.val) + usesLevel N v2 (N - 1 - k.val)
        rw [h1, h2]
    | app v1 v2 =>
        have h1 := ih (sizeOf v1) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v1 rfl k
        have h2 := ih (sizeOf v2) (by rw [ETerm.app.sizeOf_spec] at hm; omega) v2 rfl k
        show oblCount v1 k + oblCount v2 k =
          usesLevel N v1 (N - 1 - k.val) + usesLevel N v2 (N - 1 - k.val)
        rw [h1, h2]
    | replace v1 v2 =>
        have h1 := ih (sizeOf v1) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v1 rfl k
        have h2 := ih (sizeOf v2) (by rw [ETerm.replace.sizeOf_spec] at hm; omega) v2 rfl k
        show oblCount v1 k + oblCount v2 k =
          usesLevel N v1 (N - 1 - k.val) + usesLevel N v2 (N - 1 - k.val)
        rw [h1, h2]
    | resume vK _ v =>
        have h1 := ih (sizeOf vK) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) vK rfl k
        have h2 := ih (sizeOf v) (by rw [ETerm.resume.sizeOf_spec] at hm; omega) v rfl k
        show oblCount vK k + oblCount v k =
          usesLevel N vK (N - 1 - k.val) + usesLevel N v (N - 1 - k.val)
        rw [h1, h2]
    | letReg e1 e2 =>
        have h1 := ih (sizeOf e1) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e1 rfl k
        have h2 := ih (sizeOf e2) (by rw [ETerm.letReg.sizeOf_spec] at hm; omega) e2 rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount e1 k + oblCount e2 k.succ =
          usesLevel N e1 (N - 1 - k.val) + usesLevel (N + 1) e2 (N - 1 - k.val)
        rw [h1, h2, hlv]
    | unroll v e =>
        have h1 := ih (sizeOf v) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) v rfl k
        have h2 := ih (sizeOf e) (by rw [ETerm.unroll.sizeOf_spec] at hm; omega) e rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount v k + oblCount e k.succ =
          usesLevel N v (N - 1 - k.val) + usesLevel (N + 1) e (N - 1 - k.val)
        rw [h1, h2, hlv]
    | withAlgPass v e =>
        have h1 := ih (sizeOf v) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) v rfl k
        have h2 := ih (sizeOf e) (by rw [ETerm.withAlgPass.sizeOf_spec] at hm; omega) e rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount v k + oblCount e k.succ =
          usesLevel N v (N - 1 - k.val) + usesLevel (N + 1) e (N - 1 - k.val)
        rw [h1, h2, hlv]
    | split v e =>
        have h1 := ih (sizeOf v) (by rw [ETerm.split.sizeOf_spec] at hm; omega) v rfl k
        have h2 := ih (sizeOf e) (by rw [ETerm.split.sizeOf_spec] at hm; omega) e rfl k.succ.succ
        have hlv : (N + 2) - 1 - (k.succ.succ).val = N - 1 - k.val := by
          have hk2 : (k.succ.succ).val = (k.succ).val + 1 := rfl
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount v k + oblCount e k.succ.succ =
          usesLevel N v (N - 1 - k.val) + usesLevel (N + 2) e (N - 1 - k.val)
        rw [h1, h2, hlv]
    | case v e1 e2 =>
        have h1 := ih (sizeOf v) (by rw [ETerm.case.sizeOf_spec] at hm; omega) v rfl k
        have h2 := ih (sizeOf e1) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e1 rfl k.succ
        have h3 := ih (sizeOf e2) (by rw [ETerm.case.sizeOf_spec] at hm; omega) e2 rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show oblCount v k + oblCount e1 k.succ + oblCount e2 k.succ =
          usesLevel N v (N - 1 - k.val) + usesLevel (N + 1) e1 (N - 1 - k.val) +
            usesLevel (N + 1) e2 (N - 1 - k.val)
        rw [h1, h2, h3, hlv]
    | borReg y e =>
        have h2 := ih (sizeOf e) (by rw [ETerm.borReg.sizeOf_spec] at hm; omega) e rfl k.succ
        have hlv : (N + 1) - 1 - (k.succ).val = N - 1 - k.val := by
          have hk : (k.succ).val = k.val + 1 := rfl
          omega
        show bit (y.val == k.val) + oblCount e k.succ =
          bit (N - 1 - y.val == N - 1 - k.val) + usesLevel (N + 1) e (N - 1 - k.val)
        have hb : bit (y.val == k.val) = bit (N - 1 - y.val == N - 1 - k.val) := by
          apply bit_eq_iff
          constructor
          · intro h; omega
          · intro h; omega
        rw [hb, h2, hlv]

end Irinquia.Proofs

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## 14. Closed substitutions and their obligation accounting -/

theorem subst0_assign {S : Store} (v : EVal 0) :
    (fun x : Fin 1 => termObligsσ S (fun _ : Fin 0 => [])
        ((Fin.cases v (fun k : Fin 0 => Fin.elim0 k) : Fin 1 → EVal 0) x))
      = oblUpd (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v) := by
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ k => exact Fin.elim0 k

/-- Obligation assignment realized by `subst00`. -/
def subst00Assign {S : Store} (v1 v2 : EVal 0) : Fin 2 → List Loc :=
  oblUpd (oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1))
    ⟨0, by decide⟩ (valObligs S v2)

theorem subst00_assign {S : Store} (v1 v2 : EVal 0) :
    (fun x : Fin 2 => termObligsσ S (fun _ : Fin 0 => [])
        ((Fin.cases v2 (fun k : Fin 1 => (Fin.cases v1 (fun j : Fin 0 => Fin.elim0 j) : Fin 1 → EVal 0) k) : Fin 2 → EVal 0) x))
      = subst00Assign (S := S) v1 v2 := by
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j

theorem exprObligs_subst0_perm {S : Store} (v : EVal 0) (e : EExpr 1)
    (h : usesLevel 1 e 0 = 1) :
    List.Perm (exprObligs S (subst0 v e)) (valObligs S v ++ exprObligs S e) := by
  have hb : oblCount e ⟨0, Nat.zero_lt_one⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h
  have hsub : exprObligs S (subst0 v e) =
      termObligsσ S (oblUpd (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v)) e := by
    unfold subst0
    simp only [exprObligs]
    rw [termObligsσ_subETerm]
    exact congrArg (fun s => termObligsσ S s e) (subst0_assign (S := S) v)
  rw [hsub]
  exact termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v) rfl hb

theorem exprObligs_subst0_l0 {S : Store} (v : EVal 0) (e : EExpr 1)
    (h : usesLevel 1 e 0 = 0) :
    exprObligs S (subst0 v e) = exprObligs S e := by
  have hb : oblCount e ⟨0, Nat.zero_lt_one⟩ = 0 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h
  have hsub : exprObligs S (subst0 v e) =
      termObligsσ S (oblUpd (fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v)) e := by
    unfold subst0
    simp only [exprObligs]
    rw [termObligsσ_subETerm]
    exact congrArg (fun s => termObligsσ S s e) (subst0_assign (S := S) v)
  have heqe := termObligsσ_update_eq (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 1 => []) ⟨0, Nat.zero_lt_one⟩ (valObligs S v) hb
  rw [hsub, heqe]
  rfl

theorem exprObligs_subst00_hsub {S : Store} (v1 v2 : EVal 0) (e : EExpr 2) :
    exprObligs S (subst00 v1 v2 e) = termObligsσ S (subst00Assign (S := S) v1 v2) e := by
  unfold subst00
  simp only [exprObligs]
  rw [termObligsσ_subETerm]
  exact congrArg (fun s => termObligsσ S s e) (subst00_assign (S := S) v1 v2)

theorem inner_zero (S : Store) (v1 : EVal 0) :
    oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) ⟨0, by decide⟩ = [] := by
  rfl

theorem subst00Assign_one (S : Store) (v1 v2 : EVal 0) :
    subst00Assign (S := S) v1 v2 ⟨1, by decide⟩ = valObligs S v1 := by
  rfl

theorem exprObligs_subst00_perm {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1 : usesLevel 2 e 0 = 1) (h2 : usesLevel 2 e 1 = 1) :
    List.Perm (exprObligs S (subst00 v1 v2 e))
      (valObligs S v1 ++ valObligs S v2 ++ exprObligs S e) := by
  have hb1 : oblCount e ⟨1, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h1
  have hb2 : oblCount e ⟨0, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h2
  have p1 := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1))
    ⟨0, by decide⟩ (valObligs S v2) (inner_zero S v1) hb2
  have p2 := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) rfl hb1
  rw [exprObligs_subst00_hsub]
  exact (p1.trans (perm_append_congr (List.Perm.refl (valObligs S v2)) p2)).trans
    ((perm_rotate (X := valObligs S v2) (Y := valObligs S v1) (Z := exprObligs S e)).trans
      (List.Perm.of_eq (List.append_assoc (valObligs S v1) (valObligs S v2) (exprObligs S e)).symm))

theorem exprObligs_subst00_perm_v1 {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1 : usesLevel 2 e 0 = 1) (h2 : usesLevel 2 e 1 = 0) :
    List.Perm (exprObligs S (subst00 v1 v2 e)) (valObligs S v1 ++ exprObligs S e) := by
  have hb1 : oblCount e ⟨1, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h1
  have hb2 : oblCount e ⟨0, by decide⟩ = 0 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h2
  have pe := termObligsσ_update_eq (S := S) (sizeOf e) e rfl
    (σ := oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1))
    ⟨0, by decide⟩ (valObligs S v2) hb2
  have p2 := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) rfl hb1
  rw [exprObligs_subst00_hsub]
  simp only [subst00Assign]
  rw [pe]
  exact p2

theorem exprObligs_subst00_perm_v2 {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1 : usesLevel 2 e 0 = 0) (h2 : usesLevel 2 e 1 = 1) :
    List.Perm (exprObligs S (subst00 v1 v2 e)) (valObligs S v2 ++ exprObligs S e) := by
  have hb1 : oblCount e ⟨1, by decide⟩ = 0 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h1
  have hb2 : oblCount e ⟨0, by decide⟩ = 1 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h2
  have p1 := termObligsσ_update_perm (S := S) (sizeOf e) e rfl
    (σ := oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1))
    ⟨0, by decide⟩ (valObligs S v2) (inner_zero S v1) hb2
  have pe := termObligsσ_update_eq (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) hb1
  rw [exprObligs_subst00_hsub]
  exact p1.trans (perm_append_congr (List.Perm.refl (valObligs S v2)) (List.Perm.of_eq pe))

theorem exprObligs_subst00_l0 {S : Store} (v1 v2 : EVal 0) (e : EExpr 2)
    (h1 : usesLevel 2 e 0 = 0) (h2 : usesLevel 2 e 1 = 0) :
    exprObligs S (subst00 v1 v2 e) = exprObligs S e := by
  have hb1 : oblCount e ⟨1, by decide⟩ = 0 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h1
  have hb2 : oblCount e ⟨0, by decide⟩ = 0 := by
    rw [oblCount_eq_usesLevel (sizeOf e) e rfl]
    simpa using h2
  have pe2 := termObligsσ_update_eq (S := S) (sizeOf e) e rfl
    (σ := oblUpd (fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1))
    ⟨0, by decide⟩ (valObligs S v2) hb2
  have pe1 := termObligsσ_update_eq (S := S) (sizeOf e) e rfl
    (σ := fun _ : Fin 2 => []) ⟨1, by decide⟩ (valObligs S v1) hb1
  rw [exprObligs_subst00_hsub]
  simp only [subst00Assign]
  rw [pe2, pe1]
  rfl

end Irinquia.Proofs
