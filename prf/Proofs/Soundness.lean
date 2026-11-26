import Runtime
import Proofs.CellsMono

namespace Irinquia.Proofs

/-! # CEK Runtime Soundness: Preservation, Progress & Multi-Step Type Safety

Proof ladder:
1. `RTy.wf` monotonicity and `rtyping_ty_wf`
2. store agreement, bound weakening, Value Strengthening
3. parallel renaming / substitution (`subst0`, `subst00`)
4. `StoreOk` / `StackTyping` lemmas
5. canonical forms + `step_preservation` / `progress`
6. `stepStar_preservation` / `type_safety_no_trap`
-/

/-! ## 1. Well-formedness monotonicity -/

theorem rty_wf_mono {a : RTy} {b1 b2 : Nat} (hle : b1 ≤ b2) (hwf : a.wf b1) : a.wf b2 := by
  revert hwf
  induction a with
  | unit => intro hwf; exact hwf
  | bot => intro hwf; exact hwf
  | linRes r =>
      intro hwf
      simp only [RTy.wf, RTy.wfB, decide_eq_true_eq] at hwf ⊢
      omega
  | prod a b iha ihb =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact ⟨iha hwf.1, ihb hwf.2⟩
  | sum a b iha ihb =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact ⟨iha hwf.1, ihb hwf.2⟩
  | arrow r a b iha ihb =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact ⟨⟨Nat.le_trans hwf.1.1 hle, hwf.1.2⟩, hwf.2⟩
  | ref r a iha =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact ⟨Nat.lt_of_lt_of_le hwf.1 hle, hwf.2⟩
  | algPass a iha =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact iha hwf
  | algAct b iha =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact iha hwf
  | contP p =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact Nat.lt_of_lt_of_le hwf hle
  | mu a iha =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact iha hwf
  | contD _ a iha =>
      intro hwf
      simp [RTy.wf, RTy.wfB] at hwf ⊢
      exact iha hwf

theorem rtyping_ty_wf : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy},
    RTyping ST bound Γ t a → a.wf bound := by
  intro ST bound s n Γ t a h
  induction h with
  | rVar hx hwf => exact hwf
  | rUnit => simp [RTy.wf, RTy.wfB]
  | rLoc hlt hst hcell hwf =>
      simp [RTy.wf, RTy.wfB]
      exact ⟨hlt, hwf⟩
  | rLam hle hwfa hwfb _ =>
      simp [RTy.wf, RTy.wfB]
      exact ⟨⟨hle, hwfa⟩, hwfb⟩
  | rPair _ _ iha ihb =>
      simp [RTy.wf, RTy.wfB]
      exact ⟨iha, ihb⟩
  | rInl _ hwf iha =>
      simp [RTy.wf, RTy.wfB]
      exact ⟨iha, hwf⟩
  | rInr _ hwf ihb =>
      simp [RTy.wf, RTy.wfB]
      exact ⟨hwf, ihb⟩
  | rAlgPass hwf => exact hwf
  | rAlgAct hwf => exact hwf
  | rContP hlt => simp [RTy.wf, RTy.wfB]; exact hlt
  | rVal _ ih => exact ih
  | rApp _ _ iha _ =>
      simp [RTy.wf, RTy.wfB] at iha
      exact rty_wf_mono iha.1.1 iha.2
  | rLetReg _ _ hwf _ _ => exact hwf
  | rSplit _ _ _ ih => exact ih
  | rCase _ _ _ _ ih _ => exact ih
  | rAbsurd _ hwf => exact hwf
  | rGet _ ih =>
      simp [RTy.wf, RTy.wfB] at ih
      simp [RTy.wf]
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2
  | rReplace _ _ _ ih => exact ih
  | rWithAlgPass _ _ _ ih => exact ih
  | rWithAlgAct _ hwf _ => exact hwf
  | rRoll _ ih => simp [RTy.wf, RTy.wfB]; exact ih
  | rContD hwf => exact hwf
  | rUnroll _ _ _ _ ihbody => exact ihbody
  | rBorReg _ _ _ ihbody => exact ihbody
  | rProjRefFst _ ih =>
      simp only [RTy.wf, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at ih
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2.1
  | rProjRefSnd _ ih =>
      simp only [RTy.wf, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at ih
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2.2
  | rResume _ _ _ ih => exact ih

/-! ## 2. Store agreement, bound weakening, Value Strengthening -/

/-- Two store typings agree on all region indices below `bound`. -/
def StoreAgreeBelow (bound : Nat) (ST1 ST2 : StoreTy) : Prop :=
  ∀ j, j < bound → ST1[j]? = ST2[j]?

/-! ## 3b. Cell-level monotonicity of the runtime typing judgments -/

/-- Transport a runtime typing along a cell-level extension of the store typing.  The only
    rule that reads cell types is `rLoc`, which keeps its type by the prefix property
    `stCellsLe_active`; `rWithAlgAct` composes with `stCellsLeBelow_trans`. -/
theorem rtyping_cells_mono : ∀ {ST ST' : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy},
    STCellsLeBelow bound ST ST' →
    RTyping ST bound Γ t a →
    RTyping ST' bound Γ t a := by
  intro ST ST' bound s n Γ t a hmono h
  revert hmono
  induction h with
  | rVar hx hwf => intro _; exact .rVar hx hwf
  | rUnit => intro _; exact .rUnit
  | rLoc hlt hst hcell hwf =>
      intro hmono
      have hc := hmono _ hlt
      rw [hst] at hc
      obtain ⟨cells', hcells'⟩ := cellListLe_active_inv hc
      rw [hcells'] at hc
      have hpre := hc.2
      refine .rLoc hlt hcells' ?_ hwf
      rw [hpre _ (by
        obtain ⟨hlt', -⟩ := List.getElem?_eq_some_iff.mp hcell
        exact hlt')]
      exact hcell
  | rLam hle hwfa hwfb _ ih =>
      intro hmono; exact .rLam hle hwfa hwfb (ih (stCellsLeBelow_mono hle hmono))
  | rPair _ _ ih1 ih2 => intro hmono; exact .rPair (ih1 hmono) (ih2 hmono)
  | rInl _ hwf ih => intro hmono; exact .rInl (ih hmono) hwf
  | rInr _ hwf ih => intro hmono; exact .rInr (ih hmono) hwf
  | rAlgPass hwf => intro _; exact .rAlgPass hwf
  | rAlgAct hwf => intro _; exact .rAlgAct hwf
  | rContP hlt => intro _; exact .rContP hlt
  | rRoll _ ih => intro hmono; exact .rRoll (ih hmono)
  | rContD hwf => intro _; exact .rContD hwf
  | rVal _ ih => intro hmono; exact .rVal (ih hmono)
  | rApp _ _ ih1 ih2 => intro hmono; exact .rApp (ih1 hmono) (ih2 hmono)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro hmono; exact .rLetReg (ih1 hmono) hwfa hwfb (ih2 hmono)
  | rSplit _ _ ih1 ih2 => intro hmono; exact .rSplit (ih1 hmono) (ih2 hmono)
  | rCase _ _ _ ih1 ih2 ih3 =>
      intro hmono; exact .rCase (ih1 hmono) (ih2 hmono) (ih3 hmono)
  | rAbsurd _ hwf ih => intro hmono; exact .rAbsurd (ih hmono) hwf
  | rGet _ ih => intro hmono; exact .rGet (ih hmono)
  | rReplace _ _ ih1 ih2 => intro hmono; exact .rReplace (ih1 hmono) (ih2 hmono)
  | rWithAlgPass _ _ ih1 ih2 =>
      intro hmono; exact .rWithAlgPass (ih1 hmono) (ih2 hmono)
  | rWithAlgAct _ hwf hbody ihv =>
      intro hmono
      exact .rWithAlgAct (ihv hmono) hwf
        (fun ST'' p hle hlen hmono₂ =>
          hbody ST'' p hle hlen (stCellsLeBelow_trans hmono hmono₂))
  | rUnroll _ hwf _ ih1 ih2 => intro hmono; exact .rUnroll (ih1 hmono) hwf (ih2 hmono)
  | rBorReg hx hwf _ ih => intro hmono; exact .rBorReg hx hwf (ih hmono)
  | rProjRefFst _ ih => intro hmono; exact .rProjRefFst (ih hmono)
  | rProjRefSnd _ ih => intro hmono; exact .rProjRefSnd (ih hmono)
  | rResume _ _ ih1 ih2 => intro hmono; exact .rResume (ih1 hmono) (ih2 hmono)

/-- The evaluation stack is transported along the same cell-level extension. -/
theorem stackTyping_cells_mono : ∀ {ST ST' : StoreTy} {bound : Nat} {F : List Frame}
    {a b : RTy},
    STCellsLeBelow bound ST ST' →
    ST.length = ST'.length →
    StackTyping ST bound F a b →
    StackTyping ST' bound F a b := by
  intro ST ST' bound F a b hmono hlen h
  revert hmono hlen
  induction h with
  | sNil => intro _ _; exact .sNil
  | sLetCont hwfa hwfb he _ ih =>
      intro hmono hlen
      exact .sLetCont hwfa hwfb (rtyping_cells_mono hmono he) (ih hmono hlen)
  | sLetMark hle hlt hfr hwfa _ ih =>
      intro hmono hlen
      refine .sLetMark hle (by rw [← hlen]; exact hlt) ?_ hwfa
        (ih (stCellsLeBelow_mono (by omega) hmono) hlen)
      exact freedRange_cells_mono_below (stCellsLeBelow_mono (by omega) hmono) hfr
  | sPrompt hle hlt hfr hwfa _ ih =>
      intro hmono hlen
      refine .sPrompt hle (by rw [← hlen]; exact hlt) ?_ hwfa
        (ih (stCellsLeBelow_mono (by omega) hmono) hlen)
      exact freedRange_cells_mono_below (stCellsLeBelow_mono (by omega) hmono) hfr

theorem rtyping_agree_below : ∀ {ST1 ST2 : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy},
    StoreAgreeBelow bound ST1 ST2 →
    RTyping ST1 bound Γ t a →
    RTyping ST2 bound Γ t a := by
  intro ST1 ST2 bound s n Γ t a hagree h
  revert hagree
  induction h with
  | rVar hx hwf => intro hague; exact .rVar hx hwf
  | rUnit => intro hague; exact .rUnit
  | rLoc hlt hst hcell hwf =>
      rename_i l cellsR aR
      intro hague
      exact .rLoc hlt ((hague l.regId hlt).symm.trans hst) hcell hwf
  | rLam hle hwfa hwfb hbody ih =>
      intro hague
      exact .rLam hle hwfa hwfb
        (ih (fun j hj => hague j (Nat.lt_of_lt_of_le hj hle)))
  | rPair _ _ ih1 ih2 => intro hague; exact .rPair (ih1 hague) (ih2 hague)
  | rInl _ hwf ih => intro hague; exact .rInl (ih hague) hwf
  | rInr _ hwf ih => intro hague; exact .rInr (ih hague) hwf
  | rAlgPass hwf => intro hague; exact .rAlgPass hwf
  | rAlgAct hwf => intro hague; exact .rAlgAct hwf
  | rContP hlt => intro hague; exact .rContP hlt
  | rVal _ ih => intro hague; exact .rVal (ih hague)
  | rApp _ _ ih1 ih2 => intro hague; exact .rApp (ih1 hague) (ih2 hague)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro hague
      exact .rLetReg (ih1 hague) hwfa hwfb (ih2 hague)
  | rSplit _ _ ih1 ih2 => intro hague; exact .rSplit (ih1 hague) (ih2 hague)
  | rCase _ _ _ ih1 ih2 ih3 =>
      intro hague; exact .rCase (ih1 hague) (ih2 hague) (ih3 hague)
  | rAbsurd _ hwf ih => intro hague; exact .rAbsurd (ih hague) hwf
  | rGet _ ih => intro hague; exact .rGet (ih hague)
  | rReplace _ _ ih1 ih2 => intro hague; exact .rReplace (ih1 hague) (ih2 hague)
  | rWithAlgPass _ _ ih1 ih2 =>
      intro hague; exact .rWithAlgPass (ih1 hague) (ih2 hague)
  | rWithAlgAct _ hwf hbody ihv _ =>
      intro hague
      exact .rWithAlgAct (ihv hague) hwf
        (fun ST' p hle hlen happ =>
          hbody ST' p hle hlen (fun j hj => by
            rw [hague j (by omega)]
            exact happ j hj))
  | rRoll _ ih => intro hague; exact .rRoll (ih hague)
  | rContD hwf => intro hague; exact .rContD hwf
  | rUnroll _ hwf _ ihv ihbody =>
      intro hague; exact .rUnroll (ihv hague) hwf (ihbody hague)
  | rBorReg hx hwf _ ihbody =>
      intro hague; exact .rBorReg hx hwf (ihbody hague)
  | rProjRefFst _ ih => intro hague; exact .rProjRefFst (ih hague)
  | rProjRefSnd _ ih => intro hague; exact .rProjRefSnd (ih hague)
  | rResume _ _ ih1 ih2 => intro hague; exact .rResume (ih1 hague) (ih2 hague)

theorem rtyping_weaken_bound : ∀ {ST : StoreTy} {bound bound' : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy},
    RTyping ST bound Γ t a → bound ≤ bound' → RTyping ST bound' Γ t a := by
  intro ST bound bound' s n Γ t a h hle
  revert hle
  induction h with
  | rVar hx hwf => intro hle; exact .rVar hx (rty_wf_mono hle hwf)
  | rUnit => intro hle; exact .rUnit
  | rLoc hlt hst hcell hwf =>
      intro hle; exact .rLoc (Nat.lt_of_lt_of_le hlt hle) hst hcell hwf
  | rLam hle hwfa hwfb hbody =>
      intro hle'; exact .rLam (Nat.le_trans hle hle') hwfa hwfb hbody
  | rPair _ _ ih1 ih2 => intro hle; exact .rPair (ih1 hle) (ih2 hle)
  | rInl _ hwf ih => intro hle; exact .rInl (ih hle) (rty_wf_mono hle hwf)
  | rInr _ hwf ih => intro hle; exact .rInr (ih hle) (rty_wf_mono hle hwf)
  | rAlgPass hwf => intro hle; exact .rAlgPass (rty_wf_mono hle hwf)
  | rAlgAct hwf => intro hle; exact .rAlgAct (rty_wf_mono hle hwf)
  | rContP hlt => intro hle; exact .rContP (Nat.lt_of_lt_of_le hlt hle)
  | rVal _ ih => intro hle; exact .rVal (ih hle)
  | rApp _ _ ih1 ih2 => intro hle; exact .rApp (ih1 hle) (ih2 hle)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro hle
      exact .rLetReg (ih1 hle) (rty_wf_mono hle hwfa) (rty_wf_mono hle hwfb) (ih2 hle)
  | rSplit _ _ ih1 ih2 => intro hle; exact .rSplit (ih1 hle) (ih2 hle)
  | rCase _ _ _ ih1 ih2 ih3 => intro hle; exact .rCase (ih1 hle) (ih2 hle) (ih3 hle)
  | rAbsurd _ hwf ih => intro hle; exact .rAbsurd (ih hle) (rty_wf_mono hle hwf)
  | rGet _ ih => intro hle; exact .rGet (ih hle)
  | rReplace _ _ ih1 ih2 => intro hle; exact .rReplace (ih1 hle) (ih2 hle)
  | rWithAlgPass _ _ ih1 ih2 => intro hle; exact .rWithAlgPass (ih1 hle) (ih2 hle)
  | rWithAlgAct _ hwf hbody ihv _ =>
      intro hle
      exact .rWithAlgAct (ihv hle) (rty_wf_mono hle hwf)
        (fun ST' p hle' hlen happ => hbody ST' p (Nat.le_trans hle hle') hlen
          (fun j hj => happ j (Nat.lt_of_lt_of_le hj hle)))
  | rRoll _ ih => intro hle; exact .rRoll (ih hle)
  | rContD hwf => intro hle; exact .rContD (rty_wf_mono hle hwf)
  | rUnroll _ hwf _ ihv ihbody =>
      intro hle; exact .rUnroll (ihv hle) (rty_wf_mono hle hwf) (ihbody hle)
  | rBorReg hx hwf _ ihbody =>
      intro hle; exact .rBorReg hx (rty_wf_mono hle hwf) (ihbody hle)
  | rProjRefFst _ ih => intro hle; exact .rProjRefFst (ih hle)
  | rProjRefSnd _ ih => intro hle; exact .rProjRefSnd (ih hle)
  | rResume _ _ ih1 ih2 => intro hle; exact .rResume (ih1 hle) (ih2 hle)

/-- Value Strengthening: a well-formed value type can be lowered to a smaller bound. -/
theorem rtyping_val_strengthen : ∀ {ST : StoreTy} {bound r : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy},
    RTyping ST bound Γ t a → r ≤ bound → a.wf r → s = .val → RTyping ST r Γ t a := by
  intro ST bound r s n Γ t a h hle hwf hsort
  revert hle hwf hsort
  induction h with
  | rVar hx _ => intro hle hwf hsort; exact .rVar hx hwf
  | rUnit => intro hle hwf hsort; exact .rUnit
  | rLoc hlt hst hcell _ =>
      intro hle hwf hsort
      simp [RTy.wf, RTy.wfB] at hwf
      exact .rLoc hwf.1 hst hcell hwf.2
  | rLam hle hwfa hwfb hbody =>
      intro hle' hwf' hsort
      simp [RTy.wf, RTy.wfB] at hwf'
      exact .rLam hwf'.1.1 hwfa hwfb hbody
  | rPair _ _ ih1 ih2 =>
      intro hle hwf' hsort
      simp [RTy.wf, RTy.wfB] at hwf'
      exact .rPair (ih1 hle hwf'.1 rfl) (ih2 hle hwf'.2 rfl)
  | rInl _ hwf₀ ih =>
      intro hle hwf' hsort
      simp [RTy.wf, RTy.wfB] at hwf'
      exact .rInl (ih hle hwf'.1 rfl) hwf'.2
  | rInr _ hwf₀ ih =>
      intro hle hwf' hsort
      simp [RTy.wf, RTy.wfB] at hwf'
      exact .rInr (ih hle hwf'.2 rfl) hwf'.1
  | rAlgPass _ => intro hle hwf' hsort; exact .rAlgPass hwf'
  | rAlgAct _ => intro hle hwf' hsort; exact .rAlgAct hwf'
  | rContP _ => intro hle hwf' hsort; simp [RTy.wf, RTy.wfB] at hwf'; exact .rContP hwf'
  | rRoll _ ih =>
      intro hle hwf' hsort
      simp only [RTy.wf, RTy.wfB] at hwf'
      exact .rRoll (ih hle hwf' rfl)
  | rContD hwf => intro hle hwf' hsort; exact .rContD hwf'
  | _ => intro hle hwf hsort; simp at hsort


/-! ## 3. Parallel renaming and substitution -/

theorem rty_filterWf_inv {n r : Nat} {Γ : RCtx n} {x : Fin n} {ax : RTy}
    (h : RCtx.filterWf r Γ x = some ax) : Γ x = some ax ∧ RTy.wf r ax := by
  cases h' : Γ x with
  | none => simp [RCtx.filterWf, h'] at h
  | some a1 =>
      simp only [RCtx.filterWf, h'] at h
      cases hw : a1.wfB r
      · simp [hw] at h
      · simp [hw] at h
        subst h
        exact ⟨rfl, hw⟩

/-- Renaming under one `extend`: `liftRen` maps `x.succ ↦ (ρ x).succ`. -/
theorem rty_ren_lift1 {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a Γ) x = some ax →
      (RCtx.extend a Γ') (liftRen ρ x) = some ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a Γ) y = some ax →
      (RCtx.extend a Γ') (liftRen ρ y) = some ax)
    (fun hx => by simp [RCtx.extend] at hx; subst hx; rfl)
    (fun i hx => by
      simp [RCtx.extend] at hx
      have hnew : Γ' (ρ i) = some ax := hρ i ax hx
      simp [RCtx.extend, liftRen, hnew])
    x hx

/-- Renaming under two `extend`s (for `split`). -/
theorem rty_ren_lift2 {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a1 a2 : RTy}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a2 (RCtx.extend a1 Γ)) x = some ax →
      (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) x) = some ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a2 (RCtx.extend a1 Γ)) y = some ax →
      (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) y) = some ax)
    (fun hx => by simp [RCtx.extend] at hx; subst hx; rfl)
    (fun i hx => by
      simp [RCtx.extend] at hx
      exact Fin.cases (motive := fun z =>
          (RCtx.extend a1 Γ) z = some ax →
            (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) z.succ) = some ax)
        (fun hx => by simp [RCtx.extend] at hx; subst hx; rfl)
        (fun j hx => by
          simp [RCtx.extend] at hx
          have hnew : Γ' (ρ j) = some ax := hρ j ax hx
          simp [RCtx.extend, liftRen, hnew])
        i hx)
    x hx

/-- Renaming under `extend` + `filterWf` (for `lam` bodies). -/
theorem rty_ren_filterWf {n m r : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a (RCtx.filterWf r Γ)) x = some ax →
      (RCtx.extend a (RCtx.filterWf r Γ')) (liftRen ρ x) = some ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a (RCtx.filterWf r Γ)) y = some ax →
      (RCtx.extend a (RCtx.filterWf r Γ')) (liftRen ρ y) = some ax)
    (fun hx => by simp [RCtx.extend] at hx; subst hx; rfl)
    (fun i hx => by
      cases rty_filterWf_inv hx with
      | intro hgi hwf0 =>
          simp [RTy.wf] at hwf0
          have hnew : Γ' (ρ i) = some ax := hρ i ax hgi
          simp [RCtx.extend, liftRen, RCtx.filterWf, hwf0, hnew])
    x hx

theorem rtyping_ren : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n m : Nat}
    {Γ : RCtx n} {Γ' : RCtx m} {t : ETerm s n} {a : RTy}
    (ρ : Fin n → Fin m),
    RTyping ST bound Γ t a →
    (∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax) →
    RTyping ST bound Γ' (renETerm ρ t) a := by
  intro ST bound s n m Γ Γ' t a ρ h hρ
  revert hρ Γ' ρ m
  induction h with
  | rVar hx hwf =>
      rename_i x a0
      intro m Γ' ρ hρ
      exact .rVar (hρ x a0 hx) hwf
  | rUnit => intro m Γ' ρ hρ; exact .rUnit
  | rLoc hlt hst hcell hwf => intro m Γ' ρ hρ; exact .rLoc hlt hst hcell hwf
  | rLam hle hwfa hwfb hbody ih =>
      intro m Γ' ρ hρ
      exact .rLam hle hwfa hwfb (ih (liftRen ρ) (rty_ren_filterWf ρ hρ))
  | rPair _ _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rPair (ih1 ρ hρ) (ih2 ρ hρ)
  | rInl _ hwf ih =>
      intro m Γ' ρ hρ
      exact .rInl (ih ρ hρ) hwf
  | rInr _ hwf ih =>
      intro m Γ' ρ hρ
      exact .rInr (ih ρ hρ) hwf
  | rAlgPass hwf => intro m Γ' ρ hρ; exact .rAlgPass hwf
  | rAlgAct hwf => intro m Γ' ρ hρ; exact .rAlgAct hwf
  | rContP hlt => intro m Γ' ρ hρ; exact .rContP hlt
  | rVal _ ih => intro m Γ' ρ hρ; exact .rVal (ih ρ hρ)
  | rApp _ _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rApp (ih1 ρ hρ) (ih2 ρ hρ)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rLetReg (ih1 ρ hρ) hwfa hwfb (ih2 (liftRen ρ) (rty_ren_lift1 ρ hρ))
  | rSplit _ _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rSplit (ih1 ρ hρ) (ih2 (liftRen (liftRen ρ)) (rty_ren_lift2 ρ hρ))
  | rCase _ _ _ ih1 ih2 ih3 =>
      intro m Γ' ρ hρ
      exact .rCase (ih1 ρ hρ) (ih2 (liftRen ρ) (rty_ren_lift1 ρ hρ))
        (ih3 (liftRen ρ) (rty_ren_lift1 ρ hρ))
  | rAbsurd _ hwf ih =>
      intro m Γ' ρ hρ
      exact .rAbsurd (ih ρ hρ) hwf
  | rGet _ ih => intro m Γ' ρ hρ; exact .rGet (ih ρ hρ)
  | rReplace _ _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rReplace (ih1 ρ hρ) (ih2 ρ hρ)
  | rWithAlgPass _ _ ih1 ih2 =>
      intro m Γ' ρ hρ
      exact .rWithAlgPass (ih1 ρ hρ) (ih2 (liftRen ρ) (rty_ren_lift1 ρ hρ))
  | rWithAlgAct _ hwf hbody ihv ihb =>
      rename_i Γ0 vAlg0 e0 b0 a0
      intro m Γ' ρ hρ
      exact .rWithAlgAct (ihv ρ hρ) hwf
        (fun ST' p hle hlen happ => ihb ST' p hle hlen happ
          (Γ' := RCtx.extend (RTy.contP p) Γ') (liftRen ρ)
          (by
            intro x ax hx
            exact Fin.cases (motive := fun y =>
                (RCtx.extend (RTy.contP p) Γ0) y = some ax →
                  (RCtx.extend (RTy.contP p) Γ') (liftRen ρ y) = some ax)
              (fun hx => by simp [RCtx.extend] at hx; subst hx; rfl)
              (fun i hx => by
                simp [RCtx.extend] at hx
                have hnew : Γ' (ρ i) = some ax := hρ i ax hx
                simp [RCtx.extend, liftRen, hnew])
              x hx))
  | rRoll _ ih => intro m Γ' ρ hρ; exact .rRoll (ih ρ hρ)
  | rContD hwf => intro m Γ' ρ hρ; exact .rContD hwf
  | rUnroll _ hwf _ ihv ihbody =>
      intro m Γ' ρ hρ
      exact .rUnroll (ihv ρ hρ) hwf (ihbody (liftRen ρ) (rty_ren_lift1 ρ hρ))
  | rBorReg hx hwf _ ihbody =>
      intro m Γ' ρ hρ
      exact .rBorReg (hρ _ _ hx) hwf (ihbody (liftRen ρ) (rty_ren_lift1 ρ hρ))
  | rProjRefFst _ ih => intro m Γ' ρ hρ; exact .rProjRefFst (ih ρ hρ)
  | rProjRefSnd _ ih => intro m Γ' ρ hρ; exact .rProjRefSnd (ih ρ hρ)
  | rResume _ _ ih1 ih2 => intro m Γ' ρ hρ; exact .rResume (ih1 ρ hρ) (ih2 ρ hρ)


/-! ## 3b. Value strength adjustment and store swap -/

theorem rty_val_at {ST : StoreTy} {bd bd₀ : Nat} {n : Nat} {Γ : RCtx n} {v : EVal n} {a : RTy}
    (h : RTyping ST bd₀ Γ v a) (hwf : RTy.wf bd a) : RTyping ST bd Γ v a := by
  by_cases hb : bd ≤ bd₀
  · exact rtyping_val_strengthen h hb hwf rfl
  · exact rtyping_weaken_bound h (by omega)

/-- Transport a value typing between stores that agree below `p` (source store `none`
    at `p`, so no active cell at `p` is ever read); only valid at bounds `≤ p + 1`. -/
theorem rtyping_swap {ST1 ST2 : StoreTy} {bd p : Nat} {s : TermSort} {n : Nat}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy}
    (h : RTyping ST1 bd Γ t a)
    (hagr : ∀ j, j ≤ p → j < bd → ST1[j]? = ST2[j]?)
    (hbd : bd ≤ p + 1) : RTyping ST2 bd Γ t a := by
  revert hbd hagr
  induction h with
  | rVar hx hwf =>
      intro agr hbd
      exact .rVar hx hwf
  | rUnit =>
      intro agr hbd
      exact .rUnit
  | rLoc hlt hst hcell hwf =>
      rename_i l cells0 a0
      intro agr hbd
      exact .rLoc hlt ((agr _ (by omega) hlt).symm.trans hst) hcell hwf
  | rLam hle hwfa hwfb hbody ih =>
      intro agr hbd
      exact .rLam hle hwfa hwfb
        (ih (fun j hjp hjr => agr j hjp (Nat.lt_of_lt_of_le hjr hle)) (by omega))
  | rPair _ _ ih1 ih2 =>
      intro agr hbd
      exact .rPair (ih1 agr hbd) (ih2 agr hbd)
  | rInl _ hwf ih =>
      intro agr hbd
      exact .rInl (ih agr hbd) hwf
  | rInr _ hwf ih =>
      intro agr hbd
      exact .rInr (ih agr hbd) hwf
  | rAlgPass hwf =>
      intro agr hbd
      exact .rAlgPass hwf
  | rAlgAct hwf =>
      intro agr hbd
      exact .rAlgAct hwf
  | rContP hlt =>
      intro agr hbd
      exact .rContP hlt
  | rVal _ ih =>
      intro agr hbd
      exact .rVal (ih agr hbd)
  | rApp _ _ ih1 ih2 =>
      intro agr hbd
      exact .rApp (ih1 agr hbd) (ih2 agr hbd)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro agr hbd
      exact .rLetReg (ih1 agr hbd) hwfa hwfb (ih2 agr hbd)
  | rSplit _ _ ih1 ih2 =>
      intro agr hbd
      exact .rSplit (ih1 agr hbd) (ih2 agr hbd)
  | rCase _ _ _ ih1 ih2 ih3 =>
      intro agr hbd
      exact .rCase (ih1 agr hbd) (ih2 agr hbd) (ih3 agr hbd)
  | rAbsurd _ hwf ih =>
      intro agr hbd
      exact .rAbsurd (ih agr hbd) hwf
  | rGet _ ih =>
      intro agr hbd
      exact .rGet (ih agr hbd)
  | rReplace _ _ ih1 ih2 =>
      intro agr hbd
      exact .rReplace (ih1 agr hbd) (ih2 agr hbd)
  | rWithAlgPass _ _ ih1 ih2 =>
      intro agr hbd
      exact .rWithAlgPass (ih1 agr hbd) (ih2 agr hbd)
  | rWithAlgAct _ hwf hbody ihv ihb =>
      intro agr hbd
      refine .rWithAlgAct (ihv agr hbd) hwf ?_
      intro ST' p' hle hlen happ
      exact hbody ST' p' hle hlen (fun j hj => by
        have hjp : j ≤ p := by omega
        rw [agr j hjp (by omega)]
        exact happ j hj)
  | rRoll _ ih => intro agr hbd; exact .rRoll (ih agr hbd)
  | rContD hwf => intro agr hbd; exact .rContD hwf
  | rUnroll _ hwf _ ihv ihbody =>
      intro agr hbd; exact .rUnroll (ihv agr hbd) hwf (ihbody agr hbd)
  | rBorReg hx hwf _ ihbody =>
      intro agr hbd; exact .rBorReg hx hwf (ihbody agr hbd)
  | rProjRefFst _ ih => intro agr hbd; exact .rProjRefFst (ih agr hbd)
  | rProjRefSnd _ ih => intro agr hbd; exact .rProjRefSnd (ih agr hbd)
  | rResume _ _ ih1 ih2 => intro agr hbd; exact .rResume (ih1 agr hbd) (ih2 agr hbd)

/-! ## 3c. Substitution under binders -/

theorem rty_sub_lift1 {ST : StoreTy} {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (σ : Fin n → EVal m)
    (hσ : ∀ x ax bd, Γ x = some ax → RTy.wf bd ax → RTyping ST bd Γ' (σ x) ax) :
    ∀ x ax bd, (RCtx.extend a Γ) x = some ax → RTy.wf bd ax →
      RTyping ST bd (RCtx.extend a Γ') (liftSub σ x) ax := by
  intro x ax bd hx hwf
  exact Fin.cases (motive := fun y => (RCtx.extend a Γ) y = some ax → RTy.wf bd ax →
      RTyping ST bd (RCtx.extend a Γ') (liftSub σ y) ax)
    (fun hx hwf => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwf)
    (fun i hx hwf => by
      simp only [RCtx.extend] at hx
      exact rtyping_ren Fin.succ (hσ i ax bd hx hwf)
        (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
    x hx hwf

theorem rty_ren_lift1' {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy} {bound : Nat}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → RTy.wf bound ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a Γ) x = some ax → RTy.wf bound ax →
      (RCtx.extend a Γ') (liftRen ρ x) = some ax := by
  intro x ax hx hwf
  exact Fin.cases (motive := fun y => (RCtx.extend a Γ) y = some ax → RTy.wf bound ax →
      (RCtx.extend a Γ') (liftRen ρ y) = some ax)
    (fun hx hwf => by simp [RCtx.extend] at hx; subst hx; rfl)
    (fun i hx hwf => by
      simp only [RCtx.extend] at hx
      have hnew := hρ i ax hx hwf
      simp [RCtx.extend, liftRen, hnew])
    x hx hwf

theorem rty_ren_lift2' {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a1 a2 : RTy} {bound : Nat}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → RTy.wf bound ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a2 (RCtx.extend a1 Γ)) x = some ax → RTy.wf bound ax →
      (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) x) = some ax := by
  intro x ax hx hwf
  exact Fin.cases (motive := fun y => (RCtx.extend a2 (RCtx.extend a1 Γ)) y = some ax →
      RTy.wf bound ax → (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) y) = some ax)
    (fun hx hwf => by simp [RCtx.extend] at hx; subst hx; rfl)
    (fun i hx hwf => by
      simp only [RCtx.extend] at hx
      exact Fin.cases (motive := fun z => (RCtx.extend a1 Γ) z = some ax → RTy.wf bound ax →
          (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftRen (liftRen ρ) z.succ) = some ax)
        (fun hx hwf => by simp [RCtx.extend] at hx; subst hx; rfl)
        (fun j hx hwf => by
          simp only [RCtx.extend] at hx
          have hnew := hρ j ax hx hwf
          simp [RCtx.extend, liftRen, hnew])
        i hx hwf)
    x hx hwf

theorem rty_ren_filterWf' {n m r : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (ρ : Fin n → Fin m)
    (hρ : ∀ x ax, Γ x = some ax → RTy.wf r ax → Γ' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a (RCtx.filterWf r Γ)) x = some ax →
      (RCtx.extend a (RCtx.filterWf r Γ')) (liftRen ρ x) = some ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a (RCtx.filterWf r Γ)) y = some ax →
      (RCtx.extend a (RCtx.filterWf r Γ')) (liftRen ρ y) = some ax)
    (fun hx => by
      simp [RCtx.extend] at hx
      subst hx
      rfl)
    (fun i hx => by
      cases rty_filterWf_inv hx with
      | intro hgi hwf0 =>
          simp [RTy.wf] at hwf0
          have hnew := hρ i ax hgi hwf0
          simp [RCtx.extend, liftRen, RCtx.filterWf, hwf0, hnew])
    x hx

theorem rtyping_ren' : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n m : Nat}
    {Γ : RCtx n} {Γ' : RCtx m} {t : ETerm s n} {a : RTy}
    (ρ : Fin n → Fin m),
    RTyping ST bound Γ t a →
    s = .val →
    (∀ x ax, Γ x = some ax → RTy.wf bound ax → Γ' (ρ x) = some ax) →
    RTyping ST bound Γ' (renETerm ρ t) a := by
  intro ST bound s n m Γ Γ' t a ρ h hsort hρ
  revert hsort hρ Γ' ρ m
  induction h with
  | rVar hx hwf =>
      rename_i x a0
      intro m Γ' ρ hsort hρ
      exact .rVar (hρ x a0 hx hwf) hwf
  | rUnit => intro m Γ' ρ hsort hρ; exact .rUnit
  | rLoc hlt hst hcell hwf =>
      intro m Γ' ρ hsort hρ
      exact .rLoc hlt hst hcell hwf
  | rLam hle hwfa hwfb hbody =>
      intro m Γ' ρ hsort hρ
      exact .rLam hle hwfa hwfb
        (rtyping_ren (liftRen ρ) hbody
          (rty_ren_filterWf' ρ (fun x ax hx hwf =>
            hρ x ax hx (rty_wf_mono hle hwf))))
  | rPair _ _ ih1 ih2 =>
      intro m Γ' ρ hsort hρ
      exact .rPair (ih1 ρ rfl hρ) (ih2 ρ rfl hρ)
  | rInl _ hwf ih =>
      intro m Γ' ρ hsort hρ
      exact .rInl (ih ρ rfl hρ) hwf
  | rInr _ hwf ih =>
      intro m Γ' ρ hsort hρ
      exact .rInr (ih ρ rfl hρ) hwf
  | rAlgPass hwf => intro m Γ' ρ hsort hρ; exact .rAlgPass hwf
  | rAlgAct hwf => intro m Γ' ρ hsort hρ; exact .rAlgAct hwf
  | rContP hlt => intro m Γ' ρ hsort hρ; exact .rContP hlt
  | rRoll _ ih =>
      intro m Γ' ρ hsort hρ
      exact .rRoll (ih ρ rfl hρ)
  | rContD hwf => intro m Γ' ρ hsort hρ; exact .rContD hwf
  | _ => intro m Γ' ρ hsort hρ; simp at hsort


theorem rty_sub_lift1_filterWf {ST : StoreTy} {n m r : Nat}
    {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (σ : Fin n → EVal m)
    (hσ : ∀ x ax bd, Γ x = some ax → RTy.wf bd ax → RTyping ST bd Γ' (σ x) ax) :
    ∀ x ax bd, (RCtx.extend a (RCtx.filterWf r Γ)) x = some ax → RTy.wf bd ax →
      RTyping ST bd (RCtx.extend a (RCtx.filterWf r Γ')) (liftSub σ x) ax := by
  intro x ax bd hx hwf
  exact Fin.cases (motive := fun y =>
      (RCtx.extend a (RCtx.filterWf r Γ)) y = some ax → RTy.wf bd ax →
        RTyping ST bd (RCtx.extend a (RCtx.filterWf r Γ')) (liftSub σ y) ax)
    (fun hx hwf => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwf)
    (fun i hx hwf => by
      cases rty_filterWf_inv hx with
      | intro hgi hwf0 =>
          simp [RTy.wf] at hwf0
          have hv := hσ i ax bd hgi hwf
          by_cases hrb : r ≤ bd
          · have hv' := rtyping_val_strengthen hv hrb hwf0 rfl
            have hren := rtyping_ren' Fin.succ (Γ' := RCtx.extend a (RCtx.filterWf r Γ')) hv' rfl
              (fun y ay hy hwy => by
                simp [RTy.wf] at hwy
                simp only [RCtx.extend, Fin.cases_succ]
                simp [RCtx.filterWf, hy, hwy])
            exact rtyping_weaken_bound hren hrb
          · have hrb' : bd ≤ r := by omega
            have hv' := rtyping_weaken_bound hv hrb'
            exact rtyping_val_strengthen
              (rtyping_ren' Fin.succ (Γ' := RCtx.extend a (RCtx.filterWf r Γ')) hv' rfl
                (fun y ay hy hwy => by
                  simp [RTy.wf] at hwy
                  simp only [RCtx.extend, Fin.cases_succ]
                  simp [RCtx.filterWf, hy, hwy]))
              hrb' hwf rfl)
    x hx hwf

theorem rty_sub_lift2 {ST : StoreTy} {n m : Nat} {Γ : RCtx n} {Γ' : RCtx m}
    {a1 a2 : RTy} (σ : Fin n → EVal m)
    (hσ : ∀ x ax bd, Γ x = some ax → RTy.wf bd ax → RTyping ST bd Γ' (σ x) ax) :
    ∀ x ax bd, (RCtx.extend a2 (RCtx.extend a1 Γ)) x = some ax → RTy.wf bd ax →
      RTyping ST bd (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftSub (liftSub σ) x) ax := by
  intro x ax bd hx hwf
  exact Fin.cases (motive := fun y =>
      (RCtx.extend a2 (RCtx.extend a1 Γ)) y = some ax → RTy.wf bd ax →
        RTyping ST bd (RCtx.extend a2 (RCtx.extend a1 Γ')) (liftSub (liftSub σ) y) ax)
    (fun hx hwf => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwf)
    (fun i hx hwf => by
      simp only [RCtx.extend] at hx
      exact Fin.cases (motive := fun z =>
          (RCtx.extend a1 Γ) z = some ax → RTy.wf bd ax →
            RTyping ST bd (RCtx.extend a2 (RCtx.extend a1 Γ'))
              (liftSub (liftSub σ) z.succ) ax)
        (fun hx hwf => by
          simp [RCtx.extend] at hx
          subst hx
          exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwf)
        (fun j hx hwf => by
          simp only [RCtx.extend] at hx
          exact rtyping_ren Fin.succ
            (rtyping_ren Fin.succ (Γ' := RCtx.extend a1 Γ') (hσ j ax bd hx hwf)
              (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
            (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
        i hx hwf)
    x hx hwf

theorem rty_sub_lift1_contP {ST1 ST2 : StoreTy} {n m p : Nat}
    {Γ : RCtx n} {Γ' : RCtx m} (σ : Fin n → EVal m)
    (hσ : ∀ x ax bd, Γ x = some ax → RTy.wf bd ax → RTyping ST1 bd Γ' (σ x) ax)
    (hagr : ∀ j, j ≤ p → ST1[j]? = ST2[j]?) :
    ∀ x ax, (RCtx.extend (RTy.contP p) Γ) x = some ax → RTy.wf (p + 1) ax →
      RTyping ST2 (p + 1) (RCtx.extend (RTy.contP p) Γ') (liftSub σ x) ax := by
  intro x ax hx hwf
  exact Fin.cases (motive := fun y =>
      (RCtx.extend (RTy.contP p) Γ) y = some ax → RTy.wf (p + 1) ax →
        RTyping ST2 (p + 1) (RCtx.extend (RTy.contP p) Γ') (liftSub σ y) ax)
    (fun hx hwf => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwf)
    (fun i hx hwf => by
      simp only [RCtx.extend] at hx
      have hv := hσ i ax (p + 1) hx hwf
      have hsw := rtyping_swap hv (fun j hj _ => hagr j hj) (Nat.le_refl _)
      exact rtyping_ren Fin.succ hsw
        (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
    x hx hwf


/-- Substitution under one `extend`, same store and bound. -/
theorem rty_sub_ext {ST : StoreTy} {bound n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (σ : Fin n → EVal m)
    (hσ : ∀ x ax, Γ x = some ax → RTyping ST bound Γ' (σ x) ax)
    (hwa : RTy.wf bound a) :
    ∀ x ax, (RCtx.extend a Γ) x = some ax →
      RTyping ST bound (RCtx.extend a Γ') (liftSub σ x) ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a Γ) y = some ax →
      RTyping ST bound (RCtx.extend a Γ') (liftSub σ y) ax)
    (fun hx => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwa)
    (fun i hx => by
      simp only [RCtx.extend] at hx
      exact rtyping_ren Fin.succ (hσ i ax hx)
        (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
    x hx

/-- Substitution under `extend a (filterWf r Γ)` (lambda bodies), lowered to bound `r`. -/
theorem rty_sub_filterWf {ST : StoreTy} {bound r n m : Nat} {Γ : RCtx n} {Γ' : RCtx m} {a : RTy}
    (σ : Fin n → EVal m)
    (hσ : ∀ x ax, Γ x = some ax → RTyping ST bound Γ' (σ x) ax)
    (hle : r ≤ bound) (hwa : RTy.wf r a) :
    ∀ x ax, (RCtx.extend a (RCtx.filterWf r Γ)) x = some ax →
      RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ')) (liftSub σ x) ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend a (RCtx.filterWf r Γ)) y = some ax →
      RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ')) (liftSub σ y) ax)
    (fun hx => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases]) hwa)
    (fun i hx => by
      cases rty_filterWf_inv hx with
      | intro hgi hwf0 =>
          simp [RTy.wf] at hwf0
          exact rtyping_ren' Fin.succ
            (Γ' := RCtx.extend a (RCtx.filterWf r Γ'))
            (rtyping_val_strengthen (hσ i ax hgi) hle hwf0 rfl) rfl
            (fun y ay hy hwy => by
              simp [RTy.wf] at hwy
              simp only [RCtx.extend, Fin.cases_succ]
              simp [RCtx.filterWf, hy, hwy]))
    x hx

/-- Substitution under `extend (contP p)`, moving to an agreeing store and to bound `p+1`. -/
theorem rty_sub_contP {ST ST₂ : StoreTy} {bound n m p : Nat} {Γ : RCtx n} {Γ' : RCtx m}
    (σ : Fin n → EVal m)
    (hσ : ∀ x ax, Γ x = some ax → RTyping ST bound Γ' (σ x) ax)
    (hagree : STCellsLeBelow bound ST ST₂) (hle : bound ≤ p) :
    ∀ x ax, (RCtx.extend (RTy.contP p) Γ) x = some ax →
      RTyping ST₂ (p + 1) (RCtx.extend (RTy.contP p) Γ') (liftSub σ x) ax := by
  intro x ax hx
  exact Fin.cases (motive := fun y => (RCtx.extend (RTy.contP p) Γ) y = some ax →
      RTyping ST₂ (p + 1) (RCtx.extend (RTy.contP p) Γ') (liftSub σ y) ax)
    (fun hx => by
      simp [RCtx.extend] at hx
      subst hx
      exact .rVar (by first | rfl | simp [RCtx.extend, Fin.cases])
        (by simp [RTy.wf, RTy.wfB]))
    (fun i hx => by
      simp only [RCtx.extend] at hx
      exact rtyping_ren Fin.succ
        (rtyping_weaken_bound (rtyping_cells_mono hagree (hσ i ax hx)) (by omega))
        (by intro y ay hy; simp only [RCtx.extend, Fin.cases_succ]; exact hy))
    x hx

theorem rtyping_sub : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n m : Nat}
    {Γ : RCtx n} {Γ' : RCtx m} {t : ETerm s n} {a : RTy}
    (σ : Fin n → EVal m),
    RTyping ST bound Γ t a →
    (∀ x ax, Γ x = some ax → RTyping ST bound Γ' (σ x) ax) →
    RTyping ST bound Γ' (subETerm σ t) a := by
  intro ST bound s n m Γ Γ' t a σ h hσ
  revert hσ Γ' σ m
  induction h with
  | rVar hx hwf =>
      rename_i x a0
      intro m Γ' σ hσ
      exact hσ x a0 hx
  | rUnit => intro m Γ' σ hσ; exact .rUnit
  | rLoc hlt hst hcell hwf => intro m Γ' σ hσ; exact .rLoc hlt hst hcell hwf
  | rLam hle hwfa hwfb hbody ih =>
      intro m Γ' σ hσ
      exact .rLam hle hwfa hwfb
        (ih (liftSub σ) (rty_sub_filterWf σ hσ hle hwfa))
  | rPair _ _ ih1 ih2 =>
      intro m Γ' σ hσ
      exact .rPair (ih1 σ hσ) (ih2 σ hσ)
  | rInl _ hwf ih =>
      intro m Γ' σ hσ
      exact .rInl (ih σ hσ) hwf
  | rInr _ hwf ih =>
      intro m Γ' σ hσ
      exact .rInr (ih σ hσ) hwf
  | rAlgPass hwf => intro m Γ' σ hσ; exact .rAlgPass hwf
  | rAlgAct hwf => intro m Γ' σ hσ; exact .rAlgAct hwf
  | rContP hlt => intro m Γ' σ hσ; exact .rContP hlt
  | rVal _ ih => intro m Γ' σ hσ; exact .rVal (ih σ hσ)
  | rApp _ _ ih1 ih2 =>
      intro m Γ' σ hσ
      exact .rApp (ih1 σ hσ) (ih2 σ hσ)
  | rLetReg _ hwfa hwfb _ ih1 ih2 =>
      intro m Γ' σ hσ
      exact .rLetReg (ih1 σ hσ) hwfa hwfb
        (ih2 (liftSub σ) (rty_sub_ext σ hσ hwfa))
  | rSplit h1 _ ih1 ih2 =>
      intro m Γ' σ hσ
      have h1w := rtyping_ty_wf h1
      simp [RTy.wf, RTy.wfB] at h1w
      exact .rSplit (ih1 σ hσ)
        (ih2 (liftSub (liftSub σ))
          (rty_sub_ext (liftSub σ) (rty_sub_ext σ hσ h1w.1) h1w.2))
  | rCase h1 _ _ ih1 ih2 ih3 =>
      intro m Γ' σ hσ
      have h1w := rtyping_ty_wf h1
      simp [RTy.wf, RTy.wfB] at h1w
      exact .rCase (ih1 σ hσ)
        (ih2 (liftSub σ) (rty_sub_ext σ hσ h1w.1))
        (ih3 (liftSub σ) (rty_sub_ext σ hσ h1w.2))
  | rAbsurd _ hwf ih =>
      intro m Γ' σ hσ
      exact .rAbsurd (ih σ hσ) hwf
  | rGet _ ih => intro m Γ' σ hσ; exact .rGet (ih σ hσ)
  | rReplace _ _ ih1 ih2 =>
      intro m Γ' σ hσ
      exact .rReplace (ih1 σ hσ) (ih2 σ hσ)
  | rWithAlgPass h1 _ ih1 ih2 =>
      intro m Γ' σ hσ
      have h1w := rtyping_ty_wf h1
      simp [RTy.wf, RTy.wfB] at h1w
      exact .rWithAlgPass (ih1 σ hσ)
        (ih2 (liftSub σ) (rty_sub_ext σ hσ h1w))
  | rWithAlgAct _ hwf hbody ihv ihb =>
      intro m Γ' σ hσ
      exact .rWithAlgAct (ihv σ hσ) hwf
        (fun ST' p hle hlen happ =>
          ihb ST' p hle hlen happ
            (Γ' := RCtx.extend (RTy.contP p) Γ') (liftSub σ)
            (rty_sub_contP σ hσ
              (fun j hj => by
                rw [List.getElem?_append_left (l₁ := ST')
                  (by rw [← hlen]; exact Nat.lt_of_lt_of_le hj hle)]
                exact happ j hj)
              hle))
  | rRoll _ ih => intro m Γ' σ hσ; exact .rRoll (ih σ hσ)
  | rContD hwf => intro m Γ' σ hσ; exact .rContD hwf
  | rUnroll _ hwf _ ihv ihbody =>
      intro m Γ' σ hσ
      exact .rUnroll (ihv σ hσ) hwf (ihbody (liftSub σ) (rty_sub_ext σ hσ hwf))
  | rBorReg hx hwf hbody ihbody =>
      intro m Γ' σ hσ
      exact .rLetReg (.rVal (hσ _ _ hx)) hwf
        (rtyping_ty_wf (ihbody (liftSub σ) (rty_sub_ext σ hσ hwf)))
        (ihbody (liftSub σ) (rty_sub_ext σ hσ hwf))
  | rProjRefFst _ ih => intro m Γ' σ hσ; exact .rProjRefFst (ih σ hσ)
  | rProjRefSnd _ ih => intro m Γ' σ hσ; exact .rProjRefSnd (ih σ hσ)
  | rResume _ _ ih1 ih2 => intro m Γ' σ hσ; exact .rResume (ih1 σ hσ) (ih2 σ hσ)

/-- Closed 1-variable substitution `e[0 := v]`. -/
theorem rtyping_subst0 {ST : StoreTy} {bound : Nat} {Γ : RCtx 1} {a b : RTy}
    {e : EExpr 1} {v : EVal 0} :
    RTyping ST bound Γ e b →
    Γ 0 = some a →
    RTyping ST bound RCtx.empty v a →
    RTyping ST bound RCtx.empty (subst0 v e) b := by
  intro he h0 hv
  apply rtyping_sub (Fin.cases v Fin.elim0) he
  intro x ax hx
  exact Fin.cases (motive := fun y => Γ y = some ax →
      RTyping ST bound RCtx.empty (Fin.cases v Fin.elim0 y) ax)
    (fun hx => by
      simp [h0] at hx
      subst hx
      exact hv)
    (fun i hx => Fin.elim0 i)
    x hx

/-- Closed 2-variable substitution `e[0 := v2, 1 := v1]`. -/
theorem rtyping_subst00 {ST : StoreTy} {bound : Nat} {a1 a2 b : RTy}
    {e : EExpr 2} {v1 v2 : EVal 0} :
    RTyping ST bound (RCtx.extend a2 (RCtx.extend a1 RCtx.empty)) e b →
    RTyping ST bound RCtx.empty v1 a1 →
    RTyping ST bound RCtx.empty v2 a2 →
    RTyping ST bound RCtx.empty (subst00 v1 v2 e) b := by
  intro he hv1 hv2
  apply rtyping_sub (Fin.cases v2 (Fin.cases v1 Fin.elim0)) he
  intro x ax hx
  exact Fin.cases (motive := fun y =>
      (RCtx.extend a2 (RCtx.extend a1 RCtx.empty)) y = some ax →
        RTyping ST bound RCtx.empty
          ((Fin.cases v2 (Fin.cases v1 Fin.elim0) : Fin 2 → EVal 0) y) ax)
    (fun hx => by simp [RCtx.extend] at hx; subst hx; exact hv2)
    (fun i hx => Fin.cases (motive := fun z =>
        (RCtx.extend a1 RCtx.empty) z = some ax →
          RTyping ST bound RCtx.empty ((Fin.cases v1 Fin.elim0 : Fin 1 → EVal 0) z) ax)
      (fun hx => by simp [RCtx.extend] at hx; subst hx; exact hv1)
      (fun j hx => Fin.elim0 j)
      i hx)
    x hx

/-! ## 4. Store and stack plumbing -/

/-! ### 4.1 Generic `List.getElem?` facts -/

theorem list_getElem?_some_lt {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem list_exists_getElem?_of_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    ∃ a, l[i]? = some a :=
  ⟨l[i], List.getElem?_eq_getElem h⟩

theorem list_getElem?_singleton {α : Type} {a b : α} {k : Nat}
    (h : ([a] : List α)[k]? = some b) : k = 0 := by
  have hk : k < 1 := by
    simpa using list_getElem?_some_lt h
  omega

theorem list_getElem?_append_singleton_self {α : Type} (l : List α) (a : α) :
    (l ++ [a])[l.length]? = some a := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem list_getElem?_append_singleton_at {α : Type} {l : List α} {a : α} {j : Nat}
    (h : j = l.length) : (l ++ [a])[j]? = some a := by
  rw [h]
  exact list_getElem?_append_singleton_self l a

theorem list_getElem?_append_singleton_none {α : Type} {l : List α} {a : α} {j : Nat}
    (h : l.length < j) : (l ++ [a])[j]? = none := by
  rw [List.getElem?_append_right (by omega)]
  exact List.getElem?_eq_none (by simp; omega)

/-! ### 4.2 Cell-level well-formedness of a store (`StoreOk`, unfolded) -/

/-- One `StoreOk` index clause, as a standalone predicate (definitionally equal to
    the corresponding `match` inside `StoreOk`). -/
def CellOk (ST : StoreTy) (S : Store) (j : Nat) : Prop :=
  match ST[j]?, S[j]? with
  | none, none => True
  | some RegTy.freed, some RegionState.freed => True
  | some (RegTy.active tys), some (RegionState.active cells) =>
      cells.length = tys.length ∧
      ∀ (c : Nat) (a : RTy) (cell : RCell), tys[c]? = some a → cells[c]? = some cell →
        RTy.wf (j + 1) a ∧ RTyping ST (j + 1) RCtx.empty cell.val a
  | _, _ => False

theorem storeOk_iff {ST : StoreTy} {S : Store} :
    StoreOk ST S ↔ S.length = ST.length ∧ ∀ j, CellOk ST S j :=
  Iff.rfl

theorem storeOk_length {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    S.length = ST.length := h.1

theorem storeOk_cell {ST : StoreTy} {S : Store} (h : StoreOk ST S) (j : Nat) :
    CellOk ST S j := h.2 j

/-- Transport one cell clause between store types/stores that agree on `j`
    (and on all indices below `j + 1`). -/
theorem cellOk_congr {ST1 ST2 : StoreTy} {S1 S2 : Store} {j : Nat}
    (h : CellOk ST1 S1 j) (hst : ST2[j]? = ST1[j]?) (hs : S2[j]? = S1[j]?)
    (hag : StoreAgreeBelow (j + 1) ST1 ST2) : CellOk ST2 S2 j := by
  simp only [CellOk] at h ⊢
  rw [hst, hs]
  cases h1 : ST1[j]? with
  | none =>
      cases h2 : S1[j]? with
      | none => simp only [h1, h2] at h ⊢
      | some x => cases x with
        | freed => simp only [h1, h2] at h ⊢
        | active vals => simp only [h1, h2] at h ⊢
  | some rs =>
      cases rs with
      | freed =>
          cases h2 : S1[j]? with
          | none => simp only [h1, h2] at h ⊢
          | some x => cases x with
            | freed => simp only [h1, h2] at h ⊢
            | active vals => simp only [h1, h2] at h ⊢
      | active tys =>
          cases h2 : S1[j]? with
          | none => simp only [h1, h2] at h ⊢
          | some x => cases x with
            | freed => simp only [h1, h2] at h ⊢
            | active vals =>
                simp only [h1, h2] at h ⊢
                exact ⟨h.1, fun c a v hc1 hc2 =>
                  ⟨(h.2 c a v hc1 hc2).1, rtyping_agree_below hag (h.2 c a v hc1 hc2).2⟩⟩

/-- A cell clause at an index that holds no active region in `ST1` is inherited unchanged
    (the conclusion branch of the `match` cannot fire). -/
theorem cellOk_congr_inactive {ST1 ST2 : StoreTy} {S1 S2 : Store} {j : Nat}
    (h : CellOk ST1 S1 j) (hst : ST2[j]? = ST1[j]?) (hs : S2[j]? = S1[j]?)
    (hna : ∀ cells, ST1[j]? ≠ some (.active cells)) : CellOk ST2 S2 j := by
  simp only [CellOk] at h ⊢
  rw [hst, hs]
  cases h1 : ST1[j]? with
  | none =>
      cases h2 : S1[j]? with
      | none => simp only [h1, h2] at h ⊢
      | some x => cases x with
        | freed => simp only [h1, h2] at h ⊢
        | active vals => simp only [h1, h2] at h ⊢
  | some rs =>
      cases rs with
      | freed =>
          cases h2 : S1[j]? with
          | none => simp only [h1, h2] at h ⊢
          | some x => cases x with
            | freed => simp only [h1, h2] at h ⊢
            | active vals => simp only [h1, h2] at h ⊢
      | active cells => exact absurd h1 (hna cells)

/-! ### 4.3 `getElem?` behaviour of the store operations -/

theorem storeTyFree_getElem? {ST : StoreTy} {i j : Nat} :
    (storeTyFree ST i)[j]? =
      if i = j then (if i < ST.length then some RegTy.freed else none) else ST[j]? := by
  simp only [storeTyFree]
  exact List.getElem?_set

theorem storeFree_getElem? {S : Store} {i j : Nat} :
    (storeFree S i)[j]? =
      if i = j then (if i < S.length then some RegionState.freed else none) else S[j]? := by
  simp only [storeFree]
  exact List.getElem?_set

theorem storeTyFree_getElem?_ne {ST : StoreTy} {i j : Nat} (h : i ≠ j) :
    (storeTyFree ST i)[j]? = ST[j]? :=
  List.getElem?_set_ne h

theorem storeFree_getElem?_ne {S : Store} {i j : Nat} (h : i ≠ j) :
    (storeFree S i)[j]? = S[j]? :=
  List.getElem?_set_ne h

theorem storeTyFree_getElem?_self {ST : StoreTy} {i : Nat} (hi : i < ST.length) :
    (storeTyFree ST i)[i]? = some RegTy.freed :=
  List.getElem?_set_self hi

theorem storeFree_getElem?_self {S : Store} {i : Nat} (hi : i < S.length) :
    (storeFree S i)[i]? = some RegionState.freed :=
  List.getElem?_set_self hi

theorem storeFree_length {S : Store} {i : Nat} : (storeFree S i).length = S.length := by
  simp only [storeFree, List.length_set]

theorem storeTyFree_length {ST : StoreTy} {i : Nat} : (storeTyFree ST i).length = ST.length := by
  simp only [storeTyFree, List.length_set]

theorem storeTyFree_getElem?_self_none {ST : StoreTy} {i : Nat} (hi : ST.length ≤ i) :
    (storeTyFree ST i)[i]? = none :=
  List.getElem?_eq_none (by rw [storeTyFree_length]; exact hi)

theorem storeUpdate_getElem?_self {S : Store} {l : Loc} {v : EVal 0} {cells : List RCell}
    {cell : RCell} (hs : S[l.regId]? = some (.active cells)) (hc : cells[l.cellId]? = some cell)
    (hlt : l.regId < S.length) :
    (storeUpdate S l v)[l.regId]? = some (.active (cells.set l.cellId { cell with val := v })) := by
  simp only [storeUpdate, hs, RCell.withVal, hc]
  exact List.getElem?_set_self hlt

theorem storeUpdate_getElem?_ne {S : Store} {l : Loc} {v : EVal 0} {j : Nat}
    (h : j ≠ l.regId) : (storeUpdate S l v)[j]? = S[j]? := by
  simp only [storeUpdate]
  cases hs : S[l.regId]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          exact List.getElem?_set_ne (a := RegionState.active (RCell.withVal cells l.cellId v))
            (Ne.symm h)

theorem storeUpdate_length {S : Store} {l : Loc} {v : EVal 0} :
    (storeUpdate S l v).length = S.length := by
  simp only [storeUpdate]
  cases hs : S[l.regId]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          simp [List.length_set]

/-- `storeLookup` on an active region whose cell exists. -/
theorem storeLookup_of_active {S : Store} {l : Loc} {cells : List RCell}
    (hs : S[l.regId]? = some (.active cells)) (hc : l.cellId < cells.length) :
    ∃ v, storeLookup S l = .ok v := by
  simp only [storeLookup, hs]
  cases h : cells[l.cellId]? with
  | none => exact absurd hc (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h))
  | some cell => exact ⟨cell.val, rfl⟩

theorem storeLookup_freed_inv {S : Store} {l : Loc} (h : storeLookup S l = .freed) :
    S[l.regId]? = some .freed := by
  simp only [storeLookup] at h
  cases hs : S[l.regId]? with
  | none => simp [hs] at h ⊢
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          simp [hs] at h ⊢
          cases hc : cells[l.cellId]? with
          | none => simp [hc] at h ⊢
          | some v => simp [hc] at h ⊢

theorem storeLookup_oob_inv {S : Store} {l : Loc} (h : storeLookup S l = .oob) :
    S[l.regId]? = none ∨
      ∃ cells, S[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = none := by
  simp only [storeLookup] at h
  cases hs : S[l.regId]? with
  | none => exact Or.inl rfl
  | some rs =>
      cases rs with
      | freed => simp [hs] at h
      | active cells =>
          refine Or.inr ⟨cells, rfl, ?_⟩
          cases hc : cells[l.cellId]? with
          | none => rfl
          | some v => simp [hs, hc] at h

/-- Appending a fresh (empty) region keeps the store free of linear obligations. -/
theorem linFresh_append {S : Store} [h : LinFresh S] :
    LinFresh (S ++ [RegionState.active []]) := by
  refine ⟨fun j c cells cell hj hc hmod => ?_⟩
  rw [List.getElem?_append] at hj
  split at hj
  · exact h.fresh j c cells cell hj hc hmod
  · have h0 : j - S.length = 0 := list_getElem?_singleton hj
    rw [h0] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq, RegionState.active.injEq] at hj
    subst hj
    simp at hc

/-- Freeing a region keeps the store free of linear obligations. -/
theorem linFresh_free {S : Store} [h : LinFresh S] (i : Nat) : LinFresh (storeFree S i) := by
  refine ⟨fun j c cells cell hj hc hmod => ?_⟩
  rw [storeFree_getElem?] at hj
  split at hj
  · split at hj <;> cases hj
  · exact h.fresh j c cells cell hj hc hmod

/-- Overwriting a payload (modality and flags preserved) keeps the store linear-free. -/
theorem linFresh_update {S : Store} [h : LinFresh S] {l : Loc}
    {cellsS : List RCell} {cell0 : RCell}
    (v : EVal 0) (hs : S[l.regId]? = some (.active cellsS))
    (hc0 : cellsS[l.cellId]? = some cell0) :
    LinFresh (storeUpdate S l v) := by
  refine ⟨fun j c cells cell hj hc hmod => ?_⟩
  by_cases hjreg : j = l.regId
  · subst hjreg
    have hnew : (storeUpdate S l v)[l.regId]? =
        some (.active (cellsS.set l.cellId { cell0 with val := v })) :=
      storeUpdate_getElem?_self hs hc0 (list_getElem?_some_lt hs)
    rw [hnew] at hj
    simp only [Option.some.injEq, RegionState.active.injEq] at hj
    subst hj
    rw [List.getElem?_set] at hc
    split at hc
    · split at hc
      · simp only [Option.some.injEq] at hc
        subst hc
        exact h.fresh l.regId l.cellId cellsS cell0 hs hc0 hmod
      · cases hc
    · exact h.fresh l.regId c cellsS cell hs hc hmod
  · rw [storeUpdate_getElem?_ne hjreg] at hj
    exact h.fresh j c cells cell hj hc hmod

/-- A store satisfying `LinFresh` has no unconsumed linear cell, so the region-exit
    leak trap is unreachable from a well-typed configuration. -/
theorem linFresh_not_leak {S : Store} [h : LinFresh S] {j : Nat} {cells : List RCell}
    (hj : S[j]? = some (.active cells)) : hasUnconsumedLinR cells = false := by
  cases hany : hasUnconsumedLinR cells with
  | false => rfl
  | true =>
      obtain ⟨cell, hmem, hpred⟩ := List.any_eq_true.mp hany
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have hcons : cell.consumed = true := h.fresh j c cells cell hj hc hpred.1
      rw [hcons] at hpred
      simp at hpred

/-- A well-typed store region pins down the runtime type and typing of every cell. -/
theorem storeOk_cell_typing {ST : StoreTy} {S : Store} (h : StoreOk ST S) {j : Nat}
    {tys : List RTy} {cells : List RCell} {a : RTy} {c : Nat}
    (hst : ST[j]? = some (.active tys)) (hs : S[j]? = some (.active cells))
    (hc : tys[c]? = some a) :
    ∃ cell, cells[c]? = some cell ∧ RTy.wf (j + 1) a ∧
      RTyping ST (j + 1) RCtx.empty cell.val a := by
  have hc' := h.2 j
  simp only [hst, hs] at hc'
  obtain ⟨hlen, hcl⟩ := hc'
  have hcv : c < cells.length := by
    rw [hlen]
    exact list_getElem?_some_lt hc
  obtain ⟨cell, hv⟩ := list_exists_getElem?_of_lt hcv
  obtain ⟨hwf, hty⟩ := hcl c a cell hc hv
  exact ⟨cell, hv, hwf, hty⟩

/-! ### 4.4 Store agreement -/

theorem storeAgreeBelow_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {ST1 ST2 : StoreTy}
    (h : StoreAgreeBelow b2 ST1 ST2) : StoreAgreeBelow b1 ST1 ST2 :=
  fun j hj => h j (Nat.lt_of_lt_of_le hj hle)

theorem storeAgreeBelow_refl (b : Nat) (ST : StoreTy) : StoreAgreeBelow b ST ST :=
  fun _ _ => rfl

/-! ### 4.5 `ActiveBelow` and `FreedRange` -/

theorem activeBelow_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {ST : StoreTy}
    (h : ActiveBelow b1 ST) : ActiveBelow b2 ST :=
  fun j cells hj => Nat.lt_of_lt_of_le (h j cells hj) hle

theorem activeBelow_free {b i : Nat} {ST : StoreTy} (h : ActiveBelow b ST) :
    ActiveBelow b (storeTyFree ST i) := by
  intro j cells hj
  rw [storeTyFree_getElem?] at hj
  split at hj
  · split at hj
    · cases hj
    · cases hj
  · exact h j cells hj

theorem activeBelow_append_active {b : Nat} {ST : StoreTy} (h : ActiveBelow b ST)
    (_hb : b ≤ ST.length) :
    ActiveBelow (ST.length + 1) (ST ++ [RegTy.active []]) := by
  intro j cells hj
  rw [List.getElem?_append] at hj
  split at hj
  · have := h j cells hj
    omega
  · have hk : j - ST.length = 0 := list_getElem?_singleton hj
    omega

theorem activeBelow_le_length {b : Nat} {ST : StoreTy} {j : Nat} {cells : List RTy}
    (h : ActiveBelow b ST) (hj : ST[j]? = some (.active cells)) : j < b :=
  h j cells hj

theorem freedRange_of_activeBelow {b : Nat} {ST : StoreTy} (h : ActiveBelow b ST) :
    FreedRange b ST.length ST := by
  intro j cells hb hj heq
  exact absurd (h j cells heq) (by omega)

theorem freedRange_free {lo hi i : Nat} {ST : StoreTy} (h : FreedRange lo hi ST) :
    FreedRange lo hi (storeTyFree ST i) := by
  intro j cells hlo hhi heq
  rw [storeTyFree_getElem?] at heq
  split at heq
  · split at heq
    · cases heq
    · cases heq
  · exact h j cells hlo hhi heq

/-! ### 4.6 `StoreOk` preservation -/

theorem storeOk_append_active {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    StoreOk (ST ++ [RegTy.active []]) (S ++ [RegionState.active []]) := by
  rw [storeOk_iff] at h ⊢
  obtain ⟨hlen, hcells⟩ := h
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  intro j
  by_cases hj : j < S.length
  · have hj' : j < ST.length := by omega
    refine cellOk_congr (hcells j) ?_ ?_ ?_
    · exact List.getElem?_append_left (l₂ := [RegTy.active []]) hj'
    · exact List.getElem?_append_left (l₂ := [RegionState.active []]) hj
    · intro k hk
      exact (List.getElem?_append_left (l₂ := [RegTy.active []]) (by omega)).symm
  · by_cases hje : j = S.length
    · simp only [CellOk]
      rw [list_getElem?_append_singleton_at (l := ST) (a := RegTy.active []) (j := j) (by omega),
          list_getElem?_append_singleton_at (l := S) (a := RegionState.active []) (j := j) hje]
      simp
    · have hgt : S.length < j := by omega
      simp only [CellOk]
      rw [list_getElem?_append_singleton_none (l := ST) (a := RegTy.active []) (j := j) (by omega),
          list_getElem?_append_singleton_none (l := S) (a := RegionState.active []) (j := j) hgt]
      simp

theorem storeOk_free {ST : StoreTy} {S : Store} {i : Nat}
    (h : StoreOk ST S) (hi : i < ST.length) (hab : ActiveBelow (i + 1) ST) :
    StoreOk (storeTyFree ST i) (storeFree S i) := by
  rw [storeOk_iff] at h ⊢
  obtain ⟨hlen, hcells⟩ := h
  have hiS : i < S.length := by omega
  refine ⟨by simp only [storeTyFree_length, storeFree_length]; exact hlen, ?_⟩
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [CellOk]
    rw [storeTyFree_getElem?_self hi, storeFree_getElem?_self hiS]
    simp
  · by_cases hlt : j < i
    · refine cellOk_congr (hcells j) ?_ ?_ ?_
      · exact storeTyFree_getElem?_ne (Ne.symm hji)
      · exact storeFree_getElem?_ne (Ne.symm hji)
      · intro k hk
        exact (storeTyFree_getElem?_ne (by omega)).symm
    · refine cellOk_congr_inactive (hcells j) ?_ ?_ ?_
      · exact storeTyFree_getElem?_ne (Ne.symm hji)
      · exact storeFree_getElem?_ne (Ne.symm hji)
      · intro cells hcontra
        exact absurd (hab j cells hcontra) (by omega)

theorem storeOk_update {ST : StoreTy} {S : Store} {l : Loc} {cells : List RTy} {v : EVal 0}
    {a : RTy} (h : StoreOk ST S) (hst : ST[l.regId]? = some (.active cells))
    (hcell : cells[l.cellId]? = some a)
    (hv : RTyping ST (l.regId + 1) RCtx.empty v a) :
    StoreOk ST (storeUpdate S l v) := by
  rw [storeOk_iff] at h ⊢
  obtain ⟨hlen, hcells⟩ := h
  have hltST : l.regId < ST.length := list_getElem?_some_lt hst
  have hltS : l.regId < S.length := by omega
  have hc := hcells l.regId
  cases hs : S[l.regId]? with
  | none => simp only [CellOk, hst, hs] at hc
  | some rs =>
      cases rs with
      | freed => simp only [CellOk, hst, hs] at hc
      | active cellsS =>
          simp only [CellOk, hst, hs] at hc
          obtain ⟨hlen2, hcl⟩ := hc
          have hvw : RTy.wf (l.regId + 1) a := rtyping_ty_wf hv
          have hcellLt : l.cellId < cells.length := list_getElem?_some_lt hcell
          have hcellS : ∃ c0 : RCell, cellsS[l.cellId]? = some c0 := by
            have hlt : l.cellId < cellsS.length := by rw [hlen2]; exact hcellLt
            exact list_exists_getElem?_of_lt hlt
          obtain ⟨cell0, hcell0⟩ := hcellS
          refine ⟨by simp only [storeUpdate_length]; exact hlen, ?_⟩
          intro j
          by_cases hj : j = l.regId
          · rw [hj]
            simp only [CellOk, hst, storeUpdate_getElem?_self hs hcell0 hltS]
            refine ⟨by rw [List.length_set, hlen2], ?_⟩
            intro c a' cell' hc1 hc2
            by_cases hce : c = l.cellId
            · subst hce
              rw [List.getElem?_set_self (by rw [hlen2]; exact hcellLt)] at hc2
              rw [hcell] at hc1
              simp only [Option.some.injEq] at hc1 hc2
              subst hc1
              subst hc2
              exact ⟨hvw, hv⟩
            · rw [List.getElem?_set_ne (Ne.symm hce)] at hc2
              exact hcl c a' cell' hc1 hc2
          · simp only [CellOk]
            rw [storeUpdate_getElem?_ne hj]
            exact hcells j

/-! ### 4.7 Stack typing depends only on the store below the bound -/

theorem stackTyping_agree_below {ST1 ST2 : StoreTy} {bound : Nat} {F : List Frame}
    {a b : RTy} (hague : StoreAgreeBelow bound ST1 ST2)
    (h : StackTyping ST1 bound F a b) : StackTyping ST2 bound F a b := by
  revert hague
  induction h with
  | sNil => intro _; exact .sNil
  | sLetCont hwf1 hwf2 hbody htail ih =>
      intro hg
      exact .sLetCont hwf1 hwf2 (rtyping_agree_below hg hbody) (ih hg)
  | sLetMark hle hlt hfr hawf htail ih =>
      rename_i ob i FF aa bb
      intro hg
      refine .sLetMark hle ?_ ?_ hawf (ih (fun j hj => hg j (by omega)))
      · apply Nat.lt_of_not_le
        intro hc
        have hnone : ST2[i]? = none := List.getElem?_eq_none hc
        have h1 : ST1[i]? = none := by rw [hg i (by omega)]; exact hnone
        rw [List.getElem?_eq_none_iff] at h1
        omega
      · intro j cells hlo hhi heq
        rw [← hg j (by omega)] at heq
        exact hfr j cells hlo hhi heq
  | sPrompt hle hlt hfr hawf htail ih =>
      rename_i ob p FF aa bb
      intro hg
      refine .sPrompt hle ?_ ?_ hawf (ih (fun j hj => hg j (by omega)))
      · apply Nat.lt_of_not_le
        intro hc
        have hnone : ST2[p]? = none := List.getElem?_eq_none hc
        have h1 : ST1[p]? = none := by rw [hg p (by omega)]; exact hnone
        rw [List.getElem?_eq_none_iff] at h1
        omega
      · intro j cells hlo hhi heq
        rw [← hg j (by omega)] at heq
        exact hfr j cells hlo hhi heq

/-! ## 5. Canonical forms for closed runtime values -/

/-- The empty runtime context binds no variable (logical emptiness of `Fin 0`). -/
theorem rctx_empty_ne {a : RTy} {x : Fin 0} : ((RCtx.empty : RCtx 0) x) ≠ some a := by
  have := x.isLt
  omega

theorem rctx_extend_zero {n : Nat} {a : RTy} {Γ : RCtx n} :
    (RCtx.extend a Γ) 0 = some a := rfl

theorem rtyping_empty_lam {ST : StoreTy} {bound : Nat} {v : EVal 0} {r : Nat} {a b : RTy}
    (h : RTyping ST bound RCtx.empty v (.arrow r a b)) : ∃ e, v = .lam e := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rLam _ _ _ _ => exact ⟨_, rfl⟩

theorem rtyping_empty_pair {ST : StoreTy} {bound : Nat} {v : EVal 0} {a b : RTy}
    (h : RTyping ST bound RCtx.empty v (.prod a b)) : ∃ v1 v2, v = .pair v1 v2 := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rPair _ _ => exact ⟨_, _, rfl⟩

theorem rtyping_empty_sum {ST : StoreTy} {bound : Nat} {v : EVal 0} {a b : RTy}
    (h : RTyping ST bound RCtx.empty v (.sum a b)) : (∃ w, v = .inl w) ∨ ∃ w, v = .inr w := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rInl _ _ => exact Or.inl ⟨_, rfl⟩
  | rInr _ _ => exact Or.inr ⟨_, rfl⟩

theorem rtyping_empty_loc {ST : StoreTy} {bound : Nat} {v : EVal 0} {r : Nat} {a : RTy}
    (h : RTyping ST bound RCtx.empty v (.ref r a)) : ∃ l, v = .loc l := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rLoc _ _ _ _ => exact ⟨_, rfl⟩

theorem rtyping_empty_loc_inv {ST : StoreTy} {bound : Nat} {v : EVal 0} {r : Nat} {a : RTy}
    (h : RTyping ST bound RCtx.empty v (.ref r a)) :
    ∃ (l : Loc) (cells : List RTy), v = .loc l ∧ l.regId < bound ∧
      ST[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = some a ∧
      a.wf (l.regId + 1) := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rLoc hlt hst hcell hwf => exact ⟨_, _, rfl, hlt, hst, hcell, hwf⟩

theorem rtyping_empty_algAct {ST : StoreTy} {bound : Nat} {v : EVal 0} {b : RTy}
    (h : RTyping ST bound RCtx.empty v (.algAct b)) : v = .algAct := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rAlgAct _ => rfl

theorem rtyping_empty_bot {ST : StoreTy} {bound : Nat} {v : EVal 0}
    (h : RTyping ST bound RCtx.empty v .bot) : False := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne

theorem rtyping_empty_roll {ST : StoreTy} {bound : Nat} {v : EVal 0} {a : RTy}
    (h : RTyping ST bound RCtx.empty v (.mu a)) : ∃ w, v = .roll w := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rRoll _ => exact ⟨_, rfl⟩

theorem rtyping_empty_contD {ST : StoreTy} {bound : Nat} {v : EVal 0} {k : ContId} {a : RTy}
    (h : RTyping ST bound RCtx.empty v (.contD k a)) : v = .contD k := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rContD _ => rfl

theorem rtyping_empty_pair_inv {ST : StoreTy} {bound : Nat} {v : EVal 0} {a b : RTy}
    (h : RTyping ST bound RCtx.empty v (.prod a b)) :
    ∃ v1 v2, v = .pair v1 v2 ∧ RTyping ST bound RCtx.empty v1 a ∧
      RTyping ST bound RCtx.empty v2 b := by
  cases h with
  | rVar hx _ => exact absurd hx rctx_empty_ne
  | rPair hv1 hv2 => exact ⟨_, _, rfl, hv1, hv2⟩

/-! ## 5b. Store reads through `StoreOk` -/

/-- The store agrees with the store typing on the status `<active, len>` of a region. -/
theorem storeOk_store_active {ST : StoreTy} {S : Store} (h : StoreOk ST S) {j : Nat}
    {tys : List RTy} (hst : ST[j]? = some (.active tys)) :
    ∃ cells, S[j]? = some (.active cells) ∧ cells.length = tys.length := by
  have hc := h.2 j
  cases hs : S[j]? with
  | none => simp only [hst, hs] at hc
  | some x => cases x with
    | freed => simp only [hst, hs] at hc
    | active cells =>
        refine ⟨cells, rfl, ?_⟩
        simp only [hst, hs] at hc
        exact hc.1

/-- Inverse of `storeLookup`: an `ok` result exhibits the region and the cell read. -/
theorem storeLookup_ok_inv {S : Store} {l : Loc} {v : EVal 0} (h : storeLookup S l = .ok v) :
    ∃ cells cell, S[l.regId]? = some (.active cells) ∧ cells[l.cellId]? = some cell ∧ cell.val = v := by
  simp only [storeLookup] at h
  cases hs : S[l.regId]? with
  | none => simp [hs] at h
  | some rs =>
      cases rs with
      | freed => simp [hs] at h
      | active cells =>
          refine ⟨cells, ?_⟩
          cases hc : cells[l.cellId]? with
          | none => simp [hs, hc] at h
          | some cell =>
              refine ⟨cell, ?_, rfl, ?_⟩
              · simp
              · simpa [hs, hc] using h

/-- A well-typed active cell whose type is known makes the lookup succeed. -/
theorem storeLookup_ok_of_storeOk {ST : StoreTy} {S : Store} (h : StoreOk ST S) {l : Loc}
    {tys : List RTy} {a : RTy} (hst : ST[l.regId]? = some (.active tys))
    (hc : tys[l.cellId]? = some a) : ∃ v, storeLookup S l = .ok v := by
  obtain ⟨vals, hs, hlen⟩ := storeOk_store_active h hst
  have hc' : l.cellId < vals.length := by
    rw [hlen]
    exact list_getElem?_some_lt hc
  exact storeLookup_of_active hs hc'

/-- Reading cell `l` of a well-typed store yields the value typing recorded in the
    store typing (the region bound is `l.regId + 1`). -/
theorem storeOk_lookup_typing {ST : StoreTy} {S : Store} (h : StoreOk ST S) {l : Loc}
    {tys : List RTy} {a : RTy} (hst : ST[l.regId]? = some (.active tys))
    (hc : tys[l.cellId]? = some a) (v : EVal 0) (hlk : storeLookup S l = .ok v) :
    RTyping ST (l.regId + 1) RCtx.empty v a := by
  obtain ⟨cells, cell, hs, hcv, hval⟩ := storeLookup_ok_inv hlk
  obtain ⟨cell0, hv0, _, hty⟩ := storeOk_cell_typing h hst hs hc
  have hcellEq : cell0 = cell := by
    rw [hv0] at hcv
    simpa using hcv
  subst hcellEq
  rw [← hval]
  exact hty

/-- Freeing the innermost region preserves `ActiveBelow` once the stack discipline
    (`FreedRange ob i`) is known. -/
theorem activeBelow_free_cut {ob i : Nat} {ST : StoreTy}
    (h : ActiveBelow (i + 1) ST) (hfr : FreedRange ob i ST) :
    ActiveBelow ob (storeTyFree ST i) := by
  intro j cells hj
  by_cases hji : i = j
  · subst hji
    by_cases hlt : i < ST.length
    · rw [storeTyFree_getElem?_self hlt] at hj
      cases hj
    · rw [storeTyFree_getElem?_self_none (by omega)] at hj
      cases hj
  · rw [storeTyFree_getElem?_ne hji] at hj
    have hji' : j < i + 1 := h j cells hj
    by_cases hoj : ob ≤ j
    · exact absurd hj (hfr j cells hoj (by omega))
    · omega

/-! ## 6. Single-step preservation -/

theorem step_preservation {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → Step st st' → ConfigTyping st' b := by
  intro hc hstep
  cases hc with
  | mk hle hact hstore hrt hstack =>
    rename_i e0 F0 S0 K0 ST0 bd0 a0 hFresh hLin
    cases hstep with
    | letPush =>
        cases hrt with
        | rLetReg h1 ha hb h2 =>
            exact .mk hle hact hstore h1 (.sLetCont ha hb h2 hstack)
    | letBind =>
        cases hrt with
        | rVal hv =>
            cases hstack with
            | sLetCont hAwf hBwf hbody htail =>
                rename_i bBody
                have hstlen : S0.length = ST0.length := storeOk_length hstore
                have hagree : StoreAgreeBelow bd0 ST0 (ST0 ++ [RegTy.active []]) :=
                  fun j hj => (List.getElem?_append_left (l₂ := [RegTy.active []])
                    (i := j) (by omega)).symm
                haveI : LinFresh (S0 ++ [RegionState.active []]) := linFresh_append
                have hfreed : FreedRange bd0 S0.length (ST0 ++ [RegTy.active []]) := by
                  intro j cells hlo hhi hcontra
                  rw [List.getElem?_append_left (l₂ := [RegTy.active []]) (i := j)
                    (by omega)] at hcontra
                  exact freedRange_of_activeBelow hact j cells hlo (by omega) hcontra
                refine ConfigTyping.mk (ST := ST0 ++ [RegTy.active []])
                  (bound := S0.length + 1) (a := bBody) ?_ ?_ ?_ ?_ ?_
                · simp only [List.length_append, List.length_singleton]; omega
                · rw [hstlen]
                  exact activeBelow_append_active hact hle
                · exact storeOk_append_active hstore
                · exact rtyping_subst0
                    (rtyping_weaken_bound (rtyping_agree_below hagree hbody) (by omega))
                    rctx_extend_zero
                    (rtyping_weaken_bound (rtyping_agree_below hagree hv) (by omega))
                · exact StackTyping.sLetMark (outerBound := bd0) (i := S0.length)
                    (by omega)
                    (by simp only [List.length_append, List.length_singleton]; omega)
                    hfreed hBwf (stackTyping_agree_below hagree htail)
    | letExit =>
        rename_i vExit iExit FExit
        cases hrt with
        | rVal hv =>
            cases hstack with
            | sLetMark hob hilt hfr hAwf htail =>
                rename_i obExit
                haveI : LinFresh (storeFree S0 iExit) := linFresh_free iExit
                have hagree : StoreAgreeBelow obExit ST0 (storeTyFree ST0 iExit) :=
                  fun j hj => (storeTyFree_getElem?_ne (by omega)).symm
                refine ConfigTyping.mk (ST := storeTyFree ST0 iExit) (bound := obExit)
                  (a := a0) ?_ ?_ ?_ ?_ ?_
                · simp only [storeTyFree_length]; omega
                · exact activeBelow_free_cut hact hfr
                · exact storeOk_free hstore hilt hact
                · exact rtyping_agree_below hagree
                    (RTyping.rVal (rtyping_val_strengthen hv (by omega) hAwf rfl))
                · exact stackTyping_agree_below hagree htail
    | allocLinOk hlook =>
        -- Linear allocation is not typeable yet: no `RTyping` rule for `.allocLin`.
        cases hrt
    | allocLinDangled hlook =>
        cases hrt
    | consumeLinOk =>
        cases hrt
    | consumeLinDangled hlook =>
        cases hrt
    | consumeLinLeaked hlook hcell hlock =>
        cases hrt
    | letExitLeaked hlook hleak =>
        exfalso
        rw [linFresh_not_leak hlook] at hleak
        cases hleak
    | promptReturnLeaked hlook hleak =>
        exfalso
        rw [linFresh_not_leak hlook] at hleak
        cases hleak
    | appBeta =>
        cases hrt with
        | rApp hfun harg =>
            cases hfun with
            | rLam hrle hawf _ hbody =>
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (rtyping_weaken_bound
                    (rtyping_subst0 hbody rctx_extend_zero
                      (rtyping_val_strengthen harg hrle hawf rfl))
                    hrle)
                  hstack
    | splitPair =>
        cases hrt with
        | rSplit hv hbody =>
            cases hv with
            | rPair hv1 hv2 =>
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (rtyping_subst00 hbody hv1 hv2) hstack
    | caseInl =>
        cases hrt with
        | rCase hv h1 _ =>
            cases hv with
            | rInl hv' _ =>
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (rtyping_subst0 h1 rctx_extend_zero hv') hstack
    | caseInr =>
        cases hrt with
        | rCase hv _ h2 =>
            cases hv with
            | rInr hv' _ =>
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (rtyping_subst0 h2 rctx_extend_zero hv') hstack
    | unrollRoll =>
        cases hrt with
        | rUnroll hv _ hbody =>
            cases hv with
            | rRoll hv' =>
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (rtyping_subst0 hbody rctx_extend_zero hv') hstack
    | projRefFst hlook =>
        cases hrt with
        | rProjRefFst hv =>
            cases hv with
            | rLoc _ hst hcell _ =>
                obtain ⟨w1, w2, hw, hv1, _⟩ := rtyping_empty_pair_inv
                  (storeOk_lookup_typing hstore hst hcell _ hlook)
                cases hw
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (RTyping.rVal (rtyping_weaken_bound hv1 (by omega))) hstack
    | projRefSnd hlook =>
        cases hrt with
        | rProjRefSnd hv =>
            cases hv with
            | rLoc _ hst hcell _ =>
                obtain ⟨w1, w2, hw, _, hv2⟩ := rtyping_empty_pair_inv
                  (storeOk_lookup_typing hstore hst hcell _ hlook)
                cases hw
                exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
                  (RTyping.rVal (rtyping_weaken_bound hv2 (by omega))) hstack
    | resumeContD =>
        cases hrt with
        | rResume _ hv =>
            exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
              (RTyping.rVal hv) hstack
    | resumeReentered hex =>
        exfalso
        obtain ⟨cell, hk, hused⟩ := hex
        have hf : cell.used = false := hFresh.fresh _ cell hk
        rw [hf] at hused
        cases hused
    | getOk hlook =>
        cases hrt with
        | rGet hv =>
            cases hv with
            | rLoc hlt hst hcell _ =>
                refine ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) ?_ ?_ ?_ ?_ ?_
                · exact hle
                · exact hact
                · exact hstore
                · exact RTyping.rVal (rtyping_weaken_bound
                    (storeOk_lookup_typing hstore hst hcell _ hlook) (by omega))
                · exact hstack
    | getDangled hlook =>
        exfalso
        cases hrt with
        | rGet hv =>
            cases hv with
            | rLoc _ hst hcell _ =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlook
                rcases hlook with h | h <;> cases h
    | replaceOk hlook =>
        cases hrt with
        | rReplace hv1 hv2 =>
            cases hv1 with
            | rLoc hlt hst hcell hwf =>
                obtain ⟨cellsS, hsS, hlenS⟩ := storeOk_store_active hstore hst
                obtain ⟨cell0, hcell0⟩ := list_exists_getElem?_of_lt (by
                  rw [hlenS]; exact list_getElem?_some_lt hcell)
                refine ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0)
                  (hLinFresh := linFresh_update _ hsS hcell0) ?_ ?_ ?_ ?_ ?_
                · exact hle
                · exact hact
                · exact storeOk_update hstore hst hcell
                    (rtyping_val_strengthen hv2 (by omega) hwf rfl)
                · exact RTyping.rVal (rtyping_weaken_bound
                    (storeOk_lookup_typing hstore hst hcell _ hlook) (by omega))
                · exact hstack
    | replaceDangled hlook =>
        exfalso
        cases hrt with
        | rReplace hv1 _ =>
            cases hv1 with
            | rLoc _ hst hcell _ =>
                obtain ⟨w, hw⟩ := storeLookup_ok_of_storeOk hstore hst hcell
                rw [hw] at hlook
                rcases hlook with h | h <;> cases h
    | withAlgPassEnter =>
        cases hrt with
        | rWithAlgPass hv hbody =>
            exact ConfigTyping.mk (ST := ST0) (bound := bd0) (a := a0) hle hact hstore
              (rtyping_subst0 hbody rctx_extend_zero hv) hstack
    | withAlgActEnter =>
        cases hrt with
        | rWithAlgAct hv hAwf hbody =>
            haveI : LinFresh (S0 ++ [RegionState.active []]) := linFresh_append
            have hstlen : S0.length = ST0.length := storeOk_length hstore
            have hbody' := hbody ST0 S0.length (by omega) hstlen
              (fun j _ => cellListLe_refl _)
            have hagree : StoreAgreeBelow bd0 ST0 (ST0 ++ [RegTy.active []]) :=
              fun j hj => (List.getElem?_append_left (l₂ := [RegTy.active []])
                (i := j) (by omega)).symm
            have hfreed : FreedRange bd0 S0.length (ST0 ++ [RegTy.active []]) := by
              intro j cells hlo hhi hcontra
              rw [List.getElem?_append_left (l₂ := [RegTy.active []]) (i := j)
                (by omega)] at hcontra
              exact freedRange_of_activeBelow hact j cells hlo (by omega) hcontra
            refine ConfigTyping.mk (ST := ST0 ++ [RegTy.active []])
              (bound := S0.length + 1) (a := a0) ?_ ?_ ?_ ?_ ?_
            · simp only [List.length_append, List.length_singleton]; omega
            · rw [hstlen]
              exact activeBelow_append_active hact hle
            · exact storeOk_append_active hstore
            · have hcont : RTyping (ST0 ++ [RegTy.active []]) (S0.length + 1) RCtx.empty
                  (.contP S0.length) (.contP S0.length) := .rContP (Nat.lt_succ_self _)
              exact rtyping_subst0 hbody' rctx_extend_zero hcont
            · exact StackTyping.sPrompt (outerBound := bd0) (p := S0.length)
                (by omega)
                (by simp only [List.length_append, List.length_singleton]; omega)
                hfreed hAwf (stackTyping_agree_below hagree hstack)
    | promptReturn =>
        rename_i vRet pPrompt FRet
        cases hrt with
        | rVal hv =>
            cases hstack with
            | sPrompt hob hplt hfr hAwf htail =>
                rename_i obPrompt
                haveI : LinFresh (storeFree S0 pPrompt) := linFresh_free pPrompt
                have hagree : StoreAgreeBelow obPrompt ST0 (storeTyFree ST0 pPrompt) :=
                  fun j hj => (storeTyFree_getElem?_ne (by omega)).symm
                refine ConfigTyping.mk (ST := storeTyFree ST0 pPrompt) (bound := obPrompt)
                  (a := a0) ?_ ?_ ?_ ?_ ?_
                · simp only [storeTyFree_length]; omega
                · exact activeBelow_free_cut hact hfr
                · exact storeOk_free hstore hplt hact
                · exact rtyping_agree_below hagree
                    (RTyping.rVal (rtyping_val_strengthen hv (by omega) hAwf rfl))
                · exact stackTyping_agree_below hagree htail

/-! ## 7. Progress -/

theorem progress {st : MachineState} {b : RTy} :
    ConfigTyping st b → st.isFinal ∨ ∃ st', Step st st' := by
  intro hc
  cases hc with
  | mk hle hact hstore hrt hstack =>
    rename_i e0 F0 S0 K0 ST0 bd0 a0 _hFresh _hLin
    cases e0 with
    | val v =>
        cases F0 with
        | nil => exact Or.inl trivial
        | cons f F' =>
            cases f with
            | letCont e2 => exact Or.inr ⟨_, Step.letBind⟩
            | letMark i => exact Or.inr ⟨_, Step.letExit⟩
            | prompt p => exact Or.inr ⟨_, Step.promptReturn⟩
    | app v1 v2 =>
        cases hrt with
        | rApp hfun _ =>
            obtain ⟨body, rfl⟩ := rtyping_empty_lam hfun
            exact Or.inr ⟨_, Step.appBeta⟩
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
    | fix v => cases hrt
    | absurd v =>
        cases hrt with
        | rAbsurd hv _ => exact (rtyping_empty_bot hv).elim
    | borReg x e =>
        cases hrt with
        | rBorReg hx _ _ => exact absurd hx rctx_empty_ne
    | refNew v => cases hrt
    | get v =>
        cases hrt with
        | rGet hv =>
            obtain ⟨l, rfl⟩ := rtyping_empty_loc hv
            cases hlk : storeLookup S0 l with
            | ok w => exact Or.inr ⟨_, Step.getOk hlk⟩
            | freed => exact Or.inr ⟨_, Step.getDangled (Or.inl hlk)⟩
            | oob => exact Or.inr ⟨_, Step.getDangled (Or.inr hlk)⟩
    | replace v1 v2 =>
        cases hrt with
        | rReplace hv1 _ =>
            obtain ⟨l, rfl⟩ := rtyping_empty_loc hv1
            cases hlk : storeLookup S0 l with
            | ok w => exact Or.inr ⟨_, Step.replaceOk hlk⟩
            | freed => exact Or.inr ⟨_, Step.replaceDangled (Or.inl hlk)⟩
            | oob => exact Or.inr ⟨_, Step.replaceDangled (Or.inr hlk)⟩
    | projRef fst v =>
        cases hrt with
        | rProjRefFst hv =>
            obtain ⟨l, cells, rfl, hlt, hst, hcell, _⟩ := rtyping_empty_loc_inv hv
            cases hlk : storeLookup S0 l with
            | ok w =>
                obtain ⟨w1, w2, hw⟩ := rtyping_empty_pair
                  (storeOk_lookup_typing hstore hst hcell w hlk)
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
            obtain ⟨l, cells, rfl, hlt, hst, hcell, _⟩ := rtyping_empty_loc_inv hv
            cases hlk : storeLookup S0 l with
            | ok w =>
                obtain ⟨w1, w2, hw⟩ := rtyping_empty_pair
                  (storeOk_lookup_typing hstore hst hcell w hlk)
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
        | rWithAlgAct hv _ _ =>
            have hag : vAlg = .algAct := rtyping_empty_algAct hv
            subst hag
            exact Or.inr ⟨_, Step.withAlgActEnter⟩
    | resume vK beta v =>
        cases hrt with
        | rResume hvK _ =>
            have hk := rtyping_empty_contD hvK
            subst hk
            exact Or.inr ⟨_, Step.resumeContD⟩
    | allocLin r =>
        -- Not typeable yet, so progress has nothing to do.
        cases hrt
    | consumeLin v =>
        cases hrt

/-! ## 8. Multi-step preservation and type safety -/

theorem stepStar_preservation {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → StepStar st st' → ConfigTyping st' b := by
  intro hc hstar
  suffices h : ∀ {a c : MachineState}, StepStar a c → ConfigTyping a b → ConfigTyping c b from
    h hstar hc
  intro a c hstar'
  induction hstar' with
  | refl => exact id
  | tail hstep _ ih => exact fun hc => ih (step_preservation hc hstep)

/-- A concrete linear (`l1`, unconsumed) store cell. -/
def linCellWitness : RCell := ⟨.unit, Modality.lin, false, false⟩

/-- The linear-leak trap is a **real** transition of the Layer 1 machine: exiting a
    region that still holds an undischarged linear cell traps with `.leaked`. -/
theorem leaked_step_witness :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [linCellWitness]] [])
      (.trapped .leaked) :=
  Step.letExitLeaked rfl (by decide)

/-- A well-typed configuration cannot hold an unconsumed linear cell, so the leak trap
    is unreachable from it. -/
theorem leaked_untypable {S : Store} [LinFresh S] {j : Nat} {cells : List RCell}
    (hj : S[j]? = some (.active cells)) : hasUnconsumedLinR cells = false :=
  linFresh_not_leak hj

/-- The single-shot re-entry trap is a **real** transition of the Layer 1 machine
    (the continuation table cell is available and already used), so
    `type_safety_no_trap` is not vacuous about it. -/
theorem reentered_step_witness :
    Step (.running (.resume (.contD 0) 0 (.unit : EVal 0)) [] [] [⟨true, []⟩])
      (.trapped .reentered) :=
  Step.resumeReentered ⟨⟨true, []⟩, rfl, rfl⟩

/-- A configuration holding a used continuation cell is *not* typable: the fresh-cell
    invariant of `ConfigTyping` rules out the re-entry trap. -/
theorem reentered_untypable_aux {K : List ContCell} (k : ContId) {cell : ContCell}
    (hk : K[k]? = some cell) (hused : cell.used = true) : ¬ FreshK K := by
  intro h
  have := h.fresh k cell hk
  rw [hused] at this
  cases this

theorem type_safety_no_trap {st st' : MachineState} {b : RTy} :
    ConfigTyping st b → StepStar st st' → ¬ st'.isTrapped := by
  intro hc hstar htrap
  have hpres := stepStar_preservation hc hstar
  cases hpres with
  | mk _ _ _ _ _ => simp [MachineState.isTrapped] at htrap

end Irinquia.Proofs
