import Semantics
import Proofs.Modality
import Proofs.Region
import Proofs.Types
import Proofs.Usage

namespace Irinquia.Proofs

theorem erasure_endReg {tv d n : Nat} (k : Fin d) (e : Expr tv d n) :
    erase (.endReg k e) = erase e := rfl

theorem erasure_reborrow {tv d n : Nat} (r : Reg d) (m : Modality) (v : Val tv d n) :
    erase (.reborrow r m v) = .val (erase v) := rfl

theorem erasure_reborrowNested {tv d n : Nat} (r : Reg d) (m : Modality) (v : Val tv d n) :
    erase (.reborrowNested r m v) = .val (erase v) := rfl

/-- Erased term is a heap-location literal. -/
private def isLoc : {s : TermSort} → {n : Nat} → ETerm s n → Bool
  | _, _, .loc _ => true
  | _, _, _ => false

/-- Erased term is a continuation handle literal. -/
private def isContD : {s : TermSort} → {n : Nat} → ETerm s n → Bool
  | _, _, .contD _ => true
  | _, _, _ => false

/-- Erased term is a *stale runtime access*: a store access to a location literal, a linear
    operation, or a resumption of a continuation handle literal (which names no cell). -/
private def staleAccess : {s : TermSort} → {n : Nat} → ETerm s n → Bool
  | _, _, .get v => isLoc v
  | _, _, .replace v _ => isLoc v
  | _, _, .allocLin _ => true
  | _, _, .consumeLin _ => true
  | _, _, .resume vK _ _ => isContD vK
  | _, _, _ => false

/-- No erased **value** is a continuation handle literal: the source calculus has no continuation
    handle value, so `erase` can never produce `.contD k`. -/
theorem typing_erase_not_contD {tv d n : Nat} (v : Val tv d n) : isContD (erase v) = false := by
  cases v <;> simp [erase, isContD]

set_option linter.unusedSimpArgs false in
/-- No well-typed **value** erases to a heap location: `loc` has no typing rule in the
    source calculus, so a location literal never occurs in a well-typed program. -/
theorem typing_erase_not_loc {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
    {v : Val tv d n} {a : Ty tv d} {Ω : Usage d n} (h : Typing Δ Γ v a Ω) :
    isLoc (erase v) = false := by
  cases v with
  | loc r l => cases h
  | var x => simp [erase, isLoc]
  | unit => simp [erase, isLoc]
  | lam r m a e => simp [erase, isLoc]
  | pair v1 v2 => simp [erase, isLoc]
  | inl v => simp [erase, isLoc]
  | inr v => simp [erase, isLoc]
  | roll v => simp [erase, isLoc]
  | algPass r m sig aid => simp [erase, isLoc]
  | algAct r m g ret aid => simp [erase, isLoc]

set_option linter.unusedSimpArgs false in
/-- No well-typed term erases to a stale store access, again because `loc` is untypeable. -/
theorem typing_erase_not_stale {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Ω : Usage d n}
    (h : Typing Δ Γ t a Ω) : staleAccess (erase t) = false := by
  induction h with
  | vVar => simp [erase, staleAccess, isLoc]
  | vUnit => simp [erase, staleAccess, isLoc]
  | vPair => simp [erase, staleAccess, isLoc]
  | vInl => simp [erase, staleAccess, isLoc]
  | vInr => simp [erase, staleAccess, isLoc]
  | vLam => simp [erase, staleAccess, isLoc]
  | tEndReg _ _ ih => simpa [erase] using ih
  | tGet _ _ _ hv =>
      simp only [erase, staleAccess]
      exact typing_erase_not_loc hv
  | tReplace _ hv1 _ _ =>
      simp only [erase, staleAccess]
      exact typing_erase_not_loc hv1
  | tResume _ _ _ _ =>
      simp only [erase, staleAccess]
      exact typing_erase_not_contD _
  | _ => simp [erase, staleAccess, isLoc]

theorem no_dangled_on_well_typed {e : Expr 0 0 0} {a : Ty 0 0} {Ω : Usage 0 0} :
    Typing TyEnv.empty Ctx.empty e a Ω →
    ¬ Step (.running (erase e) [] [] []) (.trapped .dangled) := by
  intro ht hstep
  have hok := typing_erase_not_stale ht
  generalize he : erase e = ee at hstep
  cases hstep with
  | getDangled hlook => simp only [he, staleAccess, isLoc, reduceCtorEq] at hok
  | replaceDangled hlook => simp only [he, staleAccess, isLoc, reduceCtorEq] at hok
  | allocLinDangled hlook => simp [he, staleAccess] at hok
  | consumeLinDangled hlook => simp [he, staleAccess] at hok
  /- Re-entering a continuation handle literal cannot arise: `erase` never produces a `.contD`
     value, so the source of a `resumeDangled` step is not an erased source term. -/
  | resumeDangled _ => simp [he, staleAccess, isContD] at hok
  /- Allocation into a region the initial (empty) store has already freed cannot arise: the
     store starts empty, so no region is `freed`. -/
  | refNewDangled hlook => simp at hlook

end Irinquia.Proofs
