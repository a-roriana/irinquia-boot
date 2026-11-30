import BridgeSpec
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

/-- `t` is not the location-literal constructor (the source calculus has no location typing
    rule, so a `Typing` derivation can never own a `.loc` term; only the index-preserving
    subsumption rule `tSub` can wrap such a derivation, and peeling it exposes the absence of a
    base rule). -/
def notLocT {tv d n : Nat} : {s : TermSort} → Term s tv d n → Bool
  | _, .loc _ _ => true
  | _, _ => false

theorem noTyping_loc {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Γ_out : Ctx tv d n}
    (h : Typing Δ Γ t a Γ_out) : notLocT t = false := by
  induction h with
  | tSub _ _ ih => exact ih
  | _ => rfl

/-- The erased region index an allocation names, as a partial view of an erased term: `some r`
    for a `refNew r v` allocation, `none` for every other form. -/
private def refNewRegOf : {s : TermSort} → {n : Nat} → ETerm s n → Option Nat
  | _, _, .refNew r _ => some r
  | _, _, _ => none

set_option linter.unusedSimpArgs false in
/-- No well-typed **value** erases to a heap location: `loc` has no typing rule in the
    source calculus, so a location literal never occurs in a well-typed program. -/
theorem typing_erase_not_loc {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
    {v : Val tv d n} {a : Ty tv d} {Γ_out : Ctx tv d n} (h : Typing Δ Γ v a Γ_out) :
    isLoc (erase v) = false := by
  cases v with
  | loc r l => cases noTyping_loc h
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
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Γ_out : Ctx tv d n}
    (h : Typing Δ Γ t a Γ_out) : staleAccess (erase t) = false := by
  induction h with
  | vVar => simp [erase, staleAccess, isLoc]
  | vUnit => simp [erase, staleAccess, isLoc]
  | vPair => simp [erase, staleAccess, isLoc]
  | vInl => simp [erase, staleAccess, isLoc]
  | vInr => simp [erase, staleAccess, isLoc]
  | vLam => simp [erase, staleAccess, isLoc]
  | tEndReg _ _ ih => simpa [erase] using ih
  | tSub _ _ ih => exact ih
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

set_option linter.unusedSimpArgs false in
/-- An erased term at region depth `0` can only name region `0` when it is a `refNew`
    allocation: `Reg 0` contains only `topReg` (the `local` constructor would need an
    impossible `Fin 0` index) and `erase` renders `topReg` as `0`.  Proved by structural
    recursion on the source term, which inverts `erase` constructor by constructor; only
    `endReg` erases transparently, and it is discharged by the induction hypothesis. -/
theorem erase_refNew_regZero {tv d n : Nat} {s : TermSort} {t : Term s tv d n} :
    d = 0 → ∀ {r : Nat}, refNewRegOf (erase t) = some r → r = 0 := by
  induction t with
  | refNew r' v' =>
      rintro hd r he; subst hd
      simp only [erase, refNewRegOf] at he
      cases r' <;> simp at he <;> omega
  | endReg k body ih => rintro hd r he; exact ih hd (r := r) he
  | _ => rintro hd r he; simp [erase, refNewRegOf] at he

theorem no_dangled_on_well_typed {e : Expr 0 0 0} {a : Ty 0 0} {Γ_out : Ctx 0 0 0} :
    Typing TyEnv.empty Ctx.empty e a Γ_out →
    ¬ Step (.running (erase e) [] srcS []) (.trapped .dangled) := by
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
  /- Allocation into a region the initial store does not hold cannot arise: the erased region
     index of a well-typed source term is `0` (`erase_refNew_regZero`) and the single-root
     initial store `srcS` holds region `0` *active*. -/
  | refNewDangled hlook =>
      have hz := erase_refNew_regZero (t := e) (by rfl) (by rw [he]; rfl)
      rw [hz] at hlook
      simp [srcS] at hlook

end Irinquia.Proofs
