import Init.Omega
import Typing
import Usage
import Syntax
import Proofs.Modality
import Proofs.Usage
import Proofs.Types
import Proofs.Region

namespace Irinquia.Proofs

attribute [local semireducible] Ty.strengthen

/-! ## monotone region renamings -/

/-- A region renaming is *faithful* when it is injective and monotone. -/
structure RegRen {d d' : Nat} (ρ : Fin d → Fin d') : Prop where
  inj : ∀ i j : Fin d, ρ i = ρ j → i = j
  mono : ∀ i j : Fin d, i.val ≤ j.val → (ρ i).val ≤ (ρ j).val

theorem RegRen.strict {d d' : Nat} {ρ : Fin d → Fin d'} (h : RegRen ρ) :
    ∀ i j : Fin d, i.val < j.val → (ρ i).val < (ρ j).val := by
  intro i j hij
  have hle : (ρ i).val ≤ (ρ j).val := h.mono i j (Nat.le_of_lt hij)
  rcases Nat.lt_or_ge (ρ i).val (ρ j).val with hlt | hge
  · exact hlt
  · exfalso
    have h1 : ρ i = ρ j := Fin.ext (Nat.le_antisymm hle hge)
    have h2 : i = j := h.inj i j h1
    have h3 : i.val = j.val := by rw [h2]
    rw [h3] at hij
    exact Nat.lt_irrefl _ hij

theorem reg_le_ren {d d' : Nat} {ρ : Fin d → Fin d'} (h : RegRen ρ) {a b : Reg d}
    (hab : Reg.le a b = true) : Reg.le (a.ren ρ) (b.ren ρ) = true := by
  cases a <;> cases b <;>
    simp only [Reg.le, Reg.ren, decide_eq_true_eq, Bool.false_eq_true] at hab ⊢
  exact h.mono _ _ hab

theorem reg_survivesCut_ren {d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ) (r : Reg d)
    (k : Fin d) : Reg.survivesCut (ρ k) (r.ren ρ) = r.survivesCut k := by
  cases r with
  | «local» i =>
      simp only [Reg.survivesCut, Reg.ren, decide_eq_decide]
      constructor
      · intro hlt
        rcases Nat.lt_or_ge k.val i.val with h | h
        · exact h
        · exfalso
          have h2 := hρ.mono i k h
          omega
      · intro hlt
        exact hρ.strict k i hlt
  | topReg => rfl

theorem reg_strengthen_ren {d d' : Nat} (ρ : Fin d → Fin d') (r : Reg (d + 1)) (r' : Reg d)
    (h : r.strengthen = some r') : (r.ren (Reg.liftRen ρ)).strengthen = some (r'.ren ρ) := by
  cases r with
  | «local» i =>
      revert h
      refine Fin.cases ?_ ?_ i
      · intro h
        simp [Reg.strengthen] at h
      · intro j h
        have h2 : Reg.strengthen (Reg.local (Fin.succ j)) = some (Reg.local j) := rfl
        rw [h2] at h
        injection h with h'
        subst h'
        rfl
  | topReg =>
      simp only [Reg.strengthen, Option.some.injEq] at h
      subst h
      rfl

theorem reg_strengthen_ren_none {d d' : Nat} (ρ : Fin d → Fin d') (r : Reg (d + 1))
    (h : r.strengthen = none) : (r.ren (Reg.liftRen ρ)).strengthen = none := by
  cases r with
  | «local» i =>
      revert h
      refine Fin.cases ?_ ?_ i
      · intro _; rfl
      · intro j h
        have h2 : Reg.strengthen (Reg.local (Fin.succ j)) = some (Reg.local j) := rfl
        rw [h2] at h
        exact absurd h (by simp)
  | topReg => simp [Reg.strengthen] at h

/-! ## type-level commutation lemmas -/

theorem reg_ren_shift {d d' : Nat} (ρ : Fin d → Fin d') (r : Reg d) :
    (r.shift).ren (Reg.liftRen ρ) = (r.ren ρ).shift := by
  cases r <;> rfl

theorem loan_ren_shift {d d' : Nat} (ρ : Fin d → Fin d') (l : Loan d) :
    (l.shiftR).renR (Reg.liftRen ρ) = (l.renR ρ).shiftR := by
  cases l with
  | mk r k => simp [Loan.shiftR, Loan.renR, reg_ren_shift]

theorem ty_ren_shiftR {tv d d' : Nat} (ρ : Fin d → Fin d') (a : Ty tv d) :
    (a.shiftR).renR (Reg.liftRen ρ) = (a.renR ρ).shiftR := by
  induction a <;> simp_all [Ty.shiftR, Ty.renR, reg_ren_shift]

set_option linter.unusedSimpArgs false in
theorem tyMod_renR {tv d d' : Nat} (Δ : TyEnv tv) (ρ : Fin d → Fin d') (a : Ty tv d) :
    tyMod Δ (a.renR ρ) = tyMod Δ a := by
  induction a with
  | var i => simp [Ty.renR, tyMod]
  | unit => simp [Ty.renR, tyMod]
  | bot => simp [Ty.renR, tyMod]
  | prod a b iha ihb => simp [Ty.renR, tyMod, iha, ihb]
  | sum a b iha ihb => simp [Ty.renR, tyMod, iha, ihb]
  | mu body ih => simpa [Ty.renR, tyMod] using ih (ρ := ρ) (Δ := Δ.extendTy .type)
  | arrow r m a b iha ihb => simp [Ty.renR, tyMod, iha, ihb]
  | forallTy k body ih => simpa [Ty.renR, tyMod] using ih (ρ := ρ) (Δ := Δ.extendTy k)
  | forallReg r m bd body ih => simp [Ty.renR, tyMod, ih]
  | forallMod m1 m2 body ih => simp [Ty.renR, tyMod, ih]
  | forallSig s body ih => simp [Ty.renR, tyMod, ih]
  | algPass r m s aid => simp [Ty.renR, tyMod]
  | algAct r m g ret aid ih => simp [Ty.renR, tyMod, ih]
  | dyn s body ih => simp [Ty.renR, tyMod, ih]
  | ref r m a ih => simp [Ty.renR, tyMod, ih]
  | contP r m g q => simp [Ty.renR, tyMod]
  | contD r m g q b ih => simp [Ty.renR, tyMod, ih]

theorem kinding_renR {tv d d' : Nat} {Δ : TyEnv tv} {a : Ty tv d} {κ : Kind}
    (h : Kinding Δ a κ) (ρ : Fin d → Fin d') : Kinding Δ (a.renR ρ) κ := by
  induction h with
  | sub _ ih => exact Kinding.sub (ih (ρ := ρ))
  | var => exact Kinding.var
  | unit => exact Kinding.unit
  | bot => exact Kinding.bot
  | prod _ _ ih1 ih2 => exact Kinding.prod (ih1 (ρ := ρ)) (ih2 (ρ := ρ))
  | sum _ _ ih1 ih2 => exact Kinding.sum (ih1 (ρ := ρ)) (ih2 (ρ := ρ))
  | mu _ ih => exact Kinding.mu (by simpa [Ty.renR] using ih (ρ := ρ))
  | arrow _ _ ih1 ih2 => exact Kinding.arrow (ih1 (ρ := ρ)) (ih2 (ρ := ρ))
  | forallTy _ ih => exact Kinding.forallTy (by simpa [Ty.renR] using ih (ρ := ρ))
  | forallReg _ ih => exact Kinding.forallReg (ih (ρ := ρ))
  | forallMod _ ih => exact Kinding.forallMod (ih (ρ := ρ))
  | forallSig _ ih => exact Kinding.forallSig (ih (ρ := ρ))
  | algPass => exact Kinding.algPass
  | algAct _ ih => exact Kinding.algAct (ih (ρ := ρ))
  | dyn _ ih => exact Kinding.dyn (ih (ρ := ρ))
  | ref _ ih => exact Kinding.ref (ih (ρ := ρ))
  | contP => exact Kinding.contP
  | contD _ ih => exact Kinding.contD (ih (ρ := ρ))

theorem ty_wfAt_ren {tv d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    (bd : Reg d) (a : Ty tv d) (h : a.wfAt bd = true) :
    (a.renR ρ).wfAt (bd.ren ρ) = true := by
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true, Ty.renR] at h ⊢
      exact ⟨iha hρ bd h.1, ihb hρ bd h.2⟩
  | sum a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true, Ty.renR] at h ⊢
      exact ⟨iha hρ bd h.1, ihb hρ bd h.2⟩
  | mu body ih => simpa [Ty.wfAt, Ty.renR] using ih hρ bd h
  | arrow r m a b iha ihb =>
      simp only [Ty.wfAt, Bool.and_eq_true, Reg.wfAt, Ty.renR] at h ⊢
      exact ⟨⟨reg_le_ren hρ h.1.1, iha hρ bd h.1.2⟩, ihb hρ bd h.2⟩
  | forallTy k body ih => simpa [Ty.wfAt, Ty.renR] using ih hρ bd h
  | forallReg r m bd' body ih =>
      simp only [Ty.wfAt, Bool.and_eq_true, Reg.wfAt, Ty.renR] at h ⊢
      exact ⟨⟨reg_le_ren hρ h.1.1, reg_le_ren hρ h.1.2⟩, ih hρ bd h.2⟩
  | forallMod m1 m2 body ih => simpa [Ty.wfAt, Ty.renR] using ih hρ bd h
  | forallSig s body ih => simpa [Ty.wfAt, Ty.renR] using ih hρ bd h
  | algPass r m s aid => simpa [Ty.wfAt, Reg.wfAt, Ty.renR] using reg_le_ren hρ h
  | algAct r m g ret aid ih =>
      simp only [Ty.wfAt, Bool.and_eq_true, Reg.wfAt, Ty.renR] at h ⊢
      exact ⟨reg_le_ren hρ h.1, ih hρ bd h.2⟩
  | dyn s body ih => simpa [Ty.wfAt, Ty.renR] using ih hρ bd h
  | ref r m a ih =>
      simp only [Ty.wfAt, Bool.and_eq_true, Reg.wfAt, Ty.renR] at h ⊢
      exact ⟨reg_le_ren hρ h.1, ih hρ bd h.2⟩
  | contP r m g q => simpa [Ty.wfAt, Reg.wfAt, Ty.renR] using reg_le_ren hρ h
  | contD r m g q b ih =>
      simp only [Ty.wfAt, Bool.and_eq_true, Reg.wfAt, Ty.renR] at h ⊢
      exact ⟨reg_le_ren hρ h.1, ih hρ bd h.2⟩

theorem ty_survivesCut_ren {tv d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    (a : Ty tv d) (k : Fin d) :
    (a.renR ρ).survivesCut (ρ k) = a.survivesCut k := by
  induction a with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb => simp [Ty.survivesCut, Ty.renR, iha hρ k, ihb hρ k]
  | sum a b iha ihb => simp [Ty.survivesCut, Ty.renR, iha hρ k, ihb hρ k]
  | mu body ih => simpa [Ty.survivesCut, Ty.renR] using ih hρ k
  | arrow r m a b iha ihb =>
      simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ, iha hρ k, ihb hρ k]
  | forallTy k' body ih => simpa [Ty.survivesCut, Ty.renR] using ih hρ k
  | forallReg r m bd body ih =>
      simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ, ih hρ k]
  | forallMod m1 m2 body ih => simpa [Ty.survivesCut, Ty.renR] using ih hρ k
  | forallSig s body ih => simpa [Ty.survivesCut, Ty.renR] using ih hρ k
  | algPass r m s aid => simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ]
  | algAct r m g ret aid ih =>
      simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ, ih hρ k]
  | dyn s body ih => simpa [Ty.survivesCut, Ty.renR] using ih hρ k
  | ref r m a ih => simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ, ih hρ k]
  | contP r m g q => simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ]
  | contD r m g q b ih => simp [Ty.survivesCut, Ty.renR, reg_survivesCut_ren hρ, ih hρ k]

theorem loan_survivesCut_ren {d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    (l : Loan d) (k : Fin d) :
    Loan.survivesCut (ρ k) (l.renR ρ) = Loan.survivesCut k l := by
  cases l with
  | mk r kd => exact reg_survivesCut_ren hρ r k


theorem reg_strengthen_ren_map {d d' : Nat} (ρ : Fin d → Fin d') (r : Reg (d+1)) :
    (r.ren (Reg.liftRen ρ)).strengthen = (r.strengthen).map (Reg.ren ρ) := by
  cases r with
  | «local» i =>
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
  | topReg => rfl

theorem ty_strengthen_renR_map {tv : Nat} (d d' : Nat) (ρ : Fin d → Fin d')
    (a : Ty tv (d+1)) :
    (a.renR (Reg.liftRen ρ)).strengthen = (a.strengthen).map (Ty.renR ρ) :=
  match a with
  | .var i => by simp [Ty.strengthen, Ty.renR]
  | .unit => by simp [Ty.strengthen, Ty.renR]
  | .bot => by simp [Ty.strengthen, Ty.renR]
  | .prod a b => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ a, ty_strengthen_renR_map d d' ρ b]
      cases a.strengthen <;> cases b.strengthen <;> rfl
  | .sum a b => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ a, ty_strengthen_renR_map d d' ρ b]
      cases a.strengthen <;> cases b.strengthen <;> rfl
  | .mu body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body]
      cases body.strengthen <;> rfl
  | .arrow r m a b => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ a, ty_strengthen_renR_map d d' ρ b,
        reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> cases a.strengthen <;> cases b.strengthen <;> rfl
  | .forallTy k body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body]
      cases body.strengthen <;> rfl
  | .forallReg r m bd body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body, reg_strengthen_ren_map ρ r,
        reg_strengthen_ren_map ρ bd]
      cases r.strengthen <;> cases bd.strengthen <;> cases body.strengthen <;> rfl
  | .forallMod m1 m2 body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body]
      cases body.strengthen <;> rfl
  | .forallSig s body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body]
      cases body.strengthen <;> rfl
  | .algPass r m s aid => by
      simp only [Ty.renR, Ty.strengthen]
      rw [reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> rfl
  | .algAct r m g ret aid => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ ret, reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> cases ret.strengthen <;> rfl
  | .dyn s body => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ body]
      cases body.strengthen <;> rfl
  | .ref r m a => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ a, reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> cases a.strengthen <;> rfl
  | .contP r m g q => by
      simp only [Ty.renR, Ty.strengthen]
      rw [reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> rfl
  | .contD r m g q b => by
      simp only [Ty.renR, Ty.strengthen]
      rw [ty_strengthen_renR_map d d' ρ b, reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> cases b.strengthen <;> rfl

theorem ty_strengthen_renR_some {tv d d' : Nat} (ρ : Fin d → Fin d')
    {a : Ty tv (d+1)} {b : Ty tv d} (h : a.strengthen = some b) :
    (a.renR (Reg.liftRen ρ)).strengthen = some (b.renR ρ) := by
  rw [ty_strengthen_renR_map, h]
  rfl

theorem ty_strengthen_renR_getD {tv d d' : Nat} (ρ : Fin d → Fin d') (a : Ty tv (d+1)) :
    (a.strengthen.getD .unit).renR ρ = (a.renR (Reg.liftRen ρ)).strengthen.getD .unit := by
  rw [ty_strengthen_renR_map]
  cases a.strengthen <;> rfl

theorem loan_strengthen_ren_map {d d' : Nat} (ρ : Fin d → Fin d') (l : Loan (d+1)) :
    (l.renR (Reg.liftRen ρ)).strengthen = (l.strengthen).map (Loan.renR ρ) := by
  cases l with
  | mk r k =>
      simp only [Loan.renR, Loan.strengthen]
      rw [reg_strengthen_ren_map ρ r]
      cases r.strengthen <;> rfl

theorem loans_strengthen_ren {d d' : Nat} (ρ : Fin d → Fin d') (ls : List (Loan (d+1))) :
    (ls.map (Loan.renR (Reg.liftRen ρ))).filterMap Loan.strengthen
      = (ls.filterMap Loan.strengthen).map (Loan.renR ρ) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, List.filterMap_cons]
      rw [loan_strengthen_ren_map, ih]
      cases l.strengthen <;> rfl


/-- The entry-level action of region renaming. -/
def entryRen {tv d d' : Nat} (ρ : Fin d → Fin d') (b : CtxEntry tv d) : CtxEntry tv d' :=
  ⟨b.ty.renR ρ, b.mod, b.loans.map (Loan.renR ρ)⟩

theorem ctx_renR_extend {tv d d' n : Nat} (ρ : Fin d → Fin d') (b : CtxEntry tv d)
    (Γ : Ctx tv d n) :
    Ctx.renR ρ (Ctx.extend b Γ) = Ctx.extend (entryRen ρ b) (Ctx.renR ρ Γ) := rfl

theorem ctx_get_renR {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n) (x : Fin n) :
    (Ctx.renR ρ Γ).get x = entryRen ρ (Γ.get x) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k => exact ih k

theorem ctx_renR_setMod {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n)
    (x : Fin n) (m : Modality) :
    Ctx.renR ρ (Ctx.setMod Γ x m) = Ctx.setMod (Ctx.renR ρ Γ) x m := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k =>
          rw [show Ctx.setMod (Ctx.extend b Γ) (Fin.succ k) m
                = Ctx.extend b (Ctx.setMod Γ k m) from rfl]
          rw [ctx_renR_extend, ctx_renR_extend, ih k]
          rfl

theorem ctx_renR_addLoan {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n)
    (x : Fin n) (l : Loan d) :
    Ctx.renR ρ (Ctx.addLoan Γ x l) = Ctx.addLoan (Ctx.renR ρ Γ) x (l.renR ρ) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k =>
          rw [show Ctx.addLoan (Ctx.extend b Γ) (Fin.succ k) l
                = Ctx.extend b (Ctx.addLoan Γ k l) from rfl]
          rw [ctx_renR_extend, ctx_renR_extend, ih k]
          rfl

theorem loan_list_ren_shift {d d' : Nat} (ρ : Fin d → Fin d') (ls : List (Loan d)) :
    (ls.map Loan.shiftR).map (Loan.renR (Reg.liftRen ρ)) = (ls.map (Loan.renR ρ)).map Loan.shiftR := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, ih,
                        loan_ren_shift]

theorem entry_ren_shiftR {tv d d' : Nat} (ρ : Fin d → Fin d') (b : CtxEntry tv d) :
    entryRen (Reg.liftRen ρ) ⟨b.ty.shiftR, b.mod, b.loans.map Loan.shiftR⟩
      = ⟨(b.ty.renR ρ).shiftR, b.mod, (b.loans.map (Loan.renR ρ)).map Loan.shiftR⟩ := by
  simp only [entryRen, ty_ren_shiftR, loan_list_ren_shift]

theorem ctx_renR_shiftR {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n) :
    Ctx.renR (Reg.liftRen ρ) (Ctx.shiftR Γ) = Ctx.shiftR (Ctx.renR ρ Γ) := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih =>
      rw [show Ctx.shiftR (Ctx.extend b Γ)
            = Ctx.extend ⟨b.ty.shiftR, b.mod, b.loans.map Loan.shiftR⟩ (Ctx.shiftR Γ) from rfl]
      rw [ctx_renR_extend, ctx_renR_extend, entry_ren_shiftR, ih]
      rfl




set_option linter.unusedSimpArgs false in
theorem loan_list_ren_cut {d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ) (ls : List (Loan d))
    (k : Fin d) :
    (ls.filter (Loan.survivesCut k)).map (Loan.renR ρ)
      = (ls.map (Loan.renR ρ)).filter (Loan.survivesCut (ρ k)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      rw [List.filter_cons, List.map_cons, List.filter_cons, loan_survivesCut_ren hρ]
      by_cases h : Loan.survivesCut k l = true
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact congrArg _ ih
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Entry-level action of `end-reg_k`. -/
def entryCut {tv d : Nat} (k : Fin d) (b : CtxEntry tv d) : CtxEntry tv d :=
  if b.ty.survivesCut k then
    { ty := b.ty, mod := b.mod, loans := b.loans.filter (Loan.survivesCut k) }
  else { ty := b.ty, mod := ⟨b.mod.lower, .u0⟩, loans := [] }

set_option linter.unusedSimpArgs false in
theorem entryRen_entryCut {tv d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    (b : CtxEntry tv d) (k : Fin d) :
    entryRen ρ (entryCut k b) = entryCut (ρ k) (entryRen ρ b) := by
  simp only [entryCut, entryRen, ty_survivesCut_ren hρ]
  by_cases h : b.ty.survivesCut k = true
  · simp only [h, Bool.false_eq_true, ↓reduceIte, loan_list_ren_cut hρ]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_nil]

theorem ctx_renR_cut {tv d d' n : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    (Γ : Ctx tv d n) (k : Fin d) :
    Ctx.renR ρ (Ctx.cut k Γ) = Ctx.cut (ρ k) (Ctx.renR ρ Γ) := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih =>
      rw [show Ctx.cut k (Ctx.extend b Γ) = Ctx.extend (entryCut k b) (Ctx.cut k Γ) from rfl]
      rw [ctx_renR_extend, ctx_renR_extend]
      rw [show Ctx.cut (ρ k) (Ctx.extend (entryRen ρ b) (Ctx.renR ρ Γ))
            = Ctx.extend (entryCut (ρ k) (entryRen ρ b)) (Ctx.cut (ρ k) (Ctx.renR ρ Γ)) from rfl]
      rw [ih, entryRen_entryCut hρ]

/-- Entry-level action of `popLocal`. -/
def entryPop {tv d : Nat} (b : CtxEntry tv (d+1)) : CtxEntry tv d :=
  ⟨b.ty.strengthen.getD .unit, b.mod, b.loans.filterMap Loan.strengthen⟩

theorem entryRen_entryPop {tv d d' : Nat} (ρ : Fin d → Fin d') (b : CtxEntry tv (d+1)) :
    entryRen ρ (entryPop b) = entryPop (entryRen (Reg.liftRen ρ) b) := by
  simp only [entryPop, entryRen, ty_strengthen_renR_getD, loans_strengthen_ren]

theorem ctx_renR_popLocal {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv (d+1) n) :
    Ctx.renR ρ (Ctx.popLocal Γ) = Ctx.popLocal (Ctx.renR (Reg.liftRen ρ) Γ) := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih =>
      rw [show Ctx.popLocal (Ctx.extend b Γ)
            = Ctx.extend (entryPop b) (Ctx.popLocal Γ) from rfl]
      rw [ctx_renR_extend, ctx_renR_extend]
      rw [show Ctx.popLocal (Ctx.extend (entryRen (Reg.liftRen ρ) b)
              (Ctx.renR (Reg.liftRen ρ) Γ))
            = Ctx.extend (entryPop (entryRen (Reg.liftRen ρ) b))
                (Ctx.popLocal (Ctx.renR (Reg.liftRen ρ) Γ)) from rfl]
      rw [ih, entryRen_entryPop]

theorem canBorrow_entryRen {tv d d' : Nat} (ρ : Fin d → Fin d') (bk : BorrowKind)
    (b : CtxEntry tv d) :
    canBorrow bk (entryRen ρ b).mod (entryRen ρ b).loans = canBorrow bk b.mod b.loans := by
  simp only [entryRen, canBorrow, List.isEmpty_map, List.all_map]
  rfl


theorem ty_renR_get {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n) (x : Fin n) :
    ((Ctx.renR ρ Γ).get x).ty = (Γ.get x).ty.renR ρ := by
  rw [ctx_get_renR]
  rfl

theorem ty_renR_get' {tv d d' n : Nat} (ρ : Fin d → Fin d') (Γ : Ctx tv d n) (x : Fin n) :
    (Γ.get x).ty.renR ρ = ((Ctx.renR ρ Γ).get x).ty := (ty_renR_get ρ Γ x).symm

theorem reg_shift_ren_comp {d d' : Nat} (ρ : Fin d → Fin d') (r : Reg d) :
    (r.ren ρ).shift = r.ren (fun i => (ρ i).succ) := by
  cases r <;> rfl

theorem reg_ren_shift_comp {d d' : Nat} (ρ : Fin (d+1) → Fin d') (r : Reg d) :
    (r.shift).ren ρ = r.ren (fun i => ρ i.succ) := by
  cases r <;> rfl

set_option linter.unusedSimpArgs false in
theorem ty_shiftR_renR {tv d d' : Nat} (ρ : Fin d → Fin d') (a : Ty tv d) :
    (a.renR ρ).shiftR = a.renR (fun i => (ρ i).succ) := by
  induction a <;> simp_all [Ty.renR, Ty.shiftR, reg_shift_ren_comp]

set_option linter.unusedSimpArgs false in
theorem ty_renR_shiftR_comp {tv d d' : Nat} (ρ : Fin (d+1) → Fin d') (a : Ty tv d) :
    (a.shiftR).renR ρ = a.renR (fun i => ρ i.succ) := by
  induction a <;> simp_all [Ty.renR, Ty.shiftR, reg_ren_shift_comp]

theorem reg_ren_zero (r : Reg 0) (ρ : Fin 0 → Fin 0) : r.ren ρ = r := by
  cases r with
  | «local» i => exact absurd i.isLt (Nat.not_lt_zero _)
  | topReg => rfl

theorem ty_renR_zero_self {tv : Nat} (X : Ty tv 0) (ρ : Fin 0 → Fin 0) :
    X.renR ρ = X :=
  match X with
  | .var i => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.renR, ty_renR_zero_self a ρ, ty_renR_zero_self b ρ]
  | .sum a b => by simp [Ty.renR, ty_renR_zero_self a ρ, ty_renR_zero_self b ρ]
  | .mu body => by simp [Ty.renR, ty_renR_zero_self body ρ]
  | .arrow r m a b =>
      by simp [Ty.renR, reg_ren_zero, ty_renR_zero_self a ρ, ty_renR_zero_self b ρ]
  | .forallTy k body => by simp [Ty.renR, ty_renR_zero_self body ρ]
  | .forallReg r m bd body =>
      by simp [Ty.renR, reg_ren_zero, ty_renR_zero_self body ρ]
  | .forallMod m1 m2 body => by simp [Ty.renR, ty_renR_zero_self body ρ]
  | .forallSig s body => by simp [Ty.renR, ty_renR_zero_self body ρ]
  | .algPass r m s aid => by simp [Ty.renR, reg_ren_zero]
  | .algAct r m g ret aid =>
      by simp [Ty.renR, reg_ren_zero, ty_renR_zero_self ret ρ]
  | .dyn s body => by simp [Ty.renR, ty_renR_zero_self body ρ]
  | .ref r m a => by simp [Ty.renR, reg_ren_zero, ty_renR_zero_self a ρ]
  | .contP r m g q => by simp [Ty.renR, reg_ren_zero]
  | .contD r m g q b => by simp [Ty.renR, reg_ren_zero, ty_renR_zero_self b ρ]

theorem ty_renR_liftClosedTV {tv : Nat} (p : Ty 0 0) :
    ∀ (d' : Nat) (ρ : Fin 0 → Fin d'),
      (Ty.liftClosedTV tv p).renR ρ = Ty.liftClosed tv d' p
  | 0, ρ => ty_renR_zero_self (Ty.liftClosedTV tv p) ρ
  | k + 1, ρ => by
      have hfin : (fun i : Fin 0 => ((Fin.elim0 i : Fin k)).succ) = ρ := by
        funext i; exact Fin.elim0 i
      rw [← hfin, ← ty_shiftR_renR (fun i : Fin 0 => (Fin.elim0 i : Fin k))
        (Ty.liftClosedTV tv p)]
      rw [ty_renR_liftClosedTV p k (fun i : Fin 0 => Fin.elim0 i)]
      rfl

theorem ty_renR_liftClosed {tv : Nat} (p : Ty 0 0) :
    ∀ (d : Nat) (d' : Nat) (ρ : Fin d → Fin d'),
      (Ty.liftClosed tv d p).renR ρ = Ty.liftClosed tv d' p
  | 0, d', ρ => ty_renR_liftClosedTV p d' ρ
  | d + 1, d', ρ => by
      rw [show Ty.liftClosed tv (d+1) p = (Ty.liftClosed tv d p).shiftR from rfl]
      rw [ty_renR_shiftR_comp (ρ := ρ) (a := Ty.liftClosed tv d p)]
      exact ty_renR_liftClosed p d d' (fun i => ρ i.succ)


theorem regRen_liftRen {d d' : Nat} {ρ : Fin d → Fin d'} (h : RegRen ρ) :
    RegRen (Reg.liftRen ρ) where
  inj := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [Reg.liftRen] at hij
            exact absurd hij.symm (Fin.succ_ne_zero _)
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            simp only [Reg.liftRen] at hij
            exact absurd hij (Fin.succ_ne_zero _)
        | succ j =>
            simp only [Reg.liftRen] at hij
            have hv : (ρ i).val = (ρ j).val := by
              have := congrArg Fin.val hij
              simp at this
              omega
            rw [h.inj i j (Fin.ext hv)]
  mono := by
    intro i j hij
    cases i using Fin.cases with
    | zero => simp [Reg.liftRen]
    | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j =>
            have hv : i.val ≤ j.val := Nat.le_of_succ_le_succ hij
            exact Nat.succ_le_succ (h.mono i j hv)

theorem tyMod_renR' {tv d d' : Nat} (Δ : TyEnv tv) (ρ : Fin d → Fin d') (a : Ty tv d) :
    tyMod Δ a = tyMod Δ (a.renR ρ) := (tyMod_renR Δ ρ a).symm

theorem ctxSameShape_ren {tv d d' n : Nat} (ρ : Fin d → Fin d') {Γ1 Γ2 : Ctx tv d n}
    (h : CtxSameShape Γ1 Γ2) : CtxSameShape (Ctx.renR ρ Γ1) (Ctx.renR ρ Γ2) := by
  intro x
  rw [ctx_get_renR, ctx_get_renR, entryRen, entryRen]
  obtain ⟨h1, h2⟩ := h x
  exact ⟨by rw [h1], by rw [h2]⟩

theorem ctxLe_ren {tv d d' n : Nat} (ρ : Fin d → Fin d') {Γ1 Γ2 : Ctx tv d n}
    (h : CtxLe Γ1 Γ2) : CtxLe (Ctx.renR ρ Γ1) (Ctx.renR ρ Γ2) := by
  intro x
  rw [ctx_get_renR, ctx_get_renR, entryRen, entryRen]
  obtain ⟨h1, h2, h3⟩ := h x
  exact ⟨by rw [h1], by rw [h2], h3⟩

set_option linter.unusedSimpArgs false in
theorem closureEntry_ren {tv d d' : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    {r : Reg d} {m : Modality} {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r m bIn bBodyIn bBodyOut bOut) :
    ClosureEntry (r.ren ρ) m (entryRen ρ bIn) (entryRen ρ bBodyIn) (entryRen ρ bBodyOut)
      (entryRen ρ bOut) := by
  obtain ⟨hty1, hty2, hty3, hl1, hl2, hl3, hdis, hcase⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [entryRen]
  · rw [hty1]
  · rw [hty2]
  · rw [hty3]
  · rw [hl1]
  · rw [hl2]
  · rw [hl3]
  · rw [hdis]
  · rcases hcase with ⟨hzero, hout⟩ | ⟨hwf, hmu, hmatch⟩
    · left
      exact ⟨by rw [hzero], by rw [hout]⟩
    · right
      refine ⟨?_, hmu, ?_⟩
      · simpa [entryRen] using ty_wfAt_ren hρ r bIn.ty hwf
      · revert hmatch
        obtain ⟨ml, mu⟩ := m
        obtain ⟨bl, bu⟩ := bIn.mod
        cases ml <;> cases mu <;> cases bl <;> cases bu <;>
          simp_all [entryRen, CtxEntry.mk.injEq]

theorem closureCtx_ren {tv d d' n : Nat} {ρ : Fin d → Fin d'} (hρ : RegRen ρ)
    {r : Reg d} {m : Modality} {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n}
    (h : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out) :
    ClosureCtx (r.ren ρ) m (Ctx.renR ρ Γ_in) (Ctx.renR ρ Γ_bodyIn) (Ctx.renR ρ Γ_bodyOut)
      (Ctx.renR ρ Γ_out) := by
  intro x
  rw [ctx_get_renR, ctx_get_renR, ctx_get_renR, ctx_get_renR]
  exact closureEntry_ren hρ (h x)


theorem ty_renR_shiftTV {tv d d' : Nat} (ρ : Fin d → Fin d') (a : Ty tv d) :
    (a.shiftTV).renR ρ = (a.renR ρ).shiftTV := by
  induction a <;> simp_all [Ty.shiftTV, Ty.renR]

/-- The type-variable lift used by `Ty.substTV` under its binders. -/
def liftSigma {tv tv' d : Nat} (σ : Fin tv' → Ty tv d) : Fin (tv'+1) → Ty (tv+1) d :=
  fun i => Fin.cases (.var 0) (fun j => (σ j).shiftTV) i

theorem liftSigma_pt {tv tv' d d' : Nat} (ρ : Fin d → Fin d') (σ : Fin tv' → Ty tv d)
    (i : Fin (tv'+1)) :
    (liftSigma σ i).renR ρ = liftSigma (fun j => (σ j).renR ρ) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [liftSigma, ty_renR_shiftTV]

theorem liftSigma_ren {tv tv' d d' : Nat} (ρ : Fin d → Fin d') (σ : Fin tv' → Ty tv d) :
    (fun i => (liftSigma σ i).renR ρ) = liftSigma (fun j => (σ j).renR ρ) :=
  funext fun i => liftSigma_pt ρ σ i

theorem ty_renR_substTV {tv tv' d d' : Nat} (ρ : Fin d → Fin d') (σ : Fin tv' → Ty tv d)
    (a : Ty tv' d) :
    (Ty.substTV σ a).renR ρ = Ty.substTV (fun i => (σ i).renR ρ) (a.renR ρ) := by
  induction a generalizing tv with
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb => simp [Ty.substTV, Ty.renR, iha, ihb]
  | sum a b iha ihb => simp [Ty.substTV, Ty.renR, iha, ihb]
  | mu body ih =>
      change (Ty.renR ρ (Ty.substTV (liftSigma σ) body)).mu
        = (Ty.substTV (liftSigma (fun j => (σ j).renR ρ)) (Ty.renR ρ body)).mu
      rw [ih (tv := tv + 1) (σ := liftSigma σ), liftSigma_ren ρ σ]
  | arrow r m a b iha ihb => simp [Ty.substTV, Ty.renR, iha, ihb]
  | forallTy k body ih =>
      change Ty.forallTy k (Ty.renR ρ (Ty.substTV (liftSigma σ) body))
        = Ty.forallTy k (Ty.substTV (liftSigma (fun j => (σ j).renR ρ)) (Ty.renR ρ body))
      rw [ih (tv := tv + 1) (σ := liftSigma σ), liftSigma_ren ρ σ]
  | forallReg r m bd body ih => simp [Ty.substTV, Ty.renR, ih]
  | forallMod m1 m2 body ih => simp [Ty.substTV, Ty.renR, ih]
  | forallSig s body ih => simp [Ty.substTV, Ty.renR, ih]
  | algPass r m s aid => rfl
  | algAct r m g ret aid ih => simp [Ty.substTV, Ty.renR, ih]
  | dyn s body ih => simp [Ty.substTV, Ty.renR, ih]
  | ref r m a ih => simp [Ty.substTV, Ty.renR, ih]
  | contP r m g q => rfl
  | contD r m g q b ih => simp [Ty.substTV, Ty.renR, ih]

theorem ty_renR_instTV {tv d d' : Nat} (ρ : Fin d → Fin d') (body : Ty (tv+1) d)
    (X : Ty tv d) :
    (Ty.instTV body X).renR ρ = Ty.instTV (body.renR ρ) (X.renR ρ) := by
  simp only [Ty.instTV]
  rw [ty_renR_substTV]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl


theorem typing_renReg {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (d' : Nat) (ρ : Fin d → Fin d'), RegRen ρ →
      Typing Δ (Ctx.renR ρ Γ_in) (renTermR ρ t) (a.renR ρ) (Ctx.renR ρ Γ_out) := by
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ x m'
      intro d' ρ hρ
      rw [ctx_renR_setMod, ty_renR_get']
      refine Typing.vVar (Γ := Ctx.renR ρ Γ) (x := x) (m' := m') ?_ ?_
      · rw [ctx_get_renR]; simp [entryRen, hl]
      · rw [ctx_get_renR]; simp [entryRen, hu]
  | vUnit => intro d' ρ hρ; exact Typing.vUnit
  | vPair h1 h2 ih1 ih2 => intro d' ρ hρ; exact Typing.vPair (ih1 d' ρ hρ) (ih2 d' ρ hρ)
  | vInl h hk ih => intro d' ρ hρ; exact Typing.vInl (ih d' ρ hρ) (kinding_renR hk ρ)
  | vInr h hk ih => intro d' ρ hρ; exact Typing.vInr (ih d' ρ hρ) (kinding_renR hk ρ)
  | vLam hk hcl hb hdis hwa hwb ih =>
      rename_i d n Γ_in Γ_bodyIn Γ_bodyOut Γ_out r m a b e m_arg_out
      intro d' ρ hρ
      have hb' := ih d' ρ hρ
      rw [ctx_renR_extend] at hb'
      simp only [entryRen, List.map_nil] at hb'
      rw [tyMod_renR' (ρ := ρ) (a := a)] at hb'
      exact Typing.vLam (Γ_in := Ctx.renR ρ Γ_in) (Γ_bodyIn := Ctx.renR ρ Γ_bodyIn)
        (Γ_bodyOut := Ctx.renR ρ Γ_bodyOut) (Γ_out := Ctx.renR ρ Γ_out)
        (r := r.ren ρ) (m := m) (a := a.renR ρ) (b := b.renR ρ) (m_arg_out := m_arg_out)
        (e := renTermR ρ e) (kinding_renR hk ρ) (closureCtx_ren hρ hcl) hb' hdis
        (ty_wfAt_ren hρ r a hwa) (ty_wfAt_ren hρ r b hwb)
  | tVal h ih => intro d' ρ hρ; exact Typing.tVal (ih d' ρ hρ)
  | tApp h1 h2 hle ih1 ih2 =>
      intro d' ρ hρ; exact Typing.tApp (ih1 d' ρ hρ) (ih2 d' ρ hρ) hle
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 e1 e2 a bBody b m_x_out ls_x_out
      intro d' ρ hρ
      rw [ctx_renR_popLocal]
      have hb := ih2 (d'+1) (Reg.liftRen ρ) (regRen_liftRen hρ)
      refine Typing.tLet (Γ0 := Ctx.renR ρ Γ0) (Γ1 := Ctx.renR ρ Γ1)
        (Γ2 := Ctx.renR (Reg.liftRen ρ) Γ2) (a := a.renR ρ)
        (bBody := bBody.renR (Reg.liftRen ρ)) (b := b.renR ρ) (m_x_out := m_x_out)
        (ls_x_out := ls_x_out.map (Loan.renR (Reg.liftRen ρ))) (e1 := renTermR ρ e1)
        (e2 := renTermR (Reg.liftRen ρ) e2) (ih1 d' ρ hρ) (kinding_renR hk ρ) ?_ hdis ?_ ?_
      · rw [ctx_renR_extend, ctx_renR_extend, ctx_renR_shiftR] at hb
        simp only [entryRen, List.map_nil] at hb
        rw [ty_ren_shiftR, tyMod_renR' (ρ := ρ) (a := a)] at hb
        exact hb
      · rw [loans_strengthen_ren, hls]; rfl
      · exact ty_strengthen_renR_some ρ hstr
  | tSplit h1 h2 hdis2 hdis1 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v a1 a2 b e m1_out m2_out
      intro d' ρ hρ
      have hb := ih2 d' ρ hρ
      rw [ctx_renR_extend, ctx_renR_extend] at hb
      simp only [entryRen, List.map_nil] at hb
      rw [tyMod_renR' (ρ := ρ) (a := a1), tyMod_renR' (ρ := ρ) (a := a2)] at hb
      exact Typing.tSplit (a1 := a1.renR ρ) (a2 := a2.renR ρ) (b := b.renR ρ)
        (m1_out := m1_out) (m2_out := m2_out) (ih1 d' ρ hρ) hb hdis2 hdis1
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      rename_i d n Γ0 Γ1 Γ_out v a1 a2 b e1 e2 m1_out m2_out
      intro d' ρ hρ
      have hb2 := ih2 d' ρ hρ
      have hb3 := ih3 d' ρ hρ
      rw [ctx_renR_extend] at hb2 hb3
      simp only [entryRen, List.map_nil] at hb2 hb3
      rw [tyMod_renR' (ρ := ρ) (a := a1)] at hb2
      rw [tyMod_renR' (ρ := ρ) (a := a2)] at hb3
      exact Typing.tCase (a1 := a1.renR ρ) (a2 := a2.renR ρ) (b := b.renR ρ)
        (m1_out := m1_out) (m2_out := m2_out) (ih1 d' ρ hρ) hb2 hb3 hdis1 hdis2
  | tFix h ih => intro d' ρ hρ; exact Typing.tFix (ih d' ρ hρ)
  | tAbsurd h hs hu ih =>
      intro d' ρ hρ
      refine Typing.tAbsurd (ih d' ρ hρ) (ctxSameShape_ren ρ hs) ?_
      intro z
      simp only [ctx_get_renR, entryRen]
      exact hu z
  | tBorrowLocal hcan hb hdis hls hstr ih =>
      rename_i d n Γ_in Γ_mid x bk e bBody b m_ref_out ls_ref_out
      intro d' ρ hρ
      rw [ctx_renR_popLocal]
      have hb' := ih (d'+1) (Reg.liftRen ρ) (regRen_liftRen hρ)
      have hcan' : canBorrow bk ((Ctx.renR ρ Γ_in).get x).mod
          ((Ctx.renR ρ Γ_in).get x).loans = true := by
        rw [ctx_get_renR, canBorrow_entryRen]
        exact hcan
      refine Typing.tBorrowLocal (Γ_in := Ctx.renR ρ Γ_in)
        (Γ_mid := Ctx.renR (Reg.liftRen ρ) Γ_mid) (x := x) (bk := bk)
        (bBody := bBody.renR (Reg.liftRen ρ)) (b := b.renR ρ) (m_ref_out := m_ref_out)
        (ls_ref_out := ls_ref_out.map (Loan.renR (Reg.liftRen ρ)))
        (e := renTermR (Reg.liftRen ρ) e) hcan' ?_ hdis ?_ ?_
      · rw [ctx_renR_extend, ctx_renR_extend, ctx_renR_addLoan, ctx_renR_shiftR] at hb'
        simp only [entryRen, List.map_nil, Ty.renR] at hb'
        rw [ty_ren_shiftR, ty_renR_get'] at hb'
        exact hb'
      · rw [loans_strengthen_ren, hls]; rfl
      · exact ty_strengthen_renR_some ρ hstr
  | tBorrowOuter hwf hcan hb hdis ih =>
      rename_i d n Γ_in Γ_out r x bk e b m_ref_out
      intro d' ρ hρ
      have hb' := ih d' ρ hρ
      rw [ctx_renR_extend, ctx_renR_extend, ctx_renR_addLoan] at hb'
      simp only [entryRen, List.map_nil, Ty.renR] at hb'
      rw [ty_renR_get'] at hb'
      refine Typing.tBorrowOuter (Γ_in := Ctx.renR ρ Γ_in) (Γ_out := Ctx.renR ρ Γ_out)
        (r := ρ r) (x := x) (bk := bk) (b := b.renR ρ) (m_ref_out := m_ref_out)
        (e := renTermR ρ e) ?_ ?_ hb' hdis
      · have h := ty_wfAt_ren hρ (.local r) ((Γ_in.get x).ty) hwf
        rw [ty_renR_get'] at h
        simpa [Reg.ren] using h
      · rw [ctx_get_renR, canBorrow_entryRen]; exact hcan
  | tEndReg hsv hb ih =>
      rename_i d n Γ_in Γ_out k e b
      intro d' ρ hρ
      have hb' := ih d' ρ hρ
      rw [ctx_renR_cut hρ] at hb'
      refine Typing.tEndReg (k := ρ k) (b := b.renR ρ) ?_ hb'
      rw [ty_survivesCut_ren hρ]; exact hsv
  | tNew hlow hk hwa h ih =>
      rename_i d n Γ_in Γ_out r v a
      intro d' ρ hρ
      exact Typing.tNew (r := r.ren ρ) (a := a.renR ρ)
        (by rw [← tyMod_renR' (ρ := ρ) (a := a)]; exact hlow) (kinding_renR hk ρ)
        (ty_wfAt_ren hρ r a hwa) (ih d' ρ hρ)
  | tGet hle1 hle2 hk h ih =>
      rename_i d n Γ_in Γ_out r mRef v a
      intro d' ρ hρ
      exact Typing.tGet (r := r.ren ρ) (mRef := mRef) (a := a.renR ρ) hle1
        (by rw [← tyMod_renR' (ρ := ρ) (a := a)]; exact hle2)
        (kinding_renR hk ρ) (ih d' ρ hρ)
  | tReplace hk h1 h2 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r v1 v2 a
      intro d' ρ hρ
      exact Typing.tReplace (r := r.ren ρ) (a := a.renR ρ) (kinding_renR hk ρ)
        (ih1 d' ρ hρ) (ih2 d' ρ hρ)
  | tReborrow hle hsat hup hk h ih =>
      rename_i d n Γ_in Γ_out r r' m m' v a
      intro d' ρ hρ
      exact Typing.tReborrow (r := r.ren ρ) (r' := r'.ren ρ) (m := m) (m' := m')
        (a := a.renR ρ) (reg_le_ren hρ hle) hsat hup (kinding_renR hk ρ) (ih d' ρ hρ)
  | tReborrowNested hle1 hle2 hup1 hup2 hsat hk h ih =>
      rename_i d n Γ_in Γ_out r1 r2 r' m1 m2 m' v a
      intro d' ρ hρ
      exact Typing.tReborrowNested (r1 := r1.ren ρ) (r2 := r2.ren ρ) (r' := r'.ren ρ)
        (m1 := m1) (m2 := m2) (m' := m') (a := a.renR ρ)
        (reg_le_ren hρ hle1) (reg_le_ren hρ hle2) hup1 hup2 hsat (kinding_renR hk ρ)
        (ih d' ρ hρ)
  | tToDyn h ih => intro d' ρ hρ; exact Typing.tToDyn (ih d' ρ hρ)
  | tProjRefFst h ih => intro d' ρ hρ; exact Typing.tProjRefFst (ih d' ρ hρ)
  | tProjRefSnd h ih => intro d' ρ hρ; exact Typing.tProjRefSnd (ih d' ρ hρ)
  | tSplitRef h1 h2 hdis2 hdis1 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r m v a1 a2 b e m1_out m2_out
      intro d' ρ hρ
      have hb := ih2 d' ρ hρ
      rw [ctx_renR_extend, ctx_renR_extend] at hb
      simp only [entryRen, List.map_nil] at hb
      exact Typing.tSplitRef (r := r.ren ρ) (m := m) (a1 := a1.renR ρ) (a2 := a2.renR ρ)
        (b := b.renR ρ) (m1_out := m1_out) (m2_out := m2_out) (ih1 d' ρ hρ) hb hdis2 hdis1
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      rename_i d n Γ0 Γ1 Γ_out r m v a1 a2 b e1 e2 m1_out m2_out
      intro d' ρ hρ
      have hb2 := ih2 d' ρ hρ
      have hb3 := ih3 d' ρ hρ
      rw [ctx_renR_extend] at hb2 hb3
      simp only [entryRen, List.map_nil] at hb2 hb3
      exact Typing.tCaseRef (r := r.ren ρ) (m := m) (a1 := a1.renR ρ) (a2 := a2.renR ρ)
        (b := b.renR ρ) (m1_out := m1_out) (m2_out := m2_out) (ih1 d' ρ hρ) hb2 hb3 hdis1 hdis2
  | tWithAlgPass h1 h2 h3 h4 ih1 ih2 =>
      intro d' ρ hρ
      have hb := ih2 d' ρ hρ
      rw [ctx_renR_extend, ctx_renR_extend] at hb
      simp only [entryRen, List.map_nil] at hb
      exact Typing.tWithAlgPass (ih1 d' ρ hρ) (reg_le_ren hρ h2) hb h4
  | tWithAlgAct hproto h1 hle hup h2 hdis hls hstr ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 g proto aid vAlg e bBody bRet m0_out ls0_out
      intro d' ρ hρ
      rw [ctx_renR_popLocal]
      have hb := ih2 (d'+1) (Reg.liftRen ρ) (regRen_liftRen hρ)
      refine Typing.tWithAlgAct (Γ0 := Ctx.renR ρ Γ0) (Γ1 := Ctx.renR ρ Γ1)
        (Γ2 := Ctx.renR (Reg.liftRen ρ) Γ2) (r := r.ren ρ) (rAlg := rAlg.ren ρ)
        (m0 := m0) (g := g) (proto := proto) (aid := aid)
        (vAlg := renTermR ρ vAlg) (e := renTermR (Reg.liftRen ρ) e)
        (bBody := bBody.renR (Reg.liftRen ρ)) (bRet := bRet.renR ρ)
        (m0_out := m0_out) (ls0_out := ls0_out.map (Loan.renR (Reg.liftRen ρ)))
        hproto (ih1 d' ρ hρ) (reg_le_ren hρ hle) hup ?_ hdis ?_ ?_
      · rw [ctx_renR_extend, ctx_renR_extend, ctx_renR_shiftR] at hb
        simp only [entryRen, List.map_nil] at hb
        exact hb
      · rw [loans_strengthen_ren, hls]; rfl
      · exact ty_strengthen_renR_some ρ hstr
  | vRoll h ih =>
      rename_i d n Γ_in Γ_out v body
      intro d' ρ hρ
      have hb := ih d' ρ hρ
      rw [ty_renR_instTV] at hb
      exact Typing.vRoll (body := body.renR ρ) (v := renTermR ρ v) hb
  | tUnroll h1 h2 hdis ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v body e b m_out
      intro d' ρ hρ
      have h2' := ih2 d' ρ hρ
      rw [ctx_renR_extend, ctx_renR_extend] at h2'
      simp only [entryRen, List.map_nil] at h2'
      rw [tyMod_renR' (ρ := ρ) (a := body.instTV (.mu body))] at h2'
      rw [ty_renR_instTV] at h2'
      exact Typing.tUnroll (body := body.renR ρ) (b := b.renR ρ) (m_out := m_out)
        (v := renTermR ρ v) (e := renTermR ρ e) (ih1 d' ρ hρ) h2' hdis
  | vAlgAct hk => intro d' ρ hρ; exact Typing.vAlgAct (kinding_renR hk ρ)
  | vAlgPass => intro d' ρ hρ; exact Typing.vAlgPass
  | tResume hproto hres hdelta hobl hup hK hV ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r g proto qD beta qP mK vK v bRet
      intro d' ρ hρ
      refine Typing.tResume (r := r.ren ρ) (g := g) (proto := proto) (qD := qD)
        (beta := beta) (qP := qP) (mK := mK) (bRet := bRet.renR ρ)
        (vK := renTermR ρ vK) (v := renTermR ρ v) hproto hres hdelta hobl hup
        (ih1 d' ρ hρ) ?_
      have h2 := ih2 d' ρ hρ
      rw [ty_renR_liftClosed] at h2
      exact h2
  | tSub h hle ih =>
      intro d' ρ hρ; exact Typing.tSub (ih d' ρ hρ) (ctxLe_ren ρ hle)


theorem reg_ren_succ {d : Nat} (r : Reg d) :
    Reg.ren (Fin.succ : Fin d → Fin (d+1)) r = r.shift := by
  cases r <;> rfl

theorem loan_renR_succ {d : Nat} (l : Loan d) :
    Loan.renR (Fin.succ : Fin d → Fin (d+1)) l = l.shiftR := by
  cases l with
  | mk r k => rw [Loan.renR, Loan.shiftR, reg_ren_succ]

theorem ty_renR_succ {tv d : Nat} (a : Ty tv d) :
    a.renR (Fin.succ : Fin d → Fin (d+1)) = a.shiftR := by
  induction a <;> simp_all [Ty.renR, Ty.shiftR, reg_ren_succ]

theorem ctx_renR_succ {tv d n : Nat} (Γ : Ctx tv d n) :
    Ctx.renR (Fin.succ : Fin d → Fin (d+1)) Γ = Γ.shiftR := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih =>
      rw [ctx_renR_extend,
        show Ctx.shiftR (Ctx.extend b Γ)
          = Ctx.extend ⟨b.ty.shiftR, b.mod, b.loans.map Loan.shiftR⟩ (Ctx.shiftR Γ) from rfl,
        ih]
      have hfun : (Loan.renR (Fin.succ : Fin d → Fin (d+1)))
          = (Loan.shiftR : Loan d → Loan (d+1)) := funext (fun l => loan_renR_succ l)
      simp only [entryRen, ty_renR_succ, hfun]

theorem regRen_succ (d : Nat) : RegRen (Fin.succ : Fin d → Fin (d+1)) where
  inj := by
    intro i j hij
    have hv : (Fin.succ i).val = (Fin.succ j).val := congrArg Fin.val hij
    simp at hv
    exact Fin.ext (by omega)
  mono := by
    intro i j hij
    exact Nat.succ_le_succ hij

/-- **Region weakening (`+1`).** -/
theorem typing_shiftReg {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    Typing Δ Γ_in.shiftR (shiftRTerm t) a.shiftR Γ_out.shiftR := by
  have h := typing_renReg ht (d+1) (Fin.succ : Fin d → Fin (d+1)) (regRen_succ d)
  rw [ctx_renR_succ, ty_renR_succ, ctx_renR_succ] at h
  exact h


/-- A computable partial inverse of a value-variable renaming. -/
def preimage? {n m : Nat} (ρ : Fin n → Fin m) (z : Fin m) : Option (Fin n) :=
  (List.finRange n).find? (fun x => decide (ρ x = z))

theorem preimage?_some_eq {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m} {x : Fin n}
    (h : preimage? ρ z = some x) : ρ x = z := by
  simp only [preimage?] at h
  have h2 : decide (ρ x = z) = true :=
    List.find?_some (p := fun y => decide (ρ y = z)) (a := x) (l := List.finRange n) h
  exact of_decide_eq_true h2

theorem preimage?_isSome {n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (x : Fin n) :
    preimage? ρ (ρ x) = some x := by
  cases h : preimage? ρ (ρ x) with
  | none =>
      exfalso
      simp only [preimage?] at h
      have h2 := (List.find?_eq_none.mp h) x (List.mem_finRange x)
      rw [decide_eq_true_eq] at h2
      exact h2 rfl
  | some y =>
      have hy : ρ y = ρ x := preimage?_some_eq h
      rw [hinj y x hy]

theorem preimage?_none {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m}
    (h : ∀ x : Fin n, ρ x ≠ z) : preimage? ρ z = none := by
  simp only [preimage?]
  rw [List.find?_eq_none]
  intro x _ hc
  rw [decide_eq_true_eq] at hc
  exact h x hc

/-- Build a context from an entry function. -/
def Ctx.ofFn {tv d : Nat} : (m : Nat) → (Fin m → CtxEntry tv d) → Ctx tv d m
  | 0, _ => .empty
  | k+1, f => .extend (f 0) (Ctx.ofFn k (fun i => f i.succ))

theorem Ctx.ofFn_get {tv d : Nat} : ∀ (m : Nat) (f : Fin m → CtxEntry tv d) (x : Fin m),
    (Ctx.ofFn m f).get x = f x := by
  intro m
  induction m with
  | zero => intro f x; exact Fin.elim0 x
  | succ k ih =>
      intro f x
      cases x using Fin.cases with
      | zero => rfl
      | succ j => exact ih (fun i => f i.succ) j

/-- The tail of a non-empty context. -/
def Ctx.tail {tv d : Nat} : (n : Nat) → Ctx tv d (n+1) → Ctx tv d n
  | _, .extend _ Γ => Γ

theorem Ctx.tail_get {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d (n+1)) (x : Fin n),
    (Ctx.tail n Γ).get x = Γ.get x.succ
  | _, .extend _ _, _ => rfl

theorem Ctx.extend_tail {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d (n+1)),
    Ctx.extend (Γ.get 0) (Ctx.tail n Γ) = Γ
  | _, .extend _ _ => rfl

/-- Transfer a context along a renaming: image entries go through `F`, off-image entries are `D`. -/
def Ctx.transfer {tv d n m : Nat} (ρ : Fin n → Fin m) (F : CtxEntry tv d → CtxEntry tv d)
    (D : Fin m → CtxEntry tv d) (Γ : Ctx tv d n) : Ctx tv d m :=
  Ctx.ofFn m (fun z => match preimage? ρ z with
    | some x => F (Γ.get x)
    | none => D z)

theorem Ctx.transfer_get_image {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (F : CtxEntry tv d → CtxEntry tv d)
    (D : Fin m → CtxEntry tv d) (Γ : Ctx tv d n) (x : Fin n) :
    (Ctx.transfer ρ F D Γ).get (ρ x) = F (Γ.get x) := by
  rw [Ctx.transfer, Ctx.ofFn_get, preimage?_isSome hinj]

theorem Ctx.transfer_get_off {tv d n m : Nat} {ρ : Fin n → Fin m}
    (F : CtxEntry tv d → CtxEntry tv d) (D : Fin m → CtxEntry tv d) (Γ : Ctx tv d n)
    {z : Fin m} (hz : ∀ x : Fin n, ρ x ≠ z) :
    (Ctx.transfer ρ F D Γ).get z = D z := by
  rw [Ctx.transfer, Ctx.ofFn_get, preimage?_none hz]



theorem ctx_setMod_get_self {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (m : Modality) :
    (Ctx.setMod Γ x m).get x = ⟨(Γ.get x).ty, m, (Γ.get x).loans⟩ := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k => exact ih k

theorem ctx_setMod_get_ne {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d n) {x y : Fin n},
    x ≠ y → ∀ m : Modality, (Ctx.setMod Γ x m).get y = Γ.get y
  | _, .empty, x, _, h, _ => Fin.elim0 x
  | _, .extend b Γ, x, y, h, m => by
      cases x using Fin.cases with
      | zero =>
          cases y using Fin.cases with
          | zero => exact absurd rfl h
          | succ j => rfl
      | succ k =>
          cases y using Fin.cases with
          | zero => rfl
          | succ j => exact ctx_setMod_get_ne _ Γ (fun hc => h (Fin.succ_inj.mpr hc)) m

theorem ctx_addLoan_get_self {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (l : Loan d) :
    (Ctx.addLoan Γ x l).get x
      = ⟨(Γ.get x).ty, (Γ.get x).mod, l :: (Γ.get x).loans⟩ := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k => exact ih k

theorem ctx_addLoan_get_ne {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d n) {x y : Fin n},
    x ≠ y → ∀ l : Loan d, (Ctx.addLoan Γ x l).get y = Γ.get y
  | _, .empty, x, _, h, _ => Fin.elim0 x
  | _, .extend b Γ, x, y, h, l => by
      cases x using Fin.cases with
      | zero =>
          cases y using Fin.cases with
          | zero => exact absurd rfl h
          | succ j => rfl
      | succ k =>
          cases y using Fin.cases with
          | zero => rfl
          | succ j => exact ctx_addLoan_get_ne _ Γ (fun hc => h (Fin.succ_inj.mpr hc)) l

theorem ctx_cut_get {tv d n : Nat} (Γ : Ctx tv d n) (k : Fin d) (x : Fin n) :
    (Ctx.cut k Γ).get x = entryCut k (Γ.get x) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ j => exact ih j

theorem ctx_popLocal_get {tv d n : Nat} (Γ : Ctx tv (d+1) n) (x : Fin n) :
    (Ctx.popLocal Γ).get x = entryPop (Γ.get x) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ j => exact ih j

/-- Entry-level action of the region shift. -/
def entryShiftR {tv d : Nat} (b : CtxEntry tv d) : CtxEntry tv (d+1) :=
  ⟨b.ty.shiftR, b.mod, b.loans.map Loan.shiftR⟩

theorem ctx_shiftR_get {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) :
    (Ctx.shiftR Γ).get x = entryShiftR (Γ.get x) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ j => exact ih j



structure CtxWk {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ' : Ctx tv d m) (Γ : Ctx tv d n)
    (R : Ctx tv d m) : Prop where
  img : ∀ x : Fin n, Γ'.get (ρ x) = Γ.get x
  offTy : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'.get z).ty = (R.get z).ty
  offLower : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'.get z).mod.lower = (R.get z).mod.lower
  offLoans : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'.get z).loans = []

theorem ctxWk_change_ref {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R R' : Ctx tv d m} (h : CtxWk ρ Γ' Γ R)
    (hR : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) →
      (R'.get z).ty = (R.get z).ty ∧ (R'.get z).mod.lower = (R.get z).mod.lower) :
    CtxWk ρ Γ' Γ R' :=
  ⟨h.img, fun z hz => (h.offTy z hz).trans (hR z hz).1.symm,
   fun z hz => (h.offLower z hz).trans (hR z hz).2.symm, h.offLoans⟩

theorem ctxWk_setMod {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R : Ctx tv d m} (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y)
    (h : CtxWk ρ Γ' Γ R) (x : Fin n) (md : Modality) :
    CtxWk ρ (Ctx.setMod Γ' (ρ x) md) (Ctx.setMod Γ x md) R := by
  have hne : ∀ y : Fin n, y ≠ x → ρ y ≠ ρ x := by
    intro y hy hc
    exact hy (hinj y x hc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · subst hy
      rw [ctx_setMod_get_self, ctx_setMod_get_self, h.img]
    · rw [ctx_setMod_get_ne _ Γ' (fun hc => hne y hy hc.symm) md, ctx_setMod_get_ne _ Γ (fun hc => hy hc.symm) md, h.img]
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_setMod_get_ne _ Γ' hzx.symm md]; exact h.offTy z hz
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_setMod_get_ne _ Γ' hzx.symm md]; exact h.offLower z hz
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_setMod_get_ne _ Γ' hzx.symm md]; exact h.offLoans z hz

theorem ctxWk_addLoan {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R : Ctx tv d m} (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y)
    (h : CtxWk ρ Γ' Γ R) (x : Fin n) (l : Loan d) :
    CtxWk ρ (Ctx.addLoan Γ' (ρ x) l) (Ctx.addLoan Γ x l) R := by
  have hne : ∀ y : Fin n, y ≠ x → ρ y ≠ ρ x := by
    intro y hy hc
    exact hy (hinj y x hc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · subst hy
      rw [ctx_addLoan_get_self, ctx_addLoan_get_self, h.img]
    · rw [ctx_addLoan_get_ne _ Γ' (fun hc => hne y hy hc.symm) l, ctx_addLoan_get_ne _ Γ (fun hc => hy hc.symm) l, h.img]
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_addLoan_get_ne _ Γ' hzx.symm l]; exact h.offTy z hz
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_addLoan_get_ne _ Γ' hzx.symm l]; exact h.offLower z hz
  · intro z hz
    have hzx : z ≠ ρ x := by
      intro hc
      exact hz x hc.symm
    rw [ctx_addLoan_get_ne _ Γ' hzx.symm l]; exact h.offLoans z hz

theorem entryCut_ty {tv d : Nat} (k : Fin d) (b : CtxEntry tv d) : (entryCut k b).ty = b.ty := by
  simp only [entryCut]
  by_cases h : b.ty.survivesCut k = true <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem entryCut_mod_lower {tv d : Nat} (k : Fin d) (b : CtxEntry tv d) :
    (entryCut k b).mod.lower = b.mod.lower := by
  simp only [entryCut]
  by_cases h : b.ty.survivesCut k = true <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem entryCut_loans_nil {tv d : Nat} (k : Fin d) (b : CtxEntry tv d)
    (h : b.loans = []) : (entryCut k b).loans = [] := by
  simp only [entryCut]
  by_cases hc : b.ty.survivesCut k = true
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, h, List.filter_nil]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem ctxWk_cut {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R : Ctx tv d m} (h : CtxWk ρ Γ' Γ R) (k : Fin d) :
    CtxWk ρ (Ctx.cut k Γ') (Ctx.cut k Γ) (Ctx.cut k R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [ctx_cut_get, ctx_cut_get, h.img]
  · intro z hz
    rw [ctx_cut_get, ctx_cut_get, entryCut_ty, entryCut_ty]
    exact h.offTy z hz
  · intro z hz
    rw [ctx_cut_get, ctx_cut_get, entryCut_mod_lower, entryCut_mod_lower]
    exact h.offLower z hz
  · intro z hz
    rw [ctx_cut_get]
    exact entryCut_loans_nil k _ (h.offLoans z hz)

theorem ctxWk_lift_extend {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R : Ctx tv d m} (h : CtxWk ρ Γ' Γ R) (b : CtxEntry tv d) :
    CtxWk (liftRen ρ) (Ctx.extend b Γ') (Ctx.extend b Γ) (Ctx.extend b R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    cases y using Fin.cases with
    | zero => rfl
    | succ k => exact h.img k
  · intro z hz
    cases z using Fin.cases with
    | zero =>
        exfalso
        exact hz 0 (by simp [liftRen])
    | succ j =>
        exact h.offTy j (fun x hc => hz x.succ (by simp [liftRen, hc]))
  · intro z hz
    cases z using Fin.cases with
    | zero =>
        exfalso
        exact hz 0 (by simp [liftRen])
    | succ j =>
        exact h.offLower j (fun x hc => hz x.succ (by simp [liftRen, hc]))
  · intro z hz
    cases z using Fin.cases with
    | zero =>
        exfalso
        exact hz 0 (by simp [liftRen])
    | succ j =>
        exact h.offLoans j (fun x hc => hz x.succ (by simp [liftRen, hc]))

theorem entryShiftR_ty {tv d : Nat} (b : CtxEntry tv d) :
    (entryShiftR b).ty = b.ty.shiftR := rfl

theorem entryShiftR_lower {tv d : Nat} (b : CtxEntry tv d) :
    (entryShiftR b).mod.lower = b.mod.lower := rfl

theorem entryShiftR_loans {tv d : Nat} (b : CtxEntry tv d) :
    (entryShiftR b).loans = b.loans.map Loan.shiftR := rfl

theorem ctxWk_lift_shiftR_extend {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ' : Ctx tv d m}
    {Γ : Ctx tv d n} {R : Ctx tv d m} (h : CtxWk ρ Γ' Γ R) (b : CtxEntry tv d) :
    CtxWk (liftRen ρ) (Ctx.extend (entryShiftR b) (Ctx.shiftR Γ'))
      (Ctx.extend (entryShiftR b) (Ctx.shiftR Γ)) (Ctx.extend (entryShiftR b) (Ctx.shiftR R)) := by
  have off : ∀ z : Fin (m+1), (∀ x : Fin (n+1), liftRen ρ x ≠ z) → ∃ j : Fin m, z = j.succ := by
    intro z hz
    cases z using Fin.cases with
    | zero => exact absurd (by simp [liftRen]) (hz 0)
    | succ j => exact ⟨j, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    cases y using Fin.cases with
    | zero => rfl
    | succ k =>
        show (Ctx.shiftR Γ').get (ρ k) = (Ctx.shiftR Γ).get k
        rw [ctx_shiftR_get Γ' (ρ k), ctx_shiftR_get Γ k, h.img]
  · intro z hz
    obtain ⟨j, rfl⟩ := off z hz
    have hzo : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by simp [liftRen, hc])
    show ((Ctx.shiftR Γ').get j).ty = ((Ctx.shiftR R).get j).ty
    rw [ctx_shiftR_get Γ' j, ctx_shiftR_get R j, entryShiftR_ty, entryShiftR_ty,
      h.offTy j hzo]
  · intro z hz
    obtain ⟨j, rfl⟩ := off z hz
    have hzo : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by simp [liftRen, hc])
    show ((Ctx.shiftR Γ').get j).mod.lower = ((Ctx.shiftR R).get j).mod.lower
    rw [ctx_shiftR_get Γ' j, ctx_shiftR_get R j, entryShiftR_lower, entryShiftR_lower,
      h.offLower j hzo]
  · intro z hz
    obtain ⟨j, rfl⟩ := off z hz
    have hzo : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by simp [liftRen, hc])
    show ((Ctx.shiftR Γ').get j).loans = []
    rw [ctx_shiftR_get Γ' j, entryShiftR_loans, h.offLoans j hzo]
    rfl

theorem ctxWk_transfer {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ : Ctx tv d n}
    {R : Ctx tv d m} (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y)
    (D : Fin m → CtxEntry tv d)
    (hDty : ∀ z, (∀ x : Fin n, ρ x ≠ z) → (D z).ty = (R.get z).ty)
    (hDlow : ∀ z, (∀ x : Fin n, ρ x ≠ z) → (D z).mod.lower = (R.get z).mod.lower)
    (hDloans : ∀ z, (∀ x : Fin n, ρ x ≠ z) → (D z).loans = []) :
    CtxWk ρ (Ctx.transfer ρ (fun b => b) D Γ) Γ R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [Ctx.transfer_get_image hinj]
  · intro z hz
    rw [Ctx.transfer_get_off _ _ _ hz]; exact hDty z hz
  · intro z hz
    rw [Ctx.transfer_get_off _ _ _ hz]; exact hDlow z hz
  · intro z hz
    rw [Ctx.transfer_get_off _ _ _ hz]; exact hDloans z hz

theorem closureEntry_mk_case1 {tv d : Nat} {r : Reg d} {m : Modality}
    (bIn bBodyIn bBodyOut bOut : CtxEntry tv d)
    (hty1 : bBodyIn.ty = bIn.ty) (hty2 : bBodyOut.ty = bIn.ty) (hty3 : bOut.ty = bIn.ty)
    (hl1 : bBodyIn.loans = bIn.loans) (hl2 : bBodyOut.loans = bIn.loans)
    (hl3 : bOut.loans = bIn.loans) (hdis : bBodyOut.mod.discharged = true)
    (hzero : bBodyIn.mod = Modality.zero) (hout : bOut.mod = bIn.mod) :
    ClosureEntry r m bIn bBodyIn bBodyOut bOut :=
  ⟨hty1, hty2, hty3, hl1, hl2, hl3, hdis, Or.inl ⟨hzero, hout⟩⟩

/-- Weakening a closure entry: only the dischargedness of the body output modality matters. -/
theorem closureEntry_weaken {tv d : Nat} {r : Reg d} {m : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r m bIn bBodyIn bBodyOut bOut) {bBodyOut' : CtxEntry tv d}
    (hty : bBodyOut'.ty = bBodyOut.ty) (hlo : bBodyOut'.loans = bBodyOut.loans)
    (hlow : bBodyOut'.mod.lower = bBodyOut.mod.lower) :
    ClosureEntry r m bIn bBodyIn bBodyOut' bOut := by
  obtain ⟨hty1, hty2, hty3, hl1, hl2, hl3, hdis, hcase⟩ := h
  refine ⟨hty1, ?_, hty3, hl1, ?_, hl3, ?_, hcase⟩
  · rw [hty, hty2]
  · rw [hlo]; exact hl2
  · simp only [Modality.discharged] at hdis ⊢
    rw [hlow]
    exact hdis


theorem ctxWk_self {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ'_in : Ctx tv d m}
    {Γ_in : Ctx tv d n}
    (hΓ : ∀ x : Fin n, Γ'_in.get (ρ x) = Γ_in.get x)
    (hloans : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'_in.get z).loans = []) :
    CtxWk ρ Γ'_in Γ_in Γ'_in :=
  ⟨hΓ, fun _ _ => rfl, fun _ _ => rfl, hloans⟩

theorem liftRen_inj {n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) :
    ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y := by
  intro x y h
  cases x using Fin.cases with
  | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ j =>
          simp only [liftRen, Fin.cases_zero, Fin.cases_succ] at h
          exact absurd h (Ne.symm (Fin.succ_ne_zero _))
  | succ i =>
      cases y using Fin.cases with
      | zero =>
          simp only [liftRen, Fin.cases_succ] at h
          exact absurd h (Fin.succ_ne_zero _)
      | succ j =>
          simp only [liftRen, Fin.cases_succ] at h
          exact congrArg Fin.succ (hinj i j (Fin.succ_inj.mp h))


theorem liftRen_zero {n m : Nat} (ρ : Fin n → Fin m) : liftRen ρ 0 = 0 := rfl

theorem liftRen_succ {n m : Nat} (ρ : Fin n → Fin m) (x : Fin n) :
    liftRen ρ x.succ = (ρ x).succ := rfl

theorem ctx_get_zero {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) :
    (Ctx.extend b Γ).get 0 = b := rfl

theorem ctx_get_succ {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) (x : Fin n) :
    (Ctx.extend b Γ).get x.succ = Γ.get x := rfl

theorem liftRen_off_succ {n m : Nat} {ρ : Fin n → Fin m}
    {z : Fin m} (hz : ∀ x : Fin n, ρ x ≠ z) :
    ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ := by
  intro y hy
  cases y using Fin.cases with
  | zero =>
      simp only [liftRen, Fin.cases_zero] at hy
      exact absurd hy (Ne.symm (Fin.succ_ne_zero _))
  | succ x =>
      simp only [liftRen, Fin.cases_succ] at hy
      exact hz x (Fin.succ_inj.mp hy)

/-- Weakened *body* input context of a closure: image entries are renamed; off-image entries
    are zeroed so that `ClosureEntry`'s dischargedness requirement holds off the image. -/
def ctxWkBody {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ'_in : Ctx tv d m)
    (Γ_bodyIn : Ctx tv d n) : Ctx tv d m :=
  Ctx.transfer ρ (fun b => b)
    (fun z => { ty := (Γ'_in.get z).ty, mod := Modality.zero, loans := (Γ'_in.get z).loans })
    Γ_bodyIn

theorem ctxWkBody_get_image {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (Γ'_in : Ctx tv d m)
    (Γ_bodyIn : Ctx tv d n) (x : Fin n) :
    (ctxWkBody ρ Γ'_in Γ_bodyIn).get (ρ x) = Γ_bodyIn.get x :=
  Ctx.transfer_get_image hinj ..

theorem ctxWkBody_get_off {tv d n m : Nat} {ρ : Fin n → Fin m} (Γ'_in : Ctx tv d m)
    (Γ_bodyIn : Ctx tv d n) {z : Fin m} (hz : ∀ x : Fin n, ρ x ≠ z) :
    (ctxWkBody ρ Γ'_in Γ_bodyIn).get z
      = { ty := (Γ'_in.get z).ty, mod := Modality.zero, loans := (Γ'_in.get z).loans } :=
  Ctx.transfer_get_off _ _ _ hz

/-- Weakened *output* context: image entries come from the original output, off-image entries
    are copied from the weakened input. -/
def ctxWkOut {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) : Ctx tv d m :=
  Ctx.transfer ρ (fun b => b) (fun z => Γ'_in.get z) Γ_out

theorem ctxWkOut_get_image {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) (x : Fin n) :
    (ctxWkOut ρ Γ'_in Γ_out).get (ρ x) = Γ_out.get x :=
  Ctx.transfer_get_image hinj ..

theorem ctxWkOut_get_off {tv d n m : Nat} {ρ : Fin n → Fin m} (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) {z : Fin m} (hz : ∀ x : Fin n, ρ x ≠ z) :
    (ctxWkOut ρ Γ'_in Γ_out).get z = Γ'_in.get z :=
  Ctx.transfer_get_off _ _ _ hz

theorem ctxWk_out {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ'_in : Ctx tv d m}
    {Γ_out : Ctx tv d n} (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y)
    (hloans : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'_in.get z).loans = []) :
    CtxWk ρ (ctxWkOut ρ Γ'_in Γ_out) Γ_out Γ'_in :=
  ctxWk_transfer hinj (fun z => Γ'_in.get z) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z hz => hloans z hz)

theorem liftRen2_off_succ {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m}
    (hz : ∀ x : Fin n, ρ x ≠ z) :
    ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ := by
  intro y hy
  cases y using Fin.cases with
  | zero =>
      simp only [liftRen_zero] at hy
      exact absurd hy (Ne.symm (Fin.succ_ne_zero _))
  | succ y0 =>
      cases y0 using Fin.cases with
      | zero =>
          simp only [liftRen_succ, liftRen_zero] at hy
          exact absurd (Fin.succ_inj.mp hy) (Ne.symm (Fin.succ_ne_zero _))
      | succ x =>
          simp only [liftRen_succ] at hy
          exact hz x (Fin.succ_inj.mp (Fin.succ_inj.mp hy))

/-- Weakened output used to unify two branch outputs: off-image entries keep the input's
    type and lower bound but drop the upper bound to `u0`, which `Modality.le` always
    accepts, so both branch outputs can be subsumed to it. -/
def ctxWkOutU0 {tv d n m : Nat} (ρ : Fin n → Fin m) (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) : Ctx tv d m :=
  Ctx.transfer ρ (fun b => b)
    (fun z => { ty := (Γ'_in.get z).ty, mod := ⟨(Γ'_in.get z).mod.lower, .u0⟩, loans := [] })
    Γ_out

theorem ctxWkOutU0_get_image {tv d n m : Nat} {ρ : Fin n → Fin m}
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) (x : Fin n) :
    (ctxWkOutU0 ρ Γ'_in Γ_out).get (ρ x) = Γ_out.get x :=
  Ctx.transfer_get_image hinj ..

theorem ctxWkOutU0_get_off {tv d n m : Nat} {ρ : Fin n → Fin m} (Γ'_in : Ctx tv d m)
    (Γ_out : Ctx tv d n) {z : Fin m} (hz : ∀ x : Fin n, ρ x ≠ z) :
    (ctxWkOutU0 ρ Γ'_in Γ_out).get z
      = { ty := (Γ'_in.get z).ty, mod := ⟨(Γ'_in.get z).mod.lower, .u0⟩, loans := [] } :=
  Ctx.transfer_get_off _ _ _ hz

theorem ctxWk_outU0 {tv d n m : Nat} {ρ : Fin n → Fin m} {Γ'_in : Ctx tv d m}
    {Γ_out : Ctx tv d n} (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y) :
    CtxWk ρ (ctxWkOutU0 ρ Γ'_in Γ_out) Γ_out Γ'_in :=
  ctxWk_transfer hinj
    (fun z => { ty := (Γ'_in.get z).ty, mod := ⟨(Γ'_in.get z).mod.lower, .u0⟩, loans := [] })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- A branch output and the unified `u0` output are related by `CtxLe` once their binder
    entries agree and the tail entries agree on type, loans and lower bound. -/
theorem ctxLe_extend_u0 {tv d m : Nat} {b b2 : CtxEntry tv d} {T U : Ctx tv d m}
    (hb : b2 = b)
    (hT : ∀ z : Fin m, (U.get z).ty = (T.get z).ty ∧
        (U.get z).loans = (T.get z).loans ∧
        Modality.le (T.get z).mod (U.get z).mod = true) :
    CtxLe (Ctx.extend b T) (Ctx.extend b2 U) := by
  intro x
  cases x using Fin.cases with
  | zero =>
      subst hb
      exact ⟨rfl, rfl, modality_le_refl _⟩
  | succ j => exact hT j

set_option linter.unusedVariables false in
/-- **Value-variable weakening.** A typing derivation transports along an injective renaming
    of its value variables: the renamed context agrees with the original on the image of the
    renaming, and off the image only the entry types and leftover lower bounds are preserved
    (with all off-image loans cleared). -/
theorem typing_weakening {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (m : Nat) (ρ : Fin n → Fin m) (Γ'_in : Ctx tv d m),
      (∀ x y : Fin n, ρ x = ρ y → x = y) →
      (∀ x : Fin n, Γ'_in.get (ρ x) = Γ_in.get x) →
      (∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'_in.get z).loans = []) →
      ∃ Γ'_out : Ctx tv d m,
        Typing Δ Γ'_in (renTerm ρ t) a Γ'_out ∧
        CtxWk ρ Γ'_out Γ_out Γ'_in := by
  induction ht with
  | vVar hl hu =>
      rename_i d' n' Γ' x' m''
      intro m ρ Γ'_in hinj hΓ hloans
      refine ⟨Ctx.setMod Γ'_in (ρ x') m'', ?_, ?_⟩
      · rw [← hΓ x']
        exact Typing.vVar (by rw [hΓ x']; exact hl) (by rw [hΓ x']; exact hu)
      · exact ctxWk_setMod hinj (ctxWk_self hΓ hloans) x' m''
  | vUnit =>
      intro m ρ Γ'_in _ hΓ hloans
      exact ⟨Γ'_in, Typing.vUnit, ctxWk_self hΓ hloans⟩
  | vPair _ _ =>
      rename_i IH1 IH2
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_2, ht2, wk2⟩ := IH2 m ρ Γ'_1 hinj wk1.img (fun z hz => wk1.offLoans z hz)
      exact ⟨Γ'_2, Typing.vPair ht1 ht2,
        ctxWk_change_ref wk2 (fun z hz => ⟨(wk1.offTy z hz).symm, (wk1.offLower z hz).symm⟩)⟩
  | vInl _ hk =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.vInl ht1 hk, wk1⟩
  | vInr _ hk =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.vInr ht1 hk, wk1⟩

  | vLam HK HCL REC HDIS HWA HWB =>
      rename_i IH
      rename_i d n Γ_in Γ_bodyIn Γ_bodyOut Γ_out r mC a b e m_arg_out
      intro mW ρ Γ'_in hinj hΓ hloans
      -- weakened body input (off-image entries zeroed)
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (ctxWkBody ρ Γ'_in Γ_bodyIn)).get
              (liftRen ρ y)
            = (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ Γ_bodyIn).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            rw [liftRen_succ, ctx_get_succ, ctx_get_succ,
              ctxWkBody_get_image hinj Γ'_in Γ_bodyIn x]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (ctxWkBody ρ Γ'_in Γ_bodyIn)).get
              z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            rw [ctx_get_succ, ctxWkBody_get_off Γ'_in Γ_bodyIn hj]
            exact hloans j hj
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (ctxWkBody ρ Γ'_in Γ_bodyIn))
        hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨a, m_arg_out, []⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
            exact h0
          rw [hhd] at htb
          let Γ'_out := ctxWkOut ρ Γ'_in Γ_out
          refine ⟨Γ'_out, ?_, ?_⟩
          · refine Typing.vLam HK ?_ htb HDIS HWA HWB
            intro x'
            by_cases himg : ∃ x : Fin n, ρ x = x'
            · obtain ⟨x, hx⟩ := himg
              subst hx
              rw [ctxWkBody_get_image hinj Γ'_in Γ_bodyIn, ctxWkOut_get_image hinj Γ'_in Γ_out]
              have h0 := wkb.img x.succ
              rw [liftRen_succ, ctx_get_succ, ctx_get_succ] at h0
              rw [h0, hΓ x]
              exact HCL x
            · refine closureEntry_mk_case1 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · rw [ctxWkBody_get_off Γ'_in Γ_bodyIn (fun x hc => himg ⟨x, hc⟩)]
              · have hoff : ∀ y : Fin (n + 1), liftRen ρ y ≠ x'.succ :=
                  liftRen_off_succ (fun x hc => himg ⟨x, hc⟩)
                have h := wkb.offTy x'.succ hoff
                rw [ctx_get_succ, ctx_get_succ] at h
                rw [ctxWkBody_get_off Γ'_in Γ_bodyIn (fun x hc => himg ⟨x, hc⟩)] at h
                exact h
              · rw [ctxWkOut_get_off Γ'_in Γ_out (fun x hc => himg ⟨x, hc⟩)]
              · rw [ctxWkBody_get_off Γ'_in Γ_bodyIn (fun x hc => himg ⟨x, hc⟩)]
              · have hoff : ∀ y : Fin (n + 1), liftRen ρ y ≠ x'.succ :=
                  liftRen_off_succ (fun x hc => himg ⟨x, hc⟩)
                have h := wkb.offLoans x'.succ hoff
                rw [ctx_get_succ] at h
                rw [h, hloans x' (fun x hc => himg ⟨x, hc⟩)]
              · rw [ctxWkOut_get_off Γ'_in Γ_out (fun x hc => himg ⟨x, hc⟩)]
              · have hoff : ∀ y : Fin (n + 1), liftRen ρ y ≠ x'.succ :=
                  liftRen_off_succ (fun x hc => himg ⟨x, hc⟩)
                have h := wkb.offLower x'.succ hoff
                rw [ctx_get_succ, ctx_get_succ] at h
                rw [ctxWkBody_get_off Γ'_in Γ_bodyIn (fun x hc => himg ⟨x, hc⟩)] at h
                simp only [Modality.discharged, h]
                rfl
              · rw [ctxWkBody_get_off Γ'_in Γ_bodyIn (fun x hc => himg ⟨x, hc⟩)]
              · rw [ctxWkOut_get_off Γ'_in Γ_out (fun x hc => himg ⟨x, hc⟩)]
          · exact ctxWk_out hinj hloans
  | tVal _ =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tVal ht1, wk1⟩
  | tApp R1 R2 HLE =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 v1 v2 r m a b
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_2, ht2, wk2⟩ := IH2 mW ρ Γ'_1 hinj wk1.img (fun z hz => wk1.offLoans z hz)
      exact ⟨Γ'_2, Typing.tApp ht1 ht2 HLE,
        ctxWk_change_ref wk2 (fun z hz => ⟨(wk1.offTy z hz).symm, (wk1.offLower z hz).symm⟩)⟩
  | tLet R1 HK R2 HDIS HLS HSTR =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 e1 e2 a bBody b m_x_out ls_x_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ'_1)).get (liftRen ρ y)
            = (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ1)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            rw [liftRen_succ, ctx_get_succ, ctx_get_succ, ctx_shiftR_get, ctx_shiftR_get,
              wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ'_1)).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            rw [ctx_get_succ, ctx_shiftR_get, entryShiftR, wk1.offLoans j hj]
            rfl
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ (Ctx.shiftR Γ'_1)) hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨a.shiftR, m_x_out, ls_x_out⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨Ctx.popLocal tl, ?_, ?_⟩
          · exact Typing.tLet ht1 HK htb HDIS HLS HSTR
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro x
              rw [ctx_popLocal_get, ctx_popLocal_get]
              have h := wkb.img x.succ
              rw [liftRen_succ, ctx_get_succ, ctx_get_succ] at h
              rw [h]
            · intro z hz
              have hz' : ∀ x : Fin (n + 1), liftRen ρ x ≠ z.succ :=
                liftRen_off_succ (fun x hc => hz x hc)
              rw [ctx_popLocal_get]
              simp only [entryPop]
              have h := wkb.offTy z.succ hz'
              rw [ctx_get_succ, ctx_get_succ] at h
              rw [h]
              simp only [ctx_shiftR_get, entryShiftR]
              rw [wk1.offTy z hz]
              rw [ty_strengthen_shiftR]
              rfl
            · intro z hz
              have hz' : ∀ x : Fin (n + 1), liftRen ρ x ≠ z.succ :=
                liftRen_off_succ (fun x hc => hz x hc)
              rw [ctx_popLocal_get]
              simp only [entryPop]
              have h := wkb.offLower z.succ hz'
              rw [ctx_get_succ, ctx_get_succ] at h
              rw [h]
              simp only [ctx_shiftR_get, entryShiftR]
              exact wk1.offLower z hz
            · intro z hz
              have hz' : ∀ x : Fin (n + 1), liftRen ρ x ≠ z.succ :=
                liftRen_off_succ (fun x hc => hz x hc)
              rw [ctx_popLocal_get]
              simp only [entryPop]
              have h := wkb.offLoans z.succ hz'
              rw [ctx_get_succ] at h
              rw [h]
              rfl
  | tSplit R1 R2 HDIS2 HDIS1 =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 v a1 a2 b e m1_out m2_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinj2 : ∀ x y : Fin (n + 2), liftRen (liftRen ρ) x = liftRen (liftRen ρ) y → x = y :=
        liftRen_inj (liftRen_inj hinj)
      have hΓb : ∀ y : Fin (n + 2),
          (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1)).get
              (liftRen (liftRen ρ) y)
            = (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ y0 =>
            cases y0 using Fin.cases with
            | zero =>
                simp only [liftRen_succ, liftRen_zero]
                rfl
            | succ x =>
                simp only [liftRen_succ, ctx_get_succ, wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 2),
          (∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z') →
            ((Ctx.extend ⟨a2, tyMod Δ a2, []⟩
              (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1)).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ z1 =>
            cases z1 using Fin.cases with
            | zero => exact absurd rfl (hz (Fin.succ (0 : Fin (n + 1))))
            | succ j =>
                have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc =>
                  hz (x.succ.succ) (by
                    simp only [liftRen_succ]
                    exact congrArg Fin.succ (congrArg Fin.succ hc))
                simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨Γ'_body, htb, wkb⟩ := IH2 (mW + 2) (liftRen (liftRen ρ))
        (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1))
        hinj2 hΓb hloansb
      cases Γ'_body with
      | extend hd rest =>
          cases rest with
          | extend hd2 tl =>
              have h0 := wkb.img 0
              rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
              have h1 := wkb.img ((0 : Fin (n + 1)).succ)
              rw [liftRen_succ, liftRen_zero, ctx_get_succ, ctx_get_zero, ctx_get_succ,
                ctx_get_zero] at h1
              rw [h0, h1] at htb wkb
              refine ⟨tl, ?_, ?_⟩
              · exact Typing.tSplit ht1 htb HDIS2 HDIS1
              · refine ⟨?_, ?_, ?_, ?_⟩
                · intro x
                  have h := wkb.img x.succ.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  exact h
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offTy z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h, wk1.offTy z hz]
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offLower z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h]
                  exact wk1.offLower z hz
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offLoans z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h]
  | tCase R1 R2 R3 HDIS1 HDIS2 =>
      rename_i IH1 IH2 IH3
      rename_i d n Γ0 Γ1 Γ_out v a1 a2 b e1 e2 m1_out m2_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      -- branch 1
      have hΓb1 : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1).get (liftRen ρ y)
            = (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            simp only [liftRen_succ]
            rw [ctx_get_succ, ctx_get_succ, wk1.img x]
      have hloansb1 : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by
              rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨T2, ht2, wk2⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ'_1) hinjL hΓb1 hloansb1
      -- branch 2
      have hΓb2 : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ'_1).get (liftRen ρ y)
            = (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            simp only [liftRen_succ]
            rw [ctx_get_succ, ctx_get_succ, wk1.img x]
      have hloansb2 : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ'_1).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc => hz x.succ (by
              rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨T3, ht3, wk3⟩ := IH3 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ'_1) hinjL hΓb2 hloansb2
      let U := ctxWkOutU0 ρ Γ'_in Γ_out
      -- heads of the branch outputs
      cases T2 with
      | extend hdT2 tl2 =>
          cases T3 with
          | extend hdT3 tl3 =>
              have hhd2 : hdT2 = ⟨a1, m1_out, []⟩ := by
                have h := wk2.img 0
                rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h
                exact h
              have hhd3 : hdT3 = ⟨a2, m2_out, []⟩ := by
                have h := wk3.img 0
                rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h
                exact h
              rw [hhd2] at ht2
              rw [hhd3] at ht3
              have hT2 : ∀ z : Fin mW, (U.get z).ty = (tl2.get z).ty ∧
                  (U.get z).loans = (tl2.get z).loans ∧
                  Modality.le (tl2.get z).mod (U.get z).mod = true := by
                intro z
                by_cases himg : ∃ x : Fin n, ρ x = z
                · obtain ⟨x, hx⟩ := himg
                  subst hx
                  rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x]
                  have h := wk2.img x.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  rw [h]
                  exact ⟨rfl, rfl, modality_le_refl _⟩
                · have hz : ∀ x : Fin n, ρ x ≠ z := fun x hc => himg ⟨x, hc⟩
                  rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
                  have hty : (tl2.get z).ty = (Γ'_in.get z).ty := by
                    have h := wk2.offTy z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offTy z hz]
                  have hlo : (tl2.get z).loans = [] := by
                    have h := wk2.offLoans z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    exact h
                  have hlow : (tl2.get z).mod.lower = (Γ'_in.get z).mod.lower := by
                    have h := wk2.offLower z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offLower z hz]
                  refine ⟨hty.symm, hlo.symm, ?_⟩
                  simp only [Modality.le, hlow, Upper.le, Lower.le, Bool.or_eq_true,
                    Bool.and_eq_true]
                  refine ⟨?_, trivial⟩
                  left
                  generalize (Γ'_in.get z).mod.lower = l
                  cases l <;> rfl
              have hT3 : ∀ z : Fin mW, (U.get z).ty = (tl3.get z).ty ∧
                  (U.get z).loans = (tl3.get z).loans ∧
                  Modality.le (tl3.get z).mod (U.get z).mod = true := by
                intro z
                by_cases himg : ∃ x : Fin n, ρ x = z
                · obtain ⟨x, hx⟩ := himg
                  subst hx
                  rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x]
                  have h := wk3.img x.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  rw [h]
                  exact ⟨rfl, rfl, modality_le_refl _⟩
                · have hz : ∀ x : Fin n, ρ x ≠ z := fun x hc => himg ⟨x, hc⟩
                  rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
                  have hty : (tl3.get z).ty = (Γ'_in.get z).ty := by
                    have h := wk3.offTy z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offTy z hz]
                  have hlo : (tl3.get z).loans = [] := by
                    have h := wk3.offLoans z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    exact h
                  have hlow : (tl3.get z).mod.lower = (Γ'_in.get z).mod.lower := by
                    have h := wk3.offLower z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offLower z hz]
                  refine ⟨hty.symm, hlo.symm, ?_⟩
                  simp only [Modality.le, hlow, Upper.le, Lower.le, Bool.or_eq_true,
                    Bool.and_eq_true]
                  refine ⟨?_, trivial⟩
                  left
                  generalize (Γ'_in.get z).mod.lower = l
                  cases l <;> rfl
              refine ⟨U, ?_, ?_⟩
              · exact Typing.tCase ht1
                  (Typing.tSub ht2 (ctxLe_extend_u0 rfl hT2))
                  (Typing.tSub ht3 (ctxLe_extend_u0 rfl hT3))
                  HDIS1 HDIS2
              · exact ctxWk_outU0 hinj
  | tFix REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tFix ht1, wk1⟩
  | tAbsurd REC HS HU =>
      rename_i d n Γ_in Γ_mid Γ_out v a IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_mid, htm, wkm⟩ := IH m ρ Γ'_in hinj hΓ hloans
      refine ⟨ctxWkOutU0 ρ Γ'_in Γ_out, ?_, ctxWk_outU0 hinj⟩
      refine Typing.tAbsurd htm ?_ ?_
      · intro x'
        by_cases himg : ∃ x : Fin n, ρ x = x'
        · obtain ⟨x, hx⟩ := himg
          subst hx
          rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x, wkm.img x]
          exact HS x
        · have hz : ∀ x : Fin n, ρ x ≠ x' := fun x hc => himg ⟨x, hc⟩
          rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
          exact ⟨(wkm.offTy x' hz).symm, (wkm.offLoans x' hz).symm⟩
      · intro z
        by_cases himg : ∃ x : Fin n, ρ x = z
        · obtain ⟨x, hx⟩ := himg
          subst hx
          rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x, wkm.img x]
          exact HU x
        · have hz : ∀ x : Fin n, ρ x ≠ z := fun x hc => himg ⟨x, hc⟩
          rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
          exact rfl
  | tEndReg H REC =>
      rename_i d n Γ_in Γ_out k e b IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_mid, htm, wkm⟩ := IH m ρ (Ctx.cut k Γ'_in)
        (fun x y heq => hinj x y heq)
        (fun x => by rw [ctx_cut_get, ctx_cut_get, hΓ])
        (fun z hz => by rw [ctx_cut_get]; exact entryCut_loans_nil k _ (hloans z hz))
      exact ⟨Γ'_mid, Typing.tEndReg H htm,
        ctxWk_change_ref wkm (fun z hz => by
          rw [ctx_cut_get]
          exact ⟨(entryCut_ty k (Γ'_in.get z)).symm,
            (entryCut_mod_lower k (Γ'_in.get z)).symm⟩)⟩
  | tSub REC HCX =>
      rename_i d n Γ_in Γ_mid Γ_out t a IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_mid, htm, wkm⟩ := IH m ρ Γ'_in hinj hΓ hloans
      refine ⟨Ctx.transfer ρ (fun b => b) (fun z => Γ'_mid.get z) Γ_out, ?_, ?_⟩
      · refine Typing.tSub htm ?_
        intro x'
        by_cases himg : ∃ x : Fin n, ρ x = x'
        · obtain ⟨x, hx⟩ := himg
          subst hx
          rw [Ctx.transfer_get_image hinj, wkm.img x]
          exact HCX x
        · have hz : ∀ x : Fin n, ρ x ≠ x' := fun x hc => himg ⟨x, hc⟩
          rw [Ctx.transfer_get_off _ _ _ hz]
          exact ⟨rfl, rfl, modality_le_refl _⟩
      · refine ctxWk_change_ref
          (ctxWk_transfer hinj (fun z => Γ'_mid.get z) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun z hz => wkm.offLoans z hz)) ?_
        intro z hz
        exact ⟨(wkm.offTy z hz).symm, (wkm.offLower z hz).symm⟩
  | tNew HLOW HK HWA REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tNew HLOW HK HWA ht1, wk1⟩
  | tGet HLE1 HLE2 HK REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tGet HLE1 HLE2 HK ht1, wk1⟩
  | tReplace HK R1 R2 =>
      rename_i IH1 IH2
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_2, ht2, wk2⟩ := IH2 m ρ Γ'_1 hinj wk1.img (fun z hz => wk1.offLoans z hz)
      exact ⟨Γ'_2, Typing.tReplace HK ht1 ht2,
        ctxWk_change_ref wk2 (fun z hz => ⟨(wk1.offTy z hz).symm, (wk1.offLower z hz).symm⟩)⟩
  | tReborrow HLE HSAT HUP HK REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tReborrow HLE HSAT HUP HK ht1, wk1⟩
  | tReborrowNested HLE1 HLE2 HUP1 HUP2 HSAT HK REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tReborrowNested HLE1 HLE2 HUP1 HUP2 HSAT HK ht1, wk1⟩
  | tToDyn REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tToDyn ht1, wk1⟩
  | tProjRefFst REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tProjRefFst ht1, wk1⟩
  | tProjRefSnd REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.tProjRefSnd ht1, wk1⟩
  | vRoll REC =>
      rename_i IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH m ρ Γ'_in hinj hΓ hloans
      exact ⟨Γ'_1, Typing.vRoll ht1, wk1⟩
  | vAlgAct HK =>
      intro m ρ Γ'_in _ hΓ hloans
      exact ⟨Γ'_in, Typing.vAlgAct HK, ctxWk_self hΓ hloans⟩
  | vAlgPass =>
      intro m ρ Γ'_in _ hΓ hloans
      exact ⟨Γ'_in, Typing.vAlgPass, ctxWk_self hΓ hloans⟩
  | tResume P IR DD OB HUP R1 R2 =>
      rename_i IH1 IH2
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_2, ht2, wk2⟩ := IH2 m ρ Γ'_1 hinj wk1.img (fun z hz => wk1.offLoans z hz)
      exact ⟨Γ'_2, Typing.tResume P IR DD OB HUP ht1 ht2,
        ctxWk_change_ref wk2 (fun z hz => ⟨(wk1.offTy z hz).symm, (wk1.offLower z hz).symm⟩)⟩
  | tBorrowOuter HWF HCAN REC HDIS =>
      rename_i d n Γ_in Γ_out r x bk e b m_ref_out IH
      intro mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ'_in.get (ρ x)).ty, bk.toRefMod, []⟩
            (Ctx.addLoan Γ'_in (ρ x) ⟨.local r, bk⟩)).get (liftRen ρ y)
            = (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
            (Ctx.addLoan Γ_in x ⟨.local r, bk⟩)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => simp only [liftRen_zero, ctx_get_zero, hΓ x]
        | succ y0 =>
            simp only [liftRen_succ, ctx_get_succ]
            by_cases heq : y0 = x
            · rw [heq]
              rw [ctx_addLoan_get_self, ctx_addLoan_get_self, hΓ x]
            · rw [ctx_addLoan_get_ne _ Γ'_in (fun h => heq (hinj y0 x h.symm)) ⟨.local r, bk⟩,
                ctx_addLoan_get_ne _ Γ_in (fun h => heq h.symm) ⟨.local r, bk⟩, hΓ y0]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ'_in.get (ρ x)).ty, bk.toRefMod, []⟩
              (Ctx.addLoan Γ'_in (ρ x) ⟨.local r, bk⟩)).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ y : Fin n, ρ y ≠ j :=
              fun y hc => hz y.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            rw [ctx_get_succ, ctx_addLoan_get_ne _ Γ'_in (hj x) ⟨.local r, bk⟩]
            exact hloans j hj
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ'_in.get (ρ x)).ty, bk.toRefMod, []⟩
          (Ctx.addLoan Γ'_in (ρ x) ⟨.local r, bk⟩)) hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨.ref (.local r) bk.toRefMod (Γ'_in.get (ρ x)).ty, m_ref_out, []⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero, ← hΓ x] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨tl, ?_, ?_⟩
          · refine Typing.tBorrowOuter (by rw [hΓ x]; exact HWF)
              (by rw [hΓ x]; exact HCAN) htb HDIS
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro y
              have h := wkb.img y.succ
              simp only [liftRen_succ, ctx_get_succ] at h
              exact h
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offTy z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_addLoan_get_ne _ Γ'_in (hz x) ⟨.local r, bk⟩] at h
              rw [h]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLower z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_addLoan_get_ne _ Γ'_in (hz x) ⟨.local r, bk⟩] at h
              rw [h]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLoans z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h]
  | tBorrowLocal HCAN REC HDIS HLS HSTR =>
      rename_i d n Γ_in Γ_mid x bk e bBody b m_ref_out ls_ref_out IH
      intro mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ'_in.get (ρ x)).ty.shiftR, bk.toRefMod, []⟩
            (Ctx.addLoan (Ctx.shiftR Γ'_in) (ρ x) ⟨.local 0, bk⟩)).get (liftRen ρ y)
            = (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
            (Ctx.addLoan (Ctx.shiftR Γ_in) x ⟨.local 0, bk⟩)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => simp only [liftRen_zero, ctx_get_zero, hΓ x]
        | succ y0 =>
            simp only [liftRen_succ, ctx_get_succ]
            by_cases heq : y0 = x
            · rw [heq]
              rw [ctx_addLoan_get_self, ctx_addLoan_get_self, ctx_shiftR_get, ctx_shiftR_get,
                hΓ x]
            · rw [ctx_addLoan_get_ne _ (Ctx.shiftR Γ'_in)
                  (fun h => heq (hinj y0 x h.symm)) ⟨.local 0, bk⟩,
                ctx_addLoan_get_ne _ (Ctx.shiftR Γ_in) (fun h => heq h.symm) ⟨.local 0, bk⟩,
                ctx_shiftR_get, ctx_shiftR_get, hΓ y0]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ'_in.get (ρ x)).ty.shiftR, bk.toRefMod, []⟩
              (Ctx.addLoan (Ctx.shiftR Γ'_in) (ρ x) ⟨.local 0, bk⟩)).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ y : Fin n, ρ y ≠ j :=
              fun y hc => hz y.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, ctx_addLoan_get_ne _ (Ctx.shiftR Γ'_in) (hj x)
              ⟨.local 0, bk⟩, ctx_shiftR_get, entryShiftR, hloans j hj]
            rfl
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ'_in.get (ρ x)).ty.shiftR, bk.toRefMod, []⟩
          (Ctx.addLoan (Ctx.shiftR Γ'_in) (ρ x) ⟨.local 0, bk⟩)) hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨.ref (.local 0) bk.toRefMod (Γ'_in.get (ρ x)).ty.shiftR, m_ref_out,
            ls_ref_out⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero, ← hΓ x] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨Ctx.popLocal tl, ?_, ?_⟩
          · refine Typing.tBorrowLocal (by rw [hΓ x]; exact HCAN) htb HDIS HLS HSTR
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro y
              have h := wkb.img y.succ
              simp only [liftRen_succ, ctx_get_succ] at h
              rw [ctx_popLocal_get, ctx_popLocal_get, h]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offTy z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_addLoan_get_ne _ (Ctx.shiftR Γ'_in) (hz x) ⟨.local 0, bk⟩,
                ctx_shiftR_get, entryShiftR] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h, ty_strengthen_shiftR]
              rfl
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLower z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_addLoan_get_ne _ (Ctx.shiftR Γ'_in) (hz x) ⟨.local 0, bk⟩,
                ctx_shiftR_get, entryShiftR] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLoans z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h]
              rfl
  | tUnroll R1 R2 HDIS =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 v body e b m_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ'_1).get
              (liftRen ρ y)
            = (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            simp only [liftRen_succ, ctx_get_succ, wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ'_1).get
              z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j :=
              fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ'_1)
        hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨body.instTV (.mu body), m_out, []⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨tl, ?_, ?_⟩
          · exact Typing.tUnroll ht1 htb HDIS
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro y
              have h := wkb.img y.succ
              simp only [liftRen_succ, ctx_get_succ] at h
              exact h
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offTy z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h, wk1.offTy z hz]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLower z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h, wk1.offLower z hz]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLoans z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h]
  | tWithAlgPass R1 HLE R2 HDIS =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 sig aid vAlg e bRet m0_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ'_1).get (liftRen ρ y)
            = (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            simp only [liftRen_succ, ctx_get_succ, wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ'_1).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j :=
              fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ'_1) hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨tl, ?_, ?_⟩
          · exact Typing.tWithAlgPass ht1 HLE htb HDIS
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro y
              have h := wkb.img y.succ
              simp only [liftRen_succ, ctx_get_succ] at h
              exact h
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offTy z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h, wk1.offTy z hz]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLower z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h, wk1.offLower z hz]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLoans z.succ hz'
              simp only [ctx_get_succ] at h
              rw [h]
  | tWithAlgAct HP R1 HLE HUP R2 HDIS HLS HSTR =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 g proto aid vAlg e bBody bRet m0_out ls0_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ'_1)).get
              (liftRen ρ y)
            = (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ1)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x =>
            simp only [liftRen_succ, ctx_get_succ, ctx_shiftR_get, ctx_shiftR_get, wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ'_1)).get
              z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j :=
              fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, ctx_shiftR_get, entryShiftR, wk1.offLoans j hj]
            rfl
      obtain ⟨Γ'_bodyOut, htb, wkb⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ (Ctx.shiftR Γ'_1))
        hinjL hΓb hloansb
      cases Γ'_bodyOut with
      | extend hd tl =>
          have hhd : hd = ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩ := by
            have h0 := wkb.img 0
            rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
            exact h0
          rw [hhd] at htb
          refine ⟨Ctx.popLocal tl, ?_, ?_⟩
          · exact Typing.tWithAlgAct HP ht1 HLE HUP htb HDIS HLS HSTR
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro y
              have h := wkb.img y.succ
              simp only [liftRen_succ, ctx_get_succ] at h
              rw [ctx_popLocal_get, ctx_popLocal_get, h]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offTy z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_shiftR_get, entryShiftR] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h, wk1.offTy z hz, ty_strengthen_shiftR]
              rfl
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLower z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_shiftR_get, entryShiftR] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h, wk1.offLower z hz]
            · intro z hz
              have hz' : ∀ y : Fin (n + 1), liftRen ρ y ≠ z.succ :=
                liftRen_off_succ (fun y hc => hz y hc)
              have h := wkb.offLoans z.succ hz'
              simp only [ctx_get_succ] at h
              rw [ctx_popLocal_get]
              simp only [entryPop]
              rw [h]
              rfl
  | tSplitRef R1 R2 HDIS2 HDIS1 =>
      rename_i IH1 IH2
      rename_i d n Γ0 Γ1 Γ2 r m v a1 a2 b e m1_out m2_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinj2 : ∀ x y : Fin (n + 2), liftRen (liftRen ρ) x = liftRen (liftRen ρ) y → x = y :=
        liftRen_inj (liftRen_inj hinj)
      have hΓb : ∀ y : Fin (n + 2),
          (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1)).get
              (liftRen (liftRen ρ) y)
            = (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ y0 =>
            cases y0 using Fin.cases with
            | zero =>
                simp only [liftRen_succ, liftRen_zero]
                rfl
            | succ x =>
                simp only [liftRen_succ, ctx_get_succ, ctx_get_succ, wk1.img x]
      have hloansb : ∀ z' : Fin (mW + 2),
          (∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z') →
            ((Ctx.extend ⟨.ref r m a2, m, []⟩
              (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1)).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ z1 =>
            cases z1 using Fin.cases with
            | zero => exact absurd rfl (hz (Fin.succ (0 : Fin (n + 1))))
            | succ j =>
                have hj : ∀ x : Fin n, ρ x ≠ j := fun x hc =>
                  hz (x.succ.succ) (by
                    simp only [liftRen_succ]
                    exact congrArg Fin.succ (congrArg Fin.succ hc))
                simp only [ctx_get_succ, ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨Γ'_body, htb, wkb⟩ := IH2 (mW + 2) (liftRen (liftRen ρ))
        (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1))
        hinj2 hΓb hloansb
      cases Γ'_body with
      | extend hd rest =>
          cases rest with
          | extend hd2 tl =>
              have h0 := wkb.img 0
              rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
              have h1 := wkb.img ((0 : Fin (n + 1)).succ)
              rw [liftRen_succ, liftRen_zero, ctx_get_succ, ctx_get_zero, ctx_get_succ,
                ctx_get_zero] at h1
              rw [h0, h1] at htb wkb
              refine ⟨tl, ?_, ?_⟩
              · exact Typing.tSplitRef ht1 htb HDIS2 HDIS1
              · refine ⟨?_, ?_, ?_, ?_⟩
                · intro x
                  have h := wkb.img x.succ.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  exact h
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offTy z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h, wk1.offTy z hz]
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offLower z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h, wk1.offLower z hz]
                · intro z hz
                  have hoff : ∀ y : Fin (n + 2), liftRen (liftRen ρ) y ≠ z.succ.succ :=
                    liftRen2_off_succ (fun x hc => hz x hc)
                  have h := wkb.offLoans z.succ.succ hoff
                  simp only [ctx_get_succ] at h
                  rw [h]
  | tCaseRef R1 R2 R3 HDIS1 HDIS2 =>
      rename_i IH1 IH2 IH3
      rename_i d n Γ0 Γ1 Γ_out r m v a1 a2 b e1 e2 m1_out m2_out
      intro mW ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_1, ht1, wk1⟩ := IH1 mW ρ Γ'_in hinj hΓ hloans
      have hinjL : ∀ x y : Fin (n + 1), liftRen ρ x = liftRen ρ y → x = y :=
        liftRen_inj hinj
      have hΓb1 : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1).get (liftRen ρ y)
            = (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x => simp only [liftRen_succ, ctx_get_succ, ctx_get_succ, wk1.img x]
      have hloansb1 : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j :=
              fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨T2, ht2, wk2⟩ := IH2 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ'_1) hinjL hΓb1 hloansb1
      have hΓb2 : ∀ y : Fin (n + 1),
          (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ'_1).get (liftRen ρ y)
            = (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ1).get y := by
        intro y
        cases y using Fin.cases with
        | zero => rfl
        | succ x => simp only [liftRen_succ, ctx_get_succ, ctx_get_succ, wk1.img x]
      have hloansb2 : ∀ z' : Fin (mW + 1),
          (∀ y : Fin (n + 1), liftRen ρ y ≠ z') →
            ((Ctx.extend ⟨.ref r m a2, m, []⟩ Γ'_1).get z').loans = [] := by
        intro z' hz
        cases z' using Fin.cases with
        | zero => exact absurd rfl (hz 0)
        | succ j =>
            have hj : ∀ x : Fin n, ρ x ≠ j :=
              fun x hc => hz x.succ (by rw [liftRen_succ]; exact congrArg Fin.succ hc)
            simp only [ctx_get_succ, wk1.offLoans j hj]
      obtain ⟨T3, ht3, wk3⟩ := IH3 (mW + 1) (liftRen ρ)
        (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ'_1) hinjL hΓb2 hloansb2
      let U := ctxWkOutU0 ρ Γ'_in Γ_out
      cases T2 with
      | extend hdT2 tl2 =>
          cases T3 with
          | extend hdT3 tl3 =>
              have hhd2 : hdT2 = ⟨.ref r m a1, m1_out, []⟩ := by
                have h := wk2.img 0
                rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h
                exact h
              have hhd3 : hdT3 = ⟨.ref r m a2, m2_out, []⟩ := by
                have h := wk3.img 0
                rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h
                exact h
              rw [hhd2] at ht2
              rw [hhd3] at ht3
              have hT2 : ∀ z : Fin mW, (U.get z).ty = (tl2.get z).ty ∧
                  (U.get z).loans = (tl2.get z).loans ∧
                  Modality.le (tl2.get z).mod (U.get z).mod = true := by
                intro z
                by_cases himg : ∃ x : Fin n, ρ x = z
                · obtain ⟨x, hx⟩ := himg
                  subst hx
                  rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x]
                  have h := wk2.img x.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  rw [h]
                  exact ⟨rfl, rfl, modality_le_refl _⟩
                · have hz : ∀ x : Fin n, ρ x ≠ z := fun x hc => himg ⟨x, hc⟩
                  rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
                  have hty : (tl2.get z).ty = (Γ'_in.get z).ty := by
                    have h := wk2.offTy z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offTy z hz]
                  have hlo : (tl2.get z).loans = [] := by
                    have h := wk2.offLoans z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    exact h
                  have hlow : (tl2.get z).mod.lower = (Γ'_in.get z).mod.lower := by
                    have h := wk2.offLower z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offLower z hz]
                  refine ⟨hty.symm, hlo.symm, ?_⟩
                  simp only [Modality.le, hlow, Upper.le, Lower.le, Bool.or_eq_true,
                    Bool.and_eq_true]
                  refine ⟨?_, trivial⟩
                  left
                  generalize (Γ'_in.get z).mod.lower = l
                  cases l <;> rfl
              have hT3 : ∀ z : Fin mW, (U.get z).ty = (tl3.get z).ty ∧
                  (U.get z).loans = (tl3.get z).loans ∧
                  Modality.le (tl3.get z).mod (U.get z).mod = true := by
                intro z
                by_cases himg : ∃ x : Fin n, ρ x = z
                · obtain ⟨x, hx⟩ := himg
                  subst hx
                  rw [ctxWkOutU0_get_image hinj Γ'_in Γ_out x]
                  have h := wk3.img x.succ
                  simp only [liftRen_succ, ctx_get_succ] at h
                  rw [h]
                  exact ⟨rfl, rfl, modality_le_refl _⟩
                · have hz : ∀ x : Fin n, ρ x ≠ z := fun x hc => himg ⟨x, hc⟩
                  rw [ctxWkOutU0_get_off Γ'_in Γ_out hz]
                  have hty : (tl3.get z).ty = (Γ'_in.get z).ty := by
                    have h := wk3.offTy z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offTy z hz]
                  have hlo : (tl3.get z).loans = [] := by
                    have h := wk3.offLoans z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    exact h
                  have hlow : (tl3.get z).mod.lower = (Γ'_in.get z).mod.lower := by
                    have h := wk3.offLower z.succ (liftRen_off_succ hz)
                    simp only [ctx_get_succ] at h
                    rw [h, wk1.offLower z hz]
                  refine ⟨hty.symm, hlo.symm, ?_⟩
                  simp only [Modality.le, hlow, Upper.le, Lower.le, Bool.or_eq_true,
                    Bool.and_eq_true]
                  refine ⟨?_, trivial⟩
                  left
                  generalize (Γ'_in.get z).mod.lower = l
                  cases l <;> rfl
              refine ⟨U, ?_, ?_⟩
              · exact Typing.tCaseRef ht1
                  (Typing.tSub ht2 (ctxLe_extend_u0 rfl hT2))
                  (Typing.tSub ht3 (ctxLe_extend_u0 rfl hT3))
                  HDIS1 HDIS2
              · exact ctxWk_outU0 hinj

/-! ## Helpers for single-variable substitution

`subTerm` pushes a substitution under `j` value binders, so the substituted variable sits at
position `j` of the subterm's context.  The lemmas below therefore track a *gap* entry inserted at
an arbitrary position `k` (`Ctx.ins`), together with the syntactic side conditions that
`subTerm` needs (`hasFreeVar` / `notBorrowedTerm` under region renaming). -/

/-- Insert a context entry at position `k`, shifting later entries up by one. -/
def Ctx.ins {tv d : Nat} : (n : Nat) → Ctx tv d n → Fin (n+1) → CtxEntry tv d → Ctx tv d (n+1)
  | 0, .empty, _, b => .extend b .empty
  | n+1, .extend e Γ, k, b =>
      Fin.cases (.extend b (.extend e Γ)) (fun j => .extend e (Ctx.ins n Γ j b)) k

/-- Inserting at position `0` is exactly `extend`. -/
theorem Ctx.ins_zero {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d n) (b : CtxEntry tv d),
    Ctx.ins n Γ (0 : Fin (n+1)) b = Ctx.extend b Γ
  | 0, .empty, _ => rfl
  | _+1, .extend _ _, _ => rfl

/-- Insertion commutes with a further `extend` in front. -/
theorem Ctx.ins_cons_succ {tv d : Nat} (n : Nat) (e : CtxEntry tv d) (Γ : Ctx tv d n)
    (i : Fin (n+1)) (b : CtxEntry tv d) :
    Ctx.ins (n+1) (Ctx.extend e Γ) i.succ b = Ctx.extend e (Ctx.ins n Γ i b) := rfl

/-- The inserted entry is read back at its own position. -/
theorem Ctx.ins_get_self {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d n) (i : Fin (n+1)) (b : CtxEntry tv d),
      (Ctx.ins n Γ i b).get i = b
  | 0, .empty, i, b => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend _ Γ, i, b => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Ctx.ins_get_self _ Γ j b

/-- The inserted entry is read back at position `0`. -/
theorem Ctx.ins_get_zero {tv d : Nat} (n : Nat) (Γ : Ctx tv d n) (b : CtxEntry tv d) :
    (Ctx.ins n Γ (0 : Fin (n+1)) b).get 0 = b := by
  rw [Ctx.ins_zero]
  exact ctx_get_zero b Γ

/-- Insertion commutes with a lexical region shift. -/
theorem Ctx.ins_shiftR {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d n) (i : Fin (n+1)) (b : CtxEntry tv d),
      Ctx.ins n (Ctx.shiftR Γ) i (entryShiftR b) = Ctx.shiftR (Ctx.ins n Γ i b)
  | 0, .empty, i, b => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend e Γ, i, b => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show Ctx.extend (entryShiftR e) (Ctx.ins _ (Ctx.shiftR Γ) j (entryShiftR b))
              = Ctx.extend (entryShiftR e) (Ctx.shiftR (Ctx.ins _ Γ j b))
          rw [Ctx.ins_shiftR _ Γ j b]

/-- Insertion commutes with `end-reg_k` context cutting. -/
theorem Ctx.ins_cut {tv d : Nat} (k : Fin d) :
    ∀ (n : Nat) (Γ : Ctx tv d n) (i : Fin (n+1)) (b : CtxEntry tv d),
      Ctx.ins n (Ctx.cut k Γ) i (entryCut k b) = Ctx.cut k (Ctx.ins n Γ i b)
  | 0, .empty, i, b => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend e Γ, i, b => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show Ctx.extend (entryCut k e) (Ctx.ins _ (Ctx.cut k Γ) j (entryCut k b))
              = Ctx.extend (entryCut k e) (Ctx.cut k (Ctx.ins _ Γ j b))
          rw [Ctx.ins_cut k _ Γ j b]

/-- Insertion commutes with region-`0` exit (`popLocal`). -/
theorem Ctx.ins_popLocal {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv (d+1) n) (i : Fin (n+1)) (b : CtxEntry tv (d+1)),
      Ctx.ins n (Ctx.popLocal Γ) i (entryPop b) = Ctx.popLocal (Ctx.ins n Γ i b)
  | 0, .empty, i, b => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend e Γ, i, b => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show Ctx.extend (entryPop e) (Ctx.ins _ (Ctx.popLocal Γ) j (entryPop b))
              = Ctx.extend (entryPop e) (Ctx.popLocal (Ctx.ins _ Γ j b))
          rw [Ctx.ins_popLocal _ Γ j b]

/-- `hasFreeVar` is invariant under lexical region renaming. -/
theorem hasFreeVar_renTermR : ∀ {s : TermSort} {tv d n : Nat} {x : Fin n} {d' : Nat}
    (ρ : Fin d → Fin d') (t : Term s tv d n), hasFreeVar x (renTermR ρ t) = hasFreeVar x t
  | _, _, _, _, _, _, ρ, .var _ => rfl
  | _, _, _, _, _, _, ρ, .unit => rfl
  | _, _, _, _, _, _, ρ, .loc _ _ => rfl
  | _, _, _, _, _, _, ρ, .lam _ _ _ e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .pair v1 v2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v1, hasFreeVar_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .inl v _ => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .inr _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .roll _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .val v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .app v1 v2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v1, hasFreeVar_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .letIn e1 e2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) e1, hasFreeVar_renTermR (Reg.liftRen ρ) e2]
  | _, _, _, _, _, _, ρ, .split v e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .case v e1 e2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e1, hasFreeVar_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .unroll v e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .fix v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .absurd _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .borrowLocal _ _ e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (Reg.liftRen ρ) e]
  | _, _, _, _, _, _, ρ, .borrowOuter _ _ _ e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .endReg _ e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .refNew _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .get v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .replace v1 v2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v1, hasFreeVar_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .reborrow _ _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .reborrowNested _ _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .toDyn _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .projRef _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .splitRef v e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .caseRef v e1 e2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e1, hasFreeVar_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .withAlgPass _ vAlg e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) vAlg, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .withAlgAct _ vAlg e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) vAlg, hasFreeVar_renTermR (Reg.liftRen ρ) e]
  | _, _, _, _, _, _, ρ, .resume vK _ v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) vK, hasFreeVar_renTermR (ρ) v]

/-- `notBorrowedTerm` is invariant under lexical region renaming. -/
theorem notBorrowedTerm_renTermR : ∀ {s : TermSort} {tv d n : Nat} {x : Fin n} {d' : Nat}
    (ρ : Fin d → Fin d') (t : Term s tv d n), notBorrowedTerm x (renTermR ρ t) = notBorrowedTerm x t
  | _, _, _, _, _, _, ρ, .var _ => rfl
  | _, _, _, _, _, _, ρ, .unit => rfl
  | _, _, _, _, _, _, ρ, .loc _ _ => rfl
  | _, _, _, _, _, _, ρ, .lam _ _ _ e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .pair v1 v2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v1, notBorrowedTerm_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .inl v _ => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .inr _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .roll _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .val v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .app v1 v2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v1, notBorrowedTerm_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .letIn e1 e2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) e1, notBorrowedTerm_renTermR (Reg.liftRen ρ) e2]
  | _, _, _, _, _, _, ρ, .split v e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .case v e1 e2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e1, notBorrowedTerm_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .unroll v e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .fix v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .absurd _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .borrowLocal _ _ e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (Reg.liftRen ρ) e]
  | _, _, _, _, _, _, ρ, .borrowOuter _ _ _ e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .endReg _ e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .refNew _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .get v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .replace v1 v2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v1, notBorrowedTerm_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .reborrow _ _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .reborrowNested _ _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .toDyn _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .projRef _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .splitRef v e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .caseRef v e1 e2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e1, notBorrowedTerm_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .withAlgPass _ vAlg e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) vAlg, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .withAlgAct _ vAlg e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) vAlg, notBorrowedTerm_renTermR (Reg.liftRen ρ) e]
  | _, _, _, _, _, _, ρ, .resume vK _ v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) vK, notBorrowedTerm_renTermR (ρ) v]

/-- Region shifting preserves the absence of a borrow at any variable. -/
theorem notBorrowedTerm_shiftRTerm {s : TermSort} {tv d n : Nat} {x : Fin n}
    (t : Term s tv d n) :
    notBorrowedTerm x (shiftRTerm t) = notBorrowedTerm x t :=
  notBorrowedTerm_renTermR Fin.succ t

/-- Region shifting preserves free-variable occurrence. -/
theorem hasFreeVar_shiftRTerm {s : TermSort} {tv d n : Nat} {x : Fin n}
    (t : Term s tv d n) : hasFreeVar x (shiftRTerm t) = hasFreeVar x t :=
  hasFreeVar_renTermR Fin.succ t

/-- Overwriting the inserted entry with a new modality stays an insertion. -/
theorem Ctx.ins_setMod_self {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d n) (i : Fin (n+1)) (b : CtxEntry tv d) (m : Modality),
      Ctx.setMod (Ctx.ins n Γ i b) i m = Ctx.ins n Γ i { b with mod := m }
  | 0, .empty, i, b, m => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend e Γ, i, b, m => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show Ctx.extend e (Ctx.setMod (Ctx.ins _ Γ j b) j m)
              = Ctx.extend e (Ctx.ins _ Γ j { b with mod := m })
          rw [Ctx.ins_setMod_self _ Γ j b m]

/-- Recording a loan on the inserted entry stays an insertion. -/
theorem Ctx.ins_addLoan_self {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d n) (i : Fin (n+1)) (b : CtxEntry tv d) (l : Loan d),
      Ctx.addLoan (Ctx.ins n Γ i b) i l = Ctx.ins n Γ i { b with loans := l :: b.loans }
  | 0, .empty, i, b, l => by
      have hi : i = (0 : Fin (0+1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
  | _+1, .extend e Γ, i, b, l => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          show Ctx.extend e (Ctx.addLoan (Ctx.ins _ Γ j b) j l)
              = Ctx.extend e (Ctx.ins _ Γ j { b with loans := l :: b.loans })
          rw [Ctx.ins_addLoan_self _ Γ j b l]

/-- Side conditions bundled for single-variable substitution: the substituted value, the
    dischargedness of the body output modality, and the modality-agreement conditions that
    relate the value's output context to the substitution's input context. -/
structure SubstInv {tv : Nat} (Δ : TyEnv tv) {d n : Nat} (v : Val tv d n) (a : Ty tv d)
    (m : Modality) (Γ_in Γ_mid : Ctx tv d n) : Prop where
  /-- The substituted value is well-typed from `Γ_in` to `Γ_mid`. -/
  hv : Typing Δ Γ_in v a Γ_mid
  /-- `l0` slots do not change their consumption obligation. -/
  hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower
  /-- `uomega` slots do not change their permission bound. -/
  hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper
  /-- Erased slots leave the context untouched. -/
  hzero : m.upper = .u0 → Γ_mid = Γ_in

/-- A `SubstInv` with an erased (`u0`) gap modality has literally unchanged base context. -/
theorem SubstInv.hzero_eq {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a : Ty tv d}
    {m : Modality} {Γ_in Γ_mid : Ctx tv d n} (h : SubstInv Δ v a m Γ_in Γ_mid)
    (hu : m.upper = .u0) : Γ_mid = Γ_in :=
  h.hzero hu

/-- `SubstInv` for an erased gap modality degenerates to `Γ_mid = Γ_in`. -/
theorem SubstInv.hlower_refl {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a : Ty tv d}
    {m : Modality} {Γ_in Γ_mid : Ctx tv d n} (h : SubstInv Δ v a m Γ_in Γ_mid)
    (hl : m.lower = .l0) (z : Fin n) : (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower :=
  h.hlower hl z

/-- `shiftVTerm` on a variable is a succeed of its index. -/
theorem shiftVTerm_var {tv d n : Nat} (x : Fin n) :
    shiftVTerm (.var x : Val tv d n) = .var x.succ := rfl

/-- `shiftRTerm` on a variable is the identity. -/
theorem shiftRTerm_var {tv d n : Nat} (x : Fin n) :
    shiftRTerm (.var x : Val tv d n) = .var x := rfl

/-- The lifted identity substitution is the identity substitution. -/
theorem liftSubTerm_var {tv d n : Nat} :
    liftSubTerm (fun i : Fin n => (.var i : Val tv d n))
      = (fun i : Fin (n+1) => (.var i : Val tv d (n+1))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact shiftVTerm_var j

/-- The region-lifted identity substitution is the identity substitution. -/
theorem liftSubTermR_var {tv d n : Nat} :
    liftSubTermR (fun i : Fin n => (.var i : Val tv d n))
      = (fun i : Fin (n+1) => (.var i : Val tv (d+1) (n+1))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      show shiftRTerm (shiftVTerm (.var j : Val tv d n)) = (.var j.succ : Val tv (d+1) (n+1))
      rw [shiftVTerm_var]
      rfl

/-- The identity substitution is the identity on terms. -/
theorem subTerm_varTerm : ∀ {s : TermSort} {tv d n : Nat} (t : Term s tv d n),
    subTerm (fun i : Fin n => (.var i : Val tv d n)) t = t
  | _, _, _, _, .var _ => rfl
  | _, _, _, _, .unit => rfl
  | _, _, _, _, .loc _ _ => rfl
  | _, _, _, _, .lam _ _ _ e => by rw [subTerm, liftSubTerm_var, subTerm_varTerm e]
  | _, _, _, _, .pair v1 v2 => by rw [subTerm, subTerm_varTerm v1, subTerm_varTerm v2]
  | _, _, _, _, .inl v _ => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .inr _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .roll _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .algPass _ _ _ _ => rfl
  | _, _, _, _, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, .val v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .app v1 v2 => by rw [subTerm, subTerm_varTerm v1, subTerm_varTerm v2]
  | _, _, _, _, .letIn e1 e2 => by
      rw [subTerm, liftSubTermR_var, subTerm_varTerm e1, subTerm_varTerm e2]
  | _, _, _, _, .split v e => by
      rw [subTerm, liftSubTerm_var, liftSubTerm_var, subTerm_varTerm v, subTerm_varTerm e]
  | _, _, _, _, .case v e1 e2 => by
      rw [subTerm, liftSubTerm_var, subTerm_varTerm v, subTerm_varTerm e1, subTerm_varTerm e2]
  | _, _, _, _, .unroll v e => by
      rw [subTerm, liftSubTerm_var, subTerm_varTerm v, subTerm_varTerm e]
  | _, _, _, _, .fix v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .absurd _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .borrowLocal _ _ e => by rw [subTerm, liftSubTermR_var, subTerm_varTerm e]
  | _, _, _, _, .borrowOuter _ _ _ e => by rw [subTerm, liftSubTerm_var, subTerm_varTerm e]
  | _, _, _, _, .endReg _ e => by rw [subTerm, subTerm_varTerm e]
  | _, _, _, _, .refNew _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .get v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .replace v1 v2 => by rw [subTerm, subTerm_varTerm v1, subTerm_varTerm v2]
  | _, _, _, _, .reborrow _ _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .reborrowNested _ _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .toDyn _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .projRef _ v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .splitRef v e => by
      rw [subTerm, liftSubTerm_var, liftSubTerm_var, subTerm_varTerm v, subTerm_varTerm e]
  | _, _, _, _, .caseRef v e1 e2 => by
      rw [subTerm, liftSubTerm_var, subTerm_varTerm v, subTerm_varTerm e1, subTerm_varTerm e2]
  | _, _, _, _, .withAlgPass _ vAlg e => by
      rw [subTerm, liftSubTerm_var, subTerm_varTerm vAlg, subTerm_varTerm e]
  | _, _, _, _, .withAlgAct _ vAlg e => by
      rw [subTerm, liftSubTermR_var, subTerm_varTerm vAlg, subTerm_varTerm e]
  | _, _, _, _, .resume vK _ v => by
      rw [subTerm, subTerm_varTerm vK, subTerm_varTerm v]

/-- `liftRen` transports the "unique preimage" relation for renamings. -/
theorem liftRen_iff {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m} {x : Fin n}
    (h : ∀ y : Fin n, ρ y = z ↔ y = x) (y : Fin (n+1)) :
    liftRen ρ y = z.succ ↔ y = x.succ := by
  cases y using Fin.cases with
  | zero =>
      rw [liftRen_zero]
      exact ⟨fun hc => absurd hc.symm (Fin.succ_ne_zero z),
        fun hc => absurd hc.symm (Fin.succ_ne_zero x)⟩
  | succ j =>
      rw [liftRen_succ, Fin.succ_inj, Fin.succ_inj]
      exact h j

/-- Two booleans are equal when they are true simultaneously. -/
theorem bool_eq_of_iff_true {x y : Bool} (h : (x = true) ↔ (y = true)) : x = y := by
  cases x <;> cases y <;> simp_all

/-- Underlying-`Nat` equality of two `Fin`s, transported through a renaming. -/
theorem fin_val_iff {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m} {x y : Fin n}
    (h : ρ y = z ↔ y = x) : ((ρ y).val = z.val) ↔ (y.val = x.val) := by
  rw [Fin.val_inj (a := ρ y) (b := z), Fin.val_inj (a := y) (b := x)]
  exact h

/-- Boolean equality of `Nat`s from an equivalence of the underlying propositions. -/
theorem beq_val_congr {a b c e : Nat} (h : (a = b) ↔ (c = e)) : (a == b) = (c == e) := by
  have h1 : (a == b) = true ↔ a = b := by
    show a.beq b = true ↔ a = b
    rw [Nat.beq_eq]
  have h2 : (c == e) = true ↔ c = e := by
    show c.beq e = true ↔ c = e
    rw [Nat.beq_eq]
  exact bool_eq_of_iff_true (h1.trans (h.trans h2.symm))

/-- Boolean disequality of `Nat`s from an equivalence of the underlying propositions. -/
theorem bne_val_congr {a b c e : Nat} (h : (a = b) ↔ (c = e)) : (a != b) = (c != e) := by
  show (!(a == b)) = (!(c == e))
  rw [beq_val_congr h]

/-- `hasFreeVar` transports along a faithful value-variable renaming. -/
theorem hasFreeVar_renTerm : ∀ {s : TermSort} {tv d n m : Nat} (z : Fin m) (x : Fin n)
    (ρ : Fin n → Fin m) (t : Term s tv d n),
    (∀ y : Fin n, ρ y = z ↔ y = x) → hasFreeVar z (renTerm ρ t) = hasFreeVar x t
  | _, _, _, _, _, z, x, ρ, .var y, h => by simp only [renTerm, hasFreeVar]; exact beq_val_congr (fin_val_iff (h y))
  | _, _, _, _, _, z, x, ρ, .unit, _ => rfl
  | _, _, _, _, _, z, x, ρ, .loc _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .lam _ _ _ e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .pair v1 v2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v1 (h), hasFreeVar_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .inl v _, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .inr _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .roll _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .val v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .app v1 v2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v1 (h), hasFreeVar_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .letIn e1 e2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) e1 (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .split v e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .case v e1 e2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .unroll v e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .fix v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .absurd _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .borrowLocal _ y e, h => by simp only [renTerm, hasFreeVar]; rw [beq_val_congr (fin_val_iff (h y))]; rw [hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .borrowOuter _ _ y e, h => by simp only [renTerm, hasFreeVar]; rw [beq_val_congr (fin_val_iff (h y))]; rw [hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .endReg _ e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) e (h)]
  | _, _, _, _, _, z, x, ρ, .refNew _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .get v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .replace v1 v2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v1 (h), hasFreeVar_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .reborrow _ _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .reborrowNested _ _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .toDyn _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .projRef _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .splitRef v e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .caseRef v e1 e2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .withAlgPass _ vAlg e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) vAlg (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .withAlgAct _ vAlg e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) vAlg (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .resume vK _ v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) vK (h), hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]

/-- `notBorrowedTerm` transports along a faithful value-variable renaming. -/
theorem notBorrowedTerm_renTerm : ∀ {s : TermSort} {tv d n m : Nat} (z : Fin m) (x : Fin n)
    (ρ : Fin n → Fin m) (t : Term s tv d n),
    (∀ y : Fin n, ρ y = z ↔ y = x) → notBorrowedTerm z (renTerm ρ t) = notBorrowedTerm x t
  | _, _, _, _, _, z, x, ρ, .var y, _ => rfl
  | _, _, _, _, _, z, x, ρ, .unit, _ => rfl
  | _, _, _, _, _, z, x, ρ, .loc _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .lam _ _ _ e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .pair v1 v2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v1 (h), notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .inl v _, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .inr _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .roll _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .val v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .app v1 v2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v1 (h), notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .letIn e1 e2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) e1 (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .split v e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .case v e1 e2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .unroll v e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .fix v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .absurd _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .borrowLocal _ y e, h => by simp only [renTerm, notBorrowedTerm]; rw [bne_val_congr (fin_val_iff (h y))]; rw [notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .borrowOuter _ _ y e, h => by simp only [renTerm, notBorrowedTerm]; rw [bne_val_congr (fin_val_iff (h y))]; rw [notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .endReg _ e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) e (h)]
  | _, _, _, _, _, z, x, ρ, .refNew _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .get v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .replace v1 v2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v1 (h), notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .reborrow _ _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .reborrowNested _ _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .toDyn _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .projRef _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .splitRef v e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .caseRef v e1 e2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .withAlgPass _ vAlg e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) vAlg (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .withAlgAct _ vAlg e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) vAlg (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .resume vK _ v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) vK (h), notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]

/-- `Nat` boolean equality is `false` on distinct numbers. -/
theorem beq_val_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true =>
      have h1 : (a == b) = true ↔ a = b := by
        show a.beq b = true ↔ a = b
        rw [Nat.beq_eq]
      exact absurd (h1.mp hb) h

/-- `liftRen` of a renaming avoiding `z` avoids `z + 1`. -/
theorem liftRen_ne_succ {n m : Nat} {ρ : Fin n → Fin m} {z : Fin m}
    (h : ∀ y : Fin n, ρ y ≠ z) : ∀ y : Fin (n+1), liftRen ρ y ≠ z.succ := by
  intro y hc
  cases y using Fin.cases with
  | zero =>
      rw [liftRen_zero] at hc
      exact Fin.succ_ne_zero z hc.symm
  | succ j => exact h j (Fin.succ_inj.mp hc)

/-- `hasFreeVar` is empty for an index outside the image of the renaming. -/
theorem hasFreeVar_renTerm_none : ∀ {s : TermSort} {tv d n m : Nat} (z : Fin m)
    (ρ : Fin n → Fin m) (t : Term s tv d n),
    (∀ y : Fin n, ρ y ≠ z) → hasFreeVar z (renTerm ρ t) = false
  | _, _, _, _, _, z, ρ, .var y, h => by simp only [renTerm, hasFreeVar]; exact beq_val_false (fun hv => h y (Fin.val_inj.mp hv))
  | _, _, _, _, _, z, ρ, .unit, _ => rfl
  | _, _, _, _, _, z, ρ, .loc _ _, _ => rfl
  | _, _, _, _, _, z, ρ, .lam _ _ _ e, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))
  | _, _, _, _, _, z, ρ, .pair v1 v2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v1 (h), hasFreeVar_renTerm_none (z := z) (ρ) v2 (h)⟩
  | _, _, _, _, _, z, ρ, .inl v _, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .inr _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .roll _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, ρ, .val v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .app v1 v2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v1 (h), hasFreeVar_renTerm_none (z := z) (ρ) v2 (h)⟩
  | _, _, _, _, _, z, ρ, .letIn e1 e2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) e1 (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e2 (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .split v e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_ne_succ (liftRen_ne_succ (h)))⟩
  | _, _, _, _, _, z, ρ, .case v e1 e2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e1 (liftRen_ne_succ (h))⟩, hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e2 (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .unroll v e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .fix v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .absurd _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .borrowLocal _ y e, h => by simp only [renTerm, hasFreeVar, beq_val_false (fun hv => h y (Fin.val_inj.mp hv)), Bool.false_or]; exact hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))
  | _, _, _, _, _, z, ρ, .borrowOuter _ _ y e, h => by simp only [renTerm, hasFreeVar, beq_val_false (fun hv => h y (Fin.val_inj.mp hv)), Bool.false_or]; exact hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))
  | _, _, _, _, _, z, ρ, .endReg _ e, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) e (h)
  | _, _, _, _, _, z, ρ, .refNew _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .get v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .replace v1 v2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v1 (h), hasFreeVar_renTerm_none (z := z) (ρ) v2 (h)⟩
  | _, _, _, _, _, z, ρ, .reborrow _ _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .reborrowNested _ _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .toDyn _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .projRef _ v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .splitRef v e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_ne_succ (liftRen_ne_succ (h)))⟩
  | _, _, _, _, _, z, ρ, .caseRef v e1 e2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e1 (liftRen_ne_succ (h))⟩, hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e2 (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .withAlgPass _ vAlg e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) vAlg (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .withAlgAct _ vAlg e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) vAlg (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .resume vK _ v, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) vK (h), hasFreeVar_renTerm_none (z := z) (ρ) v (h)⟩

/-- `shiftVTerm` moves free-variable occurrence from `x` to `x + 1`. -/
theorem hasFreeVar_shiftVTerm_succ {s : TermSort} {tv d n : Nat} {x : Fin n}
    (t : Term s tv d n) : hasFreeVar x.succ (shiftVTerm t) = hasFreeVar x t :=
  hasFreeVar_renTerm (z := x.succ) (x := x) Fin.succ t (fun _ => Fin.succ_inj)

/-- `shiftVTerm` never makes the fresh variable `0` free. -/
theorem hasFreeVar_shiftVTerm_zero {s : TermSort} {tv d n : Nat}
    (t : Term s tv d n) : hasFreeVar (0 : Fin (n+1)) (shiftVTerm t) = false :=
  hasFreeVar_renTerm_none (z := 0) Fin.succ t (fun y => Fin.succ_ne_zero y)


/-- Value-variable and region renamings commute on source terms. -/
theorem renTermR_renTerm : ∀ {s : TermSort} {tv d n : Nat} {d' m : Nat}
    (ρ : Fin d → Fin d') (σ : Fin n → Fin m) (t : Term s tv d n),
    renTermR ρ (renTerm σ t) = renTerm σ (renTermR ρ t)
  | _, _, _, _, _, _, ρ, σ, .var _ => rfl
  | _, _, _, _, _, _, ρ, σ, .unit => rfl
  | _, _, _, _, _, _, ρ, σ, .loc _ _ => rfl
  | _, _, _, _, _, _, ρ, σ, .lam _ _ _ e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .pair v1 v2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v1, renTermR_renTerm (ρ) (σ) v2]
  | _, _, _, _, _, _, ρ, σ, .inl v _ => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .inr _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .roll _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, σ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, σ, .val v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .app v1 v2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v1, renTermR_renTerm (ρ) (σ) v2]
  | _, _, _, _, _, _, ρ, σ, .letIn e1 e2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) e1, renTermR_renTerm (Reg.liftRen (ρ)) (liftRen (σ)) e2]
  | _, _, _, _, _, _, ρ, σ, .split v e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (liftRen (σ))) e]
  | _, _, _, _, _, _, ρ, σ, .case v e1 e2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (σ)) e1, renTermR_renTerm (ρ) (liftRen (σ)) e2]
  | _, _, _, _, _, _, ρ, σ, .unroll v e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .fix v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .absurd _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .borrowLocal _ _ e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (Reg.liftRen (ρ)) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .borrowOuter _ _ _ e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .endReg _ e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) e]
  | _, _, _, _, _, _, ρ, σ, .refNew _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .get v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .replace v1 v2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v1, renTermR_renTerm (ρ) (σ) v2]
  | _, _, _, _, _, _, ρ, σ, .reborrow _ _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .reborrowNested _ _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .toDyn _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .projRef _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .splitRef v e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (liftRen (σ))) e]
  | _, _, _, _, _, _, ρ, σ, .caseRef v e1 e2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (σ)) e1, renTermR_renTerm (ρ) (liftRen (σ)) e2]
  | _, _, _, _, _, _, ρ, σ, .withAlgPass _ vAlg e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) vAlg, renTermR_renTerm (ρ) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .withAlgAct _ vAlg e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) vAlg, renTermR_renTerm (Reg.liftRen (ρ)) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .resume vK _ v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) vK, renTermR_renTerm (ρ) (σ) v]

/-- `shiftRTerm` and `shiftVTerm` commute. -/
theorem shiftRTerm_shiftVTerm {s : TermSort} {tv d n : Nat} (t : Term s tv d n) :
    shiftRTerm (shiftVTerm t) = shiftVTerm (shiftRTerm t) :=
  renTermR_renTerm Fin.succ Fin.succ t

/-- `liftSubTerm` commutes with a pointwise region shift. -/
theorem liftSubTerm_shiftRTerm {tv d n m : Nat} (σ : Fin n → Val tv d m) :
    liftSubTerm (fun x => shiftRTerm (σ x))
      = (fun x => shiftRTerm (liftSubTerm σ x)) := by
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ j =>
      show shiftVTerm (shiftRTerm (σ j)) = shiftRTerm (shiftVTerm (σ j))
      rw [shiftRTerm_shiftVTerm]


/-- `i`-fold lexical region shift of a value. -/
def shiftRn {tv d : Nat} : (i : Nat) → Val tv d n → Val tv (d+i) n
  | 0, v => v
  | i+1, v => shiftRTerm (shiftRn i v)

/-- Gap substitution family: substitute the value at position `j` of an
    `(n+1+j)`-variable term, with `j` value binders crossed and `i` region binders crossed. -/
def gapσ {tv d : Nat} (n : Nat) : (i j : Nat) → Val tv d n → Fin (n+1+j) → Val tv (d+i) (n+j)
  | i, 0, v => Fin.cases (shiftRn i v) (fun x => .var x)
  | i, j+1, v => liftSubTerm (gapσ n i j v)

/-- One value-binder lift of the gap substitution is definitional. -/
theorem gapσ_succ {tv d : Nat} (n i j : Nat) (v : Val tv d n) :
    liftSubTerm (gapσ n i j v) = gapσ n i (j+1) v := rfl

/-- Region shifts commute with the gap-substitution family. -/
theorem gapσ_shiftR {tv d : Nat} (n : Nat) : ∀ (i j : Nat) (v : Val tv d n),
    gapσ n (i+1) j v = (fun x => shiftRTerm (gapσ n i j v x))
  | i, 0, v => by
      funext x
      cases x using Fin.cases with
      | zero => rfl
      | succ k => rfl
  | i, j+1, v => by
      show liftSubTerm (gapσ n (i+1) j v) = (fun x => shiftRTerm (liftSubTerm (gapσ n i j v) x))
      rw [gapσ_shiftR n i j v, liftSubTerm_shiftRTerm]

/-- The region-and-value-binder lift of the gap substitution steps the family. -/
theorem liftSubTermR_gapσ {tv d : Nat} (n : Nat) : ∀ (i j : Nat) (v : Val tv d n),
    liftSubTermR (gapσ n i j v) = gapσ n (i+1) (j+1) v
  | i, j, v => by
      funext x
      cases x using Fin.cases with
      | zero => rfl
      | succ k =>
          show shiftRTerm (shiftVTerm (gapσ n i j v k)) = shiftVTerm (gapσ n (i+1) j v k)
          rw [gapσ_shiftR n i j v]
          exact shiftRTerm_shiftVTerm (gapσ n i j v k)

/-- The gap substitution at the outermost level is the single-variable substitution. -/
theorem subTerm_gapσ_zero {s : TermSort} {tv d n : Nat} (v : Val tv d n)
    (t : Term s tv d (n+1)) : subTerm (gapσ n 0 0 v) t = subTerm0 v t := rfl

/-- Context extensionality: pointwise equal entries give equal contexts. -/
theorem Ctx.ext {tv d : Nat} : (n : Nat) → (Γ1 Γ2 : Ctx tv d n) →
    (∀ x : Fin n, Γ1.get x = Γ2.get x) → Γ1 = Γ2
  | 0, .empty, .empty, _ => rfl
  | _+1, .extend b1 Γ1, .extend b2 Γ2, h => by
      have h0 : b1 = b2 := h 0
      have ht : ∀ x : Fin _, Γ1.get x = Γ2.get x := fun x => h x.succ
      rw [h0, Ctx.ext _ Γ1 Γ2 ht]

/-- `CtxLe` is stable under consing a common entry. -/
theorem ctxLe_extend_cons {tv d n : Nat} {Γ1 Γ2 : Ctx tv d n} (h : CtxLe Γ1 Γ2)
    (e : CtxEntry tv d) : CtxLe (Ctx.extend e Γ1) (Ctx.extend e Γ2) := by
  intro x
  cases x using Fin.cases with
  | zero => exact ⟨rfl, rfl, modality_le_refl _⟩
  | succ j => exact h j

/-- The `v-lam` step of cons weakening: the closure body is weakened by `typing_weakening`,
    and the fresh entry takes `ClosureEntry` case 1 (unavailable inside the closure). -/
theorem typing_val_cons_vlam {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n} {r : Reg d} {mC : Modality} {a b : Ty tv d}
    {ebody : Expr tv d (n+1)} {m_arg_out : Modality}
    (HK : Kinding Δ a .type) (HCL : ClosureCtx r mC Γ_in Γ_bodyIn Γ_bodyOut Γ_out)
    (hbody : Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ Γ_bodyIn) ebody b
      (Ctx.extend ⟨a, m_arg_out, []⟩ Γ_bodyOut))
    (HDIS : m_arg_out.discharged = true) (HWA : a.wfAt r = true) (HWB : b.wfAt r = true)
    (eb : CtxEntry tv d) (heb : eb.loans = []) :
    Typing Δ (Ctx.extend eb Γ_in) (.lam r mC a (renTerm (liftRen Fin.succ) ebody))
      (.arrow r mC a b) (Ctx.extend eb Γ_out) := by
  let ezero : CtxEntry tv d := ⟨eb.ty, Modality.zero, []⟩
  have hΓ : ∀ x : Fin (n+1),
      (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (Ctx.extend ezero Γ_bodyIn)).get (liftRen Fin.succ x)
        = (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ Γ_bodyIn).get x := by
    intro x
    cases x using Fin.cases with
    | zero => simp only [liftRen_zero, ctx_get_zero]
    | succ j => simp only [liftRen_succ, ctx_get_succ]
  have hloans : ∀ z : Fin (n+2), (∀ x : Fin (n+1), liftRen Fin.succ x ≠ z) →
      ((Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (Ctx.extend ezero Γ_bodyIn)).get z).loans = [] := by
    intro z hz
    cases z using Fin.cases with
    | zero => exact absurd (by rw [liftRen_zero]) (hz 0)
    | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ j => exact absurd (by rw [liftRen_succ]) (hz j.succ)
  obtain ⟨Γ'bo, htb, wkb⟩ := typing_weakening hbody (n+2) (liftRen Fin.succ)
    (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) mC, []⟩ (Ctx.extend ezero Γ_bodyIn))
    (liftRen_inj (fun x y h => Fin.succ_inj.mp h)) hΓ hloans
  cases Γ'bo with
  | extend hd tl =>
    cases tl with
    | extend hd2 tl2 =>
      have hhd : hd = ⟨a, m_arg_out, []⟩ := by
        have h0 := wkb.img 0
        rw [liftRen_zero, ctx_get_zero, ctx_get_zero] at h0
        exact h0
      subst hhd
      have htl : tl2 = Γ_bodyOut := by
        apply Ctx.ext
        intro j
        have h := wkb.img j.succ
        rw [liftRen_succ] at h
        simpa only [ctx_get_succ] using h
      subst htl
      have hoff1 : ∀ x : Fin (n+1), liftRen Fin.succ x ≠ (Fin.succ 0 : Fin (n+2)) := by
        intro x hx
        cases x using Fin.cases with
        | zero =>
            rw [liftRen_zero] at hx
            exact Fin.succ_ne_zero (0 : Fin (n+1)) hx.symm
        | succ j =>
            rw [liftRen_succ] at hx
            exact Fin.succ_ne_zero j (Fin.succ_inj.mp hx)
      have hty2 : hd2.ty = eb.ty := by
        have h := wkb.offTy (Fin.succ 0 : Fin (n+2)) hoff1
        simpa only [ezero, Modality.zero, ctx_get_succ, ctx_get_zero] using h
      have hl2 : hd2.loans = eb.loans := by
        have h0 : hd2.loans = [] := by
          have h := wkb.offLoans (Fin.succ 0 : Fin (n+2)) hoff1
          simpa only [ezero, Modality.zero, ctx_get_succ, ctx_get_zero] using h
        rw [h0, heb]
      have hdis : hd2.mod.discharged = true := by
        have hlow : hd2.mod.lower = Lower.l0 := by
          have h := wkb.offLower (Fin.succ 0 : Fin (n+2)) hoff1
          simpa only [ezero, Modality.zero, ctx_get_succ, ctx_get_zero] using h
        simp only [Modality.discharged, hlow]
        rfl
      refine Typing.vLam HK ?_ htb HDIS HWA HWB
      intro x
      cases x using Fin.cases with
      | zero =>
          exact closureEntry_mk_case1 eb ezero hd2 eb rfl hty2 rfl heb.symm hl2 rfl hdis rfl rfl
      | succ j => exact HCL j

/-- **Cons weakening for value typings.** A value typing transports to the context extended by
    an arbitrary loan-free entry at the head, with the value shifted and the *same* entry in the
    output context.  Restricted to values (`s = .val`): expression rules such as `end-reg`,
    `borrow-local` or `with-alg-act` would rewrite the entry (`Ctx.cut` / `Ctx.popLocal`), and are
    therefore excluded; the body of a closure is handled by `typing_weakening` instead. -/
theorem typing_cons_val_aux {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ_in t a Γ_out → ∀ (e : CtxEntry tv d), e.loans = [] →
      Typing Δ (Ctx.extend e Γ_in) (renTerm Fin.succ t) a (Ctx.extend e Γ_out) := by
  intro s d n Γ_in Γ_out t a hs ht
  induction ht with
  | vVar hl hu =>
      intro e _
      exact Typing.vVar (by rw [ctx_get_succ]; exact hl) (by rw [ctx_get_succ]; exact hu)
  | vUnit => intro e _; exact Typing.vUnit
  | vPair _ _ ih1 ih2 => intro e he; exact Typing.vPair (ih1 rfl e he) (ih2 rfl e he)
  | vInl _ hk ih => intro e he; exact Typing.vInl (ih rfl e he) hk
  | vInr _ hk ih => intro e he; exact Typing.vInr (ih rfl e he) hk
  | vRoll _ ih => intro e he; exact Typing.vRoll (ih rfl e he)
  | vAlgAct hk => intro e _; exact Typing.vAlgAct hk
  | vAlgPass => intro e _; exact Typing.vAlgPass
  | tSub _ hle ih => intro e he; exact Typing.tSub (ih hs e he) (ctxLe_extend_cons hle e)
  | vLam HK HCL hbody HDIS HWA HWB =>
      intro eb heb
      exact typing_val_cons_vlam HK HCL hbody HDIS HWA HWB eb heb
  | _ => intro e _; cases hs

/-- **Cons weakening for value typings** (public form). -/
theorem typing_val_cons_weakening {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ Γ_in v a Γ_out) (e : CtxEntry tv d) (he : e.loans = []) :
    Typing Δ (Ctx.extend e Γ_in) (shiftVTerm v) a (Ctx.extend e Γ_out) :=
  typing_cons_val_aux rfl hv e he

/-- `SubstInv` survives consing a loan-free binder entry at the head (the value is shifted). -/
theorem SubstInv.extend {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a : Ty tv d}
    {m : Modality} {Γ_in Γ_mid : Ctx tv d n} (h : SubstInv Δ v a m Γ_in Γ_mid)
    (e : CtxEntry tv d) (he : e.loans = []) :
    SubstInv Δ (shiftVTerm v) a m (Ctx.extend e Γ_in) (Ctx.extend e Γ_mid) where
  hv := typing_val_cons_weakening h.hv e he
  hlower := by
    intro hl z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => exact h.hlower hl j
  hupper := by
    intro hu z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => exact h.hupper hu j
  hzero := by
    intro hu
    rw [h.hzero hu]

/-- `SubstInv` survives a lexical region shift. -/
theorem SubstInv.shiftR {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {v : Val tv d n} {a : Ty tv d}
    {m : Modality} {Γ_in Γ_mid : Ctx tv d n} (h : SubstInv Δ v a m Γ_in Γ_mid) :
    SubstInv Δ (shiftRTerm v) a.shiftR m (Ctx.shiftR Γ_in) (Ctx.shiftR Γ_mid) where
  hv := typing_shiftReg h.hv
  hlower := by
    intro hl z
    have hz := h.hlower hl z
    show ((Ctx.shiftR Γ_in).get z).mod.lower = ((Ctx.shiftR Γ_mid).get z).mod.lower
    rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR_lower, entryShiftR_lower, hz]
  hupper := by
    intro hu z
    have hz := h.hupper hu z
    show ((Ctx.shiftR Γ_mid).get z).mod.upper = ((Ctx.shiftR Γ_in).get z).mod.upper
    rw [ctx_shiftR_get, ctx_shiftR_get]
    exact hz
  hzero := by
    intro hu
    rw [h.hzero hu]

/-- Delete the context entry at position `j`.  Together with `Ctx.ins` this decomposes *any*
    intermediate context `Γ : Ctx tv d (n+1)` as `Ctx.ins n (Ctx.del n Γ j) j (Γ.get j)`, which is
    what makes the substitution induction go through without extra `ins`-preservation lemmas. -/
def Ctx.del {tv d : Nat} : (n : Nat) → Ctx tv d (n+1) → Fin (n+1) → Ctx tv d n
  | 0, _, _ => .empty
  | n+1, .extend e Γ, j => Fin.cases Γ (fun k => .extend e (Ctx.del n Γ k)) j

/-- Re-inserting the entry deleted at `j` recovers the context. -/
theorem Ctx.ins_del {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d (n+1)) (j : Fin (n+1)),
      Ctx.ins n (Ctx.del n Γ j) j (Γ.get j) = Γ
  | 0, .extend b .empty, j => by
      have hj : j = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      rfl
  | n+1, .extend e Γ, j => by
      cases j using Fin.cases with
      | zero => rw [Ctx.ins_zero]; rfl
      | succ k =>
          show Ctx.ins (n+1) (Ctx.extend e (Ctx.del n Γ k)) k.succ (Γ.get k)
              = Ctx.extend e Γ
          rw [Ctx.ins_cons_succ, Ctx.ins_del n Γ k]

/-- Deleting the entry just inserted at `j` recovers the original context. -/
theorem Ctx.del_ins {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d n) (j : Fin (n+1)) (b : CtxEntry tv d),
      Ctx.del n (Ctx.ins n Γ j b) j = Γ
  | 0, .empty, _, _ => rfl
  | n+1, .extend e Γ, j, b => by
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact congrArg (Ctx.extend e) (Ctx.del_ins n Γ k b)

/-- Reading the deleted context below the deletion point. -/
theorem Ctx.del_get_left {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d (n+1)) (j : Fin (n+1)) (k : Fin n),
      k.val < j.val → (Ctx.del n Γ j).get k = Γ.get k.castSucc
  | 0, _, _, k, _ => Fin.elim0 k
  | n+1, .extend e Γ, j, k, hk => by
      cases j using Fin.cases with
      | zero => exact absurd hk (Nat.not_lt_zero k.val)
      | succ i =>
          cases k using Fin.cases with
          | zero => rfl
          | succ k' => exact Ctx.del_get_left n Γ i k' (by simpa using hk)

/-- Reading the deleted context at or above the deletion point. -/
theorem Ctx.del_get_right {tv d : Nat} :
    ∀ (n : Nat) (Γ : Ctx tv d (n+1)) (j : Fin (n+1)) (k : Fin n),
      ¬ k.val < j.val → (Ctx.del n Γ j).get k = Γ.get k.succ
  | 0, _, _, k, _ => Fin.elim0 k
  | n+1, .extend e Γ, j, k, hk => by
      cases j using Fin.cases with
      | zero => rfl
      | succ i =>
          cases k using Fin.cases with
          | zero => exact absurd (Nat.succ_pos i.val) hk
          | succ k' => exact Ctx.del_get_right n Γ i k' (by simpa using hk)

end Irinquia.Proofs
