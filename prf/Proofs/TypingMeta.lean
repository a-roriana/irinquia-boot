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
  | tAbsurd h hs ih =>
      intro d' ρ hρ; exact Typing.tAbsurd (ih d' ρ hρ) (ctxSameShape_ren ρ hs)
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
  | tAbsurd REC HS =>
      rename_i d n Γ_in Γ_mid Γ_out v a IH
      intro m ρ Γ'_in hinj hΓ hloans
      obtain ⟨Γ'_mid, htm, wkm⟩ := IH m ρ Γ'_in hinj hΓ hloans
      refine ⟨ctxWkOut ρ Γ'_in Γ_out, ?_, ctxWk_out hinj hloans⟩
      refine Typing.tAbsurd htm ?_
      intro x'
      by_cases himg : ∃ x : Fin n, ρ x = x'
      · obtain ⟨x, hx⟩ := himg
        subst hx
        rw [ctxWkOut_get_image hinj Γ'_in Γ_out x, wkm.img x]
        exact HS x
      · have hz : ∀ x : Fin n, ρ x ≠ x' := fun x hc => himg ⟨x, hc⟩
        rw [ctxWkOut_get_off Γ'_in Γ_out hz]
        exact ⟨(wkm.offTy x' hz).symm, (hloans x' hz).trans (wkm.offLoans x' hz).symm⟩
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
  | _, _, _, _, _, _, ρ, .inl v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .inr v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .roll v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .val v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .app v1 v2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v1, hasFreeVar_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .letIn e1 e2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) e1, hasFreeVar_renTermR (Reg.liftRen ρ) e2]
  | _, _, _, _, _, _, ρ, .split v e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .case v e1 e2 => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e1, hasFreeVar_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .unroll v e => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v, hasFreeVar_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .fix v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .absurd v => by simp only [renTermR, hasFreeVar]; rw [hasFreeVar_renTermR (ρ) v]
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
  | _, _, _, _, _, _, ρ, .inl v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .inr v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .roll v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, .val v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .app v1 v2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v1, notBorrowedTerm_renTermR (ρ) v2]
  | _, _, _, _, _, _, ρ, .letIn e1 e2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) e1, notBorrowedTerm_renTermR (Reg.liftRen ρ) e2]
  | _, _, _, _, _, _, ρ, .split v e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .case v e1 e2 => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e1, notBorrowedTerm_renTermR (ρ) e2]
  | _, _, _, _, _, _, ρ, .unroll v e => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v, notBorrowedTerm_renTermR (ρ) e]
  | _, _, _, _, _, _, ρ, .fix v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
  | _, _, _, _, _, _, ρ, .absurd v => by simp only [renTermR, notBorrowedTerm]; rw [notBorrowedTerm_renTermR (ρ) v]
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
  | _, _, _, _, .inl v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .inr v => by rw [subTerm, subTerm_varTerm v]
  | _, _, _, _, .roll v => by rw [subTerm, subTerm_varTerm v]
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
  | _, _, _, _, .absurd v => by rw [subTerm, subTerm_varTerm v]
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
  | _, _, _, _, _, z, x, ρ, .inl v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .inr v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .roll v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .val v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .app v1 v2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v1 (h), hasFreeVar_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .letIn e1 e2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) e1 (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .split v e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .case v e1 e2, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .unroll v e, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h), hasFreeVar_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .fix v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .absurd v, h => by simp only [renTerm, hasFreeVar]; rw [hasFreeVar_renTerm (z := z) (x := x) (ρ) v (h)]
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
  | _, _, _, _, _, z, x, ρ, .inl v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .inr v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .roll v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, x, ρ, .val v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .app v1 v2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v1 (h), notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v2 (h)]
  | _, _, _, _, _, z, x, ρ, .letIn e1 e2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) e1 (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .split v e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ.succ) (x := x.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_iff (liftRen_iff (h)))]
  | _, _, _, _, _, z, x, ρ, .case v e1 e2, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e1 (liftRen_iff (h)), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e2 (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .unroll v e, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h), notBorrowedTerm_renTerm (z := z.succ) (x := x.succ) (liftRen (ρ)) e (liftRen_iff (h))]
  | _, _, _, _, _, z, x, ρ, .fix v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
  | _, _, _, _, _, z, x, ρ, .absurd v, h => by simp only [renTerm, notBorrowedTerm]; rw [notBorrowedTerm_renTerm (z := z) (x := x) (ρ) v (h)]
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
  | _, _, _, _, _, z, ρ, .inl v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .inr v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .roll v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .algPass _ _ _ _, _ => rfl
  | _, _, _, _, _, z, ρ, .algAct _ _ _ _ _, _ => rfl
  | _, _, _, _, _, z, ρ, .val v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .app v1 v2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v1 (h), hasFreeVar_renTerm_none (z := z) (ρ) v2 (h)⟩
  | _, _, _, _, _, z, ρ, .letIn e1 e2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) e1 (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e2 (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .split v e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ.succ) (liftRen (liftRen (ρ))) e (liftRen_ne_succ (liftRen_ne_succ (h)))⟩
  | _, _, _, _, _, z, ρ, .case v e1 e2, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e1 (liftRen_ne_succ (h))⟩, hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e2 (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .unroll v e, h => by simp only [renTerm, hasFreeVar, Bool.or_eq_false_iff]; exact ⟨hasFreeVar_renTerm_none (z := z) (ρ) v (h), hasFreeVar_renTerm_none (z := z.succ) (liftRen (ρ)) e (liftRen_ne_succ (h))⟩
  | _, _, _, _, _, z, ρ, .fix v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
  | _, _, _, _, _, z, ρ, .absurd v, h => by simp only [renTerm, hasFreeVar]; exact hasFreeVar_renTerm_none (z := z) (ρ) v (h)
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
  | _, _, _, _, _, _, ρ, σ, .inl v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .inr v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .roll v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .algPass _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, σ, .algAct _ _ _ _ _ => rfl
  | _, _, _, _, _, _, ρ, σ, .val v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .app v1 v2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v1, renTermR_renTerm (ρ) (σ) v2]
  | _, _, _, _, _, _, ρ, σ, .letIn e1 e2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) e1, renTermR_renTerm (Reg.liftRen (ρ)) (liftRen (σ)) e2]
  | _, _, _, _, _, _, ρ, σ, .split v e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (liftRen (σ))) e]
  | _, _, _, _, _, _, ρ, σ, .case v e1 e2 => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (σ)) e1, renTermR_renTerm (ρ) (liftRen (σ)) e2]
  | _, _, _, _, _, _, ρ, σ, .unroll v e => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v, renTermR_renTerm (ρ) (liftRen (σ)) e]
  | _, _, _, _, _, _, ρ, σ, .fix v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
  | _, _, _, _, _, _, ρ, σ, .absurd v => by simp only [renTerm, renTermR]; rw [renTermR_renTerm (ρ) (σ) v]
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

/-! ## S-5a — local type preservation and context-entry modality monotonicity

These are the building blocks of the substitution induction that `Proofs/FaithfulBridge.lean`
owns privately (`typing_out_ty` there cannot be imported here without an import cycle), together
with the entry-level modality facts that the `vLam` closure case of the main induction needs.
`Upper.le` is the permission preorder `u0 < u1 < uomega`; a typing never *raises* an entry's
permission bound, which is what makes the erased-gap analysis go through. -/

/-- `Upper.le` is reflexive. -/
theorem upper_le_refl (u : Upper) : Upper.le u u = true := by
  cases u <;> rfl

/-- `Upper.le u u0` forces `u = u0`. -/
theorem upper_eq_u0_of_le {u : Upper} (h : Upper.le u .u0 = true) : u = .u0 := by
  cases u <;> simp_all [Upper.le]

/-- Entry types read one binder in. -/
theorem extend_ty {tv d n : Nat} (b : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b Γ).get z.succ).ty = (Γ.get z).ty := by
  rw [ctx_get_succ]

/-- Entry types read two binders in. -/
theorem extend2_ty {tv d n : Nat} (b2 b1 : CtxEntry tv d) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b2 (Ctx.extend b1 Γ)).get z.succ.succ).ty = (Γ.get z).ty := by
  rw [ctx_get_succ, ctx_get_succ]

/-- Entry types read one binder in, across a region shift. -/
theorem extend_shiftR_ty {tv d n : Nat} (b : CtxEntry tv (d+1)) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.extend b (Ctx.shiftR Γ)).get z.succ).ty = (Γ.get z).ty.shiftR := by
  rw [ctx_get_succ, ctx_shiftR_get]
  rfl

/-- Recording a loan never changes an entry's type. -/
theorem addLoan_ty {tv d : Nat} : ∀ (n : Nat) (Γ : Ctx tv d n) (x : Fin n) (l : Loan d)
    (z : Fin n), ((Ctx.addLoan Γ x l).get z).ty = (Γ.get z).ty
  | 0, .empty, x, _, z => Fin.elim0 z
  | n+1, .extend b Γ, x, l, z => by
      cases z using Fin.cases with
      | zero =>
          cases x using Fin.cases with
          | zero => rfl
          | succ _ => rfl
      | succ k =>
          cases x using Fin.cases with
          | zero => rfl
          | succ j => exact addLoan_ty n Γ j l k

/-- Entry types after `addLoan` under a region shift, read one binder in. -/
theorem extend_addLoan_shiftR_ty {tv d n : Nat} (b : CtxEntry tv (d+1))
    (Γ : Ctx tv d n) (x : Fin n) (l : Loan (d+1)) (z : Fin n) :
    ((Ctx.extend b ((Ctx.shiftR Γ).addLoan x l)).get z.succ).ty = (Γ.get z).ty.shiftR := by
  rw [ctx_get_succ, addLoan_ty, ctx_shiftR_get]
  rfl

/-- The entry-level type action of `popLocal`. -/
theorem entryPop_ty {tv d : Nat} (b : CtxEntry tv (d+1)) :
    (entryPop b).ty = b.ty.strengthen.getD .unit := rfl

/-- **Type preservation.** A typing leaves every entry's type untouched. -/
theorem typing_out_ty {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ t a Γ_out) : ∀ z : Fin n, (Γ_out.get z).ty = (Γ.get z).ty := by
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ x m'
      intro z
      by_cases hxz : x = z
      · subst hxz; rw [ctx_setMod_get_self]
      · rw [ctx_setMod_get_ne _ Γ hxz]
  | vUnit => intro z; rfl
  | vPair _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | vInl _ _ ih => intro z; exact ih z
  | vInr _ _ ih => intro z; exact ih z
  | vLam hk hcl hb hdis hwa hwb ih =>
      intro z
      obtain ⟨-, -, h3, -⟩ := hcl z
      exact h3
  | tVal _ ih => intro z; exact ih z
  | tApp _ _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      rw [extend_shiftR_ty] at hb
      rw [hb, ty_strengthen_shiftR]
      exact ih1 z
  | tSplit h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro z
      have hb := ih2 z.succ.succ
      rw [extend2_ty] at hb
      exact hb.trans (ih1 z)
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tFix _ ih => intro z; exact ih z
  | tAbsurd _ hs ih => intro z; exact (hs z).1.trans (ih z)
  | tBorrowLocal hcan hb hdis hls hstr ih =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hbody := ih z.succ
      rw [extend_addLoan_shiftR_ty] at hbody
      rw [extend_ty] at hbody
      rw [hbody, ty_strengthen_shiftR]
      rfl
  | tBorrowOuter hwf hcan hb hdis ih =>
      intro z
      have hbody := ih z.succ
      rw [extend_ty] at hbody
      rw [extend_ty] at hbody
      rw [addLoan_ty] at hbody
      exact hbody
  | tEndReg hsurv hb ih =>
      intro z
      have h := ih z
      rw [ctx_cut_get, entryCut_ty] at h
      exact h
  | tNew _ _ _ _ ih => intro z; exact ih z
  | tGet _ _ _ _ ih => intro z; exact ih z
  | tReplace _ _ _ ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tReborrow _ _ _ _ _ ih => intro z; exact ih z
  | tReborrowNested _ _ _ _ _ _ _ ih => intro z; exact ih z
  | tToDyn _ ih => intro z; exact ih z
  | tProjRefFst _ ih => intro z; exact ih z
  | tProjRefSnd _ ih => intro z; exact ih z
  | tSplitRef h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro z
      have hb := ih2 z.succ.succ
      rw [extend2_ty] at hb
      exact hb.trans (ih1 z)
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | tWithAlgAct hproto h1 hle hup h2 hdis hls hstr ih1 ih2 =>
      intro z
      rw [ctx_popLocal_get, entryPop_ty]
      have hbody := ih2 z.succ
      rw [extend_ty] at hbody
      rw [extend_shiftR_ty] at hbody
      rw [hbody, ty_strengthen_shiftR]
      exact ih1 z
  | vRoll _ ih => intro z; exact ih z
  | tUnroll h1 h2 hdis ih1 ih2 =>
      intro z
      have hb := ih2 z.succ
      rw [extend_ty] at hb
      exact hb.trans (ih1 z)
  | vAlgAct hk => intro z; rfl
  | vAlgPass => intro z; rfl
  | tResume h1 h2 h3 h4 h5 hvK hv ih1 ih2 => intro z; exact (ih2 z).trans (ih1 z)
  | tSub _ hle ih => intro z; exact (hle z).1.trans (ih z)

/-- A closure's leftover entry never gains permissions over its captured entry. -/
theorem closureEntry_out_upper_le {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    Upper.le bOut.mod.upper bIn.mod.upper = true := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨-, hb⟩ | ⟨-, -, hm⟩
  · rw [hb]; exact upper_le_refl _
  · rcases mC with ⟨ml, mu⟩
    rcases bIn with ⟨ty, md, ls⟩
    rcases md with ⟨l, u⟩
    cases mu <;> cases ml <;> cases u <;> cases l <;> simp_all [Upper.le]

/-- The body-context entry of a closure never gains permissions over the captured entry. -/
theorem closureEntry_bodyIn_upper_le {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    Upper.le bBodyIn.mod.upper bIn.mod.upper = true := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, -⟩ | ⟨-, -, hm⟩
  · rw [hb]; rfl
  · rcases mC with ⟨ml, mu⟩
    rcases bIn with ⟨ty, md, ls⟩
    rcases md with ⟨l, u⟩
    cases mu <;> cases ml <;> cases u <;> cases l <;> simp_all [Upper.le]

/-- Consuming a variable never raises its permission bound. -/
theorem use_upper_le {m m' : Modality} (h : Modality.use m = some m') :
    Upper.le m'.upper m.upper = true := by
  obtain ⟨l, u⟩ := m
  cases u <;> simp only [Modality.use] at h
  · exact absurd h (by simp)
  · rw [Option.some.injEq] at h; subst h; rfl
  · rw [Option.some.injEq] at h; subst h; rfl

/-- **Value typings never raise an entry's permission bound.**  (Expression rules are excluded:
    `tAbsurd` resets leftover modalities through `CtxSameShape`, so the statement is genuinely
    value-restricted.) -/
theorem typing_val_upper_mono {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ t a Γ_out →
      ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ.get z).mod.upper = true := by
  intro s d n Γ Γ_out t a hs ht
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ0 x m'
      intro z
      by_cases hxz : x = z
      · subst hxz
        rw [ctx_setMod_get_self]
        exact use_upper_le hu
      · rw [ctx_setMod_get_ne _ Γ0 hxz]
        exact upper_le_refl _
  | vUnit => intro z; exact upper_le_refl _
  | vPair _ _ ih1 ih2 => intro z; exact upper_le_trans _ _ _ (ih2 rfl z) (ih1 rfl z)
  | vInl _ _ ih => intro z; exact ih rfl z
  | vInr _ _ ih => intro z; exact ih rfl z
  | vLam hk hcl hb hdis hwa hwb ih => intro z; exact closureEntry_out_upper_le (hcl z)
  | vRoll _ ih => intro z; exact ih rfl z
  | vAlgAct hk => intro z; exact upper_le_refl _
  | vAlgPass => intro z; exact upper_le_refl _
  | tSub _ hle ih =>
      intro z
      have h := ih hs z
      have hle' := (hle z).2.2
      simp only [Modality.le, Bool.and_eq_true] at hle'
      exact upper_le_trans _ _ _ hle'.2 h
  | _ => intro z; cases hs

/-- Lifted substitutions agree off the lifted index, given agreement off the original index. -/
theorem liftSubTerm_congr {tv d n m : Nat} {σ τ : Fin n → Val tv d m} {j : Fin n}
    (h : ∀ k : Fin n, k ≠ j → σ k = τ k) :
    ∀ k : Fin (n+1), k ≠ j.succ → liftSubTerm σ k = liftSubTerm τ k := by
  intro k hk
  cases k using Fin.cases with
  | zero => rfl
  | succ k' =>
      have hne : k' ≠ j := fun hc => hk (by rw [hc])
      show shiftVTerm (σ k') = shiftVTerm (τ k')
      rw [h k' hne]

/-- Region- and value-binder-lifted substitutions agree off the lifted index. -/
theorem liftSubTermR_congr {tv d n m : Nat} {σ τ : Fin n → Val tv d m} {j : Fin n}
    (h : ∀ k : Fin n, k ≠ j → σ k = τ k) :
    ∀ k : Fin (n+1), k ≠ j.succ → liftSubTermR σ k = liftSubTermR τ k := by
  intro k hk
  cases k using Fin.cases with
  | zero => rfl
  | succ k' =>
      have hne : k' ≠ j := fun hc => hk (by rw [hc])
      show shiftRTerm (shiftVTerm (σ k')) = shiftRTerm (shiftVTerm (τ k'))
      rw [h k' hne]

/-- Boolean equality of `Nat`s is `false` only on distinct numbers (constructive companion of
    `beq_val_false`, which goes the other way). -/
theorem ne_of_beq_val_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro hc
  have h1 : (a == b) = true := by
    show a.beq b = true
    rw [Nat.beq_eq]
    exact hc
  rw [h1] at h
  exact Bool.noConfusion h

/-- **Substitution is insensitive to the image of an absent variable.**  If the variable `j` has no
    free occurrence in `t`, then `subTerm` does not depend on `σ j` at all.  This is the bridge
    between a syntactic absence proof and the `renTerm`-based (weakening) transport. -/
theorem subTerm_congr : ∀ {s : TermSort} {tv d n m : Nat} (t : Term s tv d n)
    (j : Fin n) (σ τ : Fin n → Val tv d m),
    hasFreeVar j t = false → (∀ k : Fin n, k ≠ j → σ k = τ k) → subTerm σ t = subTerm τ t
  | _, _, _, _, _, .var x, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar] at h0
      have hne : x ≠ j := fun hc => ne_of_beq_val_false h0 (congrArg Fin.val hc)
      simp only [subTerm]
      exact hagree x hne
  | _, _, _, _, _, .unit, _, _, _, _, _ => rfl
  | _, _, _, _, _, .loc _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, .algPass _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, .algAct _ _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, .lam _ _ _ e, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr e j.succ (liftSubTerm σ) (liftSubTerm τ) h0 (liftSubTerm_congr hagree)]
  | _, _, _, _, _, .pair v1 v2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v1 j σ τ h1 hagree, subTerm_congr v2 j σ τ h2 hagree]
  | _, _, _, _, _, .inl v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .inr v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .roll v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .val v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .app v1 v2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v1 j σ τ h1 hagree, subTerm_congr v2 j σ τ h2 hagree]
  | _, _, _, _, _, .letIn e1 e2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr e1 j σ τ h1 hagree,
        subTerm_congr e2 j.succ (liftSubTermR σ) (liftSubTermR τ) h2 (liftSubTermR_congr hagree)]
  | _, _, _, _, _, .split v e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v j σ τ h1 hagree,
        subTerm_congr e j.succ.succ (liftSubTerm (liftSubTerm σ)) (liftSubTerm (liftSubTerm τ)) h2
          (liftSubTerm_congr (liftSubTerm_congr hagree))]
  | _, _, _, _, _, .case v e1 e2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v j σ τ h1 hagree,
        subTerm_congr e1 j.succ (liftSubTerm σ) (liftSubTerm τ) h2 (liftSubTerm_congr hagree),
        subTerm_congr e2 j.succ (liftSubTerm σ) (liftSubTerm τ) h3 (liftSubTerm_congr hagree)]
  | _, _, _, _, _, .unroll v e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v j σ τ h1 hagree,
        subTerm_congr e j.succ (liftSubTerm σ) (liftSubTerm τ) h2 (liftSubTerm_congr hagree)]
  | _, _, _, _, _, .fix v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .absurd v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .borrowLocal bk y e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨hne', hfv⟩ := h0
      have hne : y ≠ j := fun hc => ne_of_beq_val_false hne' (congrArg Fin.val hc)
      have ih := subTerm_congr e j.succ (liftSubTermR σ) (liftSubTermR τ) hfv
        (liftSubTermR_congr hagree)
      simp only [subTerm]
      rw [hagree y hne, ih]
  | _, _, _, _, _, .borrowOuter r bk y e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨hne', hfv⟩ := h0
      have hne : y ≠ j := fun hc => ne_of_beq_val_false hne' (congrArg Fin.val hc)
      have ih := subTerm_congr e j.succ (liftSubTerm σ) (liftSubTerm τ) hfv
        (liftSubTerm_congr hagree)
      simp only [subTerm]
      rw [hagree y hne, ih]
  | _, _, _, _, _, .endReg _ e, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr e j σ τ h0 hagree]
  | _, _, _, _, _, .refNew _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .get v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .replace v1 v2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v1 j σ τ h1 hagree, subTerm_congr v2 j σ τ h2 hagree]
  | _, _, _, _, _, .reborrow _ _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .reborrowNested _ _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .toDyn _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .projRef _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .splitRef v e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v j σ τ h1 hagree,
        subTerm_congr e j.succ.succ (liftSubTerm (liftSubTerm σ)) (liftSubTerm (liftSubTerm τ)) h2
          (liftSubTerm_congr (liftSubTerm_congr hagree))]
  | _, _, _, _, _, .caseRef v e1 e2, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr v j σ τ h1 hagree,
        subTerm_congr e1 j.succ (liftSubTerm σ) (liftSubTerm τ) h2 (liftSubTerm_congr hagree),
        subTerm_congr e2 j.succ (liftSubTerm σ) (liftSubTerm τ) h3 (liftSubTerm_congr hagree)]
  | _, _, _, _, _, .withAlgPass _ vAlg e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr vAlg j σ τ h1 hagree,
        subTerm_congr e j.succ (liftSubTerm σ) (liftSubTerm τ) h2 (liftSubTerm_congr hagree)]
  | _, _, _, _, _, .withAlgAct _ vAlg e, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr vAlg j σ τ h1 hagree,
        subTerm_congr e j.succ (liftSubTermR σ) (liftSubTermR τ) h2 (liftSubTermR_congr hagree)]
  | _, _, _, _, _, .resume vK _ v, j, σ, τ, h0, hagree => by
      simp only [hasFreeVar, Bool.or_eq_false_iff] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [subTerm]
      rw [subTerm_congr vK j σ τ h1 hagree, subTerm_congr v j σ τ h2 hagree]

/-! ### S-5a finding — why the erased-gap case cannot be discharged by vacuity alone

The natural companion statement

  `Typing Δ Γ t a Γ_out → (Γ.get j).mod.upper = .u0 → hasFreeVar j t = false`

is **not** derivable on this rule set.  The induction needs the erased entry to stay erased along
the chain of leftover contexts, i.e. the upper-bound monotonicity of `typing_val_upper_mono` at
every step.  Every rule preserves it except `tAbsurd`, whose leftover context is only related to
the intermediate one by `CtxSameShape` — and `CtxSameShape` fixes entry *types* and *loans* only,
leaving every `mod` unconstrained.  Hence in `let (absurd v) e₂` the leftover context may carry
e.g. `⟨.l1, .uomega⟩` at position `j` although the input carried `⟨.l0, .u0⟩` there, and `e₂` is
free to use that variable; `hasFreeVar j t` is then `true`.

So the erased (`m.upper = .u0`) case cannot be closed by "the substitution is vacuous + weakening".
What *is* available and proved here: the substitution insensitivity `subTerm_congr` (an absent
variable's image is irrelevant) and the entry-level monotonicity lemmas, which is everything the
`m.upper ≠ .u0` branches of the main induction need. -/

/-! ## S-5b — the modality shape of a value typing

A value typing never raises an entry's permission bound (`typing_val_upper_mono`), and in fact the
*only* ways it may touch an entry's modality are:

* `vVar` consumes the entry once: `Modality.use m = some m'`;
* `tSub` weakens leftovers: `Modality.le m m'`;
* the `vLam` closure rewrites each captured entry either identically or by exactly one
  `Modality.use` (`closureEntry_out_mod`).

So every reachable modality has the normal form *at most one `use`, then at most one `le`*, which
is the Bool predicate `modStep`.  Being Bool-valued makes every closure property of the relation a
closed `decide` obligation, and it is exactly what the closure / transport step of the substitution
induction consumes. -/

/-- `Modality.le` never raises the permission bound. -/
theorem modality_le_upper {a b : Modality} (h : Modality.le a b = true) :
    Upper.le b.upper a.upper = true := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  revert h
  cases al <;> cases au <;> cases bl <;> cases bu <;> intro h <;>
    first | (exfalso; revert h; decide) | decide

/-- `Modality.le` either keeps the obligation or is only available from an `uomega` source. -/
theorem modality_le_lower {a b : Modality} (h : Modality.le a b = true) :
    b.lower = a.lower ∨ a.upper = .uomega := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  revert h
  cases al <;> cases au <;> cases bl <;> cases bu <;> intro h <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert h; decide)

/-- The two possible outcomes of consuming an entry. -/
theorem modality_use_cases {m m' : Modality} (h : Modality.use m = some m') :
    (m.upper = .u1 ∧ m' = ⟨.l0, .u0⟩) ∨ (m.upper = .uomega ∧ m' = ⟨.l0, .uomega⟩) := by
  obtain ⟨l, u⟩ := m
  cases u <;> simp only [Modality.use] at h
  · exact absurd h (by simp)
  · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

/-- Entry-modality reachability under a value typing: at most one consumption step followed by at
    most one leftover weakening. -/
def modStep (m m' : Modality) : Bool :=
  Modality.le m m' ||
  ((Modality.use m == some (⟨.l0, .u0⟩ : Modality)) && Modality.le ⟨.l0, .u0⟩ m') ||
  ((Modality.use m == some (⟨.l0, .u1⟩ : Modality)) && Modality.le ⟨.l0, .u1⟩ m') ||
  ((Modality.use m == some (⟨.l0, .uomega⟩ : Modality)) && Modality.le ⟨.l0, .uomega⟩ m')

/-- Every modality reaches itself. -/
theorem mod_step_refl (m : Modality) : modStep m m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

/-- A consumption step is a `modStep`. -/
theorem mod_step_of_use {m m' : Modality} (h : Modality.use m = some m') :
    modStep m m' = true := by
  obtain ⟨l, u⟩ := m
  cases u <;> simp only [Modality.use] at h
  · exact absurd h (by simp)
  · have hm' : m' = ⟨.l0, .u0⟩ := (Option.some.inj h).symm
    subst hm'
    cases l <;> decide
  · have hm' : m' = ⟨.l0, .uomega⟩ := (Option.some.inj h).symm
    subst hm'
    cases l <;> decide

/-- A leftover weakening is a `modStep`. -/
theorem mod_step_of_le {m m' : Modality} (h : Modality.le m m' = true) :
    modStep m m' = true := by
  obtain ⟨al, au⟩ := m
  obtain ⟨bl, bu⟩ := m'
  revert h
  cases al <;> cases au <;> cases bl <;> cases bu <;> decide

/-- `modStep` is stable under a trailing leftover weakening. -/
theorem mod_step_le_right {a b c : Modality} (h : modStep a b = true)
    (hle : Modality.le b c = true) : modStep a c = true := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  obtain ⟨cl, cu⟩ := c
  revert h hle
  cases al <;> cases au <;> cases bl <;> cases bu <;> cases cl <;> cases cu <;> decide

/-- `modStep` is stable under a trailing consumption step. -/
theorem mod_step_use_right {a b c : Modality} (h : modStep a b = true)
    (huse : Modality.use b = some c) : modStep a c = true := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  obtain ⟨cl, cu⟩ := c
  revert h huse
  cases al <;> cases au <;> cases bl <;> cases bu <;> cases cl <;> cases cu <;> decide

/-- `modStep` is transitive. -/
theorem mod_step_trans {a b c : Modality} (h1 : modStep a b = true) (h2 : modStep b c = true) :
    modStep a c = true := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  obtain ⟨cl, cu⟩ := c
  revert h1 h2
  cases al <;> cases au <;> cases bl <;> cases bu <;> cases cl <;> cases cu <;> decide

/-- A closure's leftover modality either is the captured one or is its single-use normal form. -/
theorem closureEntry_out_mod {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    bOut.mod = bIn.mod ∨ Modality.use bIn.mod = some bOut.mod := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨-, hb⟩ | ⟨-, -, hm⟩
  · exact Or.inl hb
  · rcases mC with ⟨ml, mu⟩
    rcases bIn with ⟨ty, md, ls⟩
    rcases md with ⟨l, u⟩
    cases mu <;> cases ml <;> cases u <;> cases l <;> simp_all [Modality.use]

/-- A closure's body-context modality either is the captured one or is fully discharged. -/
theorem closureEntry_bodyIn_mod {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    bBodyIn.mod = bIn.mod ∨ bBodyIn.mod.lower = .l0 := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, -⟩ | ⟨-, -, hm⟩
  · rw [hb]; exact Or.inr rfl
  · rcases mC with ⟨ml, mu⟩
    rcases bIn with ⟨ty, md, ls⟩
    rcases md with ⟨l, u⟩
    cases mu <;> cases ml <;> cases u <;> cases l <;> simp_all

/-- **The modality shape invariant of value typings.** -/
theorem typing_val_mod_step {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ t a Γ_out →
      ∀ z : Fin n, modStep (Γ.get z).mod (Γ_out.get z).mod = true := by
  intro s d n Γ Γ_out t a hs ht
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ0 x m'
      intro z
      by_cases hxz : x = z
      · subst hxz
        rw [ctx_setMod_get_self]
        exact mod_step_of_use hu
      · rw [ctx_setMod_get_ne _ Γ0 hxz]
        exact mod_step_refl _
  | vUnit => intro z; exact mod_step_refl _
  | vPair _ _ ih1 ih2 => intro z; exact mod_step_trans (ih1 rfl z) (ih2 rfl z)
  | vInl _ _ ih => intro z; exact ih rfl z
  | vInr _ _ ih => intro z; exact ih rfl z
  | vLam hk hcl hb hdis hwa hwb ih =>
      intro z
      rcases closureEntry_out_mod (hcl z) with h | h
      · rw [h]; exact mod_step_refl _
      · exact mod_step_of_use h
  | vRoll _ ih => intro z; exact ih rfl z
  | vAlgAct hk => intro z; exact mod_step_refl _
  | vAlgPass => intro z; exact mod_step_refl _
  | tSub _ hle ih => intro z; exact mod_step_le_right (ih hs z) (hle z).2.2
  | _ => intro z; cases hs

/-! ## S-5c — the same-index modality morphism for context transport

`modStep` (S-5b) records the forward modality action of a value typing.  Transporting a *whole*
typing along a context morphism needs a relation stable under every context operation the rules
perform (`Ctx.extend`, `Ctx.shiftR`, `Ctx.cut`, `Ctx.popLocal`, `Ctx.addLoan`), so it must

* leave dead entries (`upper = u0`) unconstrained — `Ctx.cut` rewrites their obligation away and
  nothing in a derivation can observe them;
* otherwise demand that the source modality is literally the same, or an earlier `modStep` state
  that is still alive.

`modWk` is that relation; `CtxWkMod` lifts it entrywise. -/

/-- Killed-entry modality (the `Ctx.cut` action on non-surviving entries). -/
def killMod (m : Modality) : Modality := ⟨m.lower, .u0⟩

/-- Modality morphism for same-index context transport.

`m₁` is an *earlier* state of `m`:
* if `m` is erased (`upper = u0`) there is no constraint on `m₁`, except that a discharged (`l0`)
  leftover stays discharged — the `borrow`/`let` rules require their leftover head entry to be
  discharged, and `Ctx.cut` only ever kills obligations;
* otherwise `m₁` is literally `m`, or an earlier live `modStep` state. -/
def modWk (m₁ m : Modality) : Bool :=
  (!m.discharged || m₁.discharged) &&
  ((m.upper == .u0) || ((m₁ == m) || (modStep m₁ m && (m₁.upper != .u0))))

/-- A dead, undischarged modality imposes no constraint. -/
theorem mod_wk_of_dead {m₁ m : Modality} (h : m.upper = .u0) (hl : m.lower = .l1) :
    modWk m₁ m = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert h hl
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> (intro h hl; first
    | (exfalso; revert h; decide)
    | (exfalso; revert hl; decide)
    | decide)

/-- Every modality is a morphism of itself. -/
theorem mod_wk_refl (m : Modality) : modWk m m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

/-- A live target forces a live `modStep` source and preserves discharge. -/
theorem mod_wk_alive {m₁ m : Modality} (h : modWk m₁ m = true) (hm : m.upper ≠ .u0) :
    modStep m₁ m = true ∧ m₁.upper ≠ .u0 ∧ (m.discharged = true → m₁.discharged = true) := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert h hm
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> (intro h hm; first
    | (exfalso; revert h; decide)
    | (exfalso; revert hm; decide)
    | (refine ⟨?_, ?_, ?_⟩ <;> first
        | (exfalso; revert hm; decide)
        | (revert h; decide)))

/-- A live target stays `modStep`-reachable. -/
theorem mod_wk_step {m₁ m : Modality} (h : modWk m₁ m = true) :
    modStep m₁ m = true ∨ m.upper = .u0 := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert h
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> (intro h; first
    | (exfalso; revert h; decide)
    | (exact Or.inl (by revert h; decide))
    | (exact Or.inr rfl))

/-- Killing an entry preserves the modality morphism (`Ctx.cut`). -/
theorem mod_wk_kill {m₁ m : Modality} (h : modWk m₁ m = true) :
    modWk (killMod m₁) (killMod m) = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  revert h
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> (intro h; first
    | (exfalso; revert h; decide)
    | (revert h; decide))

/-- `modWk` is transitive (needed for a *composable* output invariant: chained rules such as
    `tApp`/`tReplace`/`tResume` feed one transport's output into the next). -/
theorem mod_wk_trans {a b c : Modality} (h1 : modWk a b = true) (h2 : modWk b c = true) :
    modWk a c = true := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  obtain ⟨cl, cu⟩ := c
  revert h1 h2
  cases al <;> cases au <;> cases bl <;> cases bu <;> cases cl <;> cases cu <;> decide

/-- A leftover weakening preserves the modality morphism (`tSub`). -/
theorem mod_wk_le_right {m₁ m m' : Modality} (h : modWk m₁ m = true)
    (hle : Modality.le m m' = true) : modWk m₁ m' = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  obtain ⟨l', u'⟩ := m'
  revert h hle
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> cases l' <;> cases u' <;>
    (intro h hle; first
      | (exfalso; revert h hle; decide)
      | (revert h hle; decide))

/-- **`vVar` use transport.**  Consuming an entry in the earlier context yields an earlier, still
    discharged leftover entry.  This is the `vVar` step of `typing_modMorphism`. -/
theorem use_of_modWk {m₁ m : Modality} (h : modWk m₁ m = true) {m' : Modality}
    (huse : Modality.use m = some m') :
    ∃ m₂, Modality.use m₁ = some m₂ ∧ modWk m₂ m' = true ∧ m₂.discharged = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨l, u⟩ := m
  obtain ⟨l', u'⟩ := m'
  revert h huse
  cases l₁ <;> cases u₁ <;> cases l <;> cases u <;> cases l' <;> cases u' <;>
    (intro h huse; first
      | (exfalso; revert h huse; decide)
      | (exact ⟨⟨.l0, .u0⟩, by decide, by revert h huse; decide, by decide⟩)
      | (exact ⟨⟨.l0, .uomega⟩, by decide, by revert h huse; decide, by decide⟩))

/-- Entrywise modality morphism between same-length contexts. -/
structure CtxWkMod {tv d n : Nat} (Γ₁ Γ : Ctx tv d n) : Prop where
  /-- Entry types agree. -/
  ty : ∀ z : Fin n, (Γ₁.get z).ty = (Γ.get z).ty
  /-- Active loans agree. -/
  loans : ∀ z : Fin n, (Γ₁.get z).loans = (Γ.get z).loans
  /-- Modalities are related by `modWk`. -/
  mod : ∀ z : Fin n, modWk (Γ₁.get z).mod (Γ.get z).mod = true

/-- `CtxWkMod` is reflexive. -/
theorem CtxWkMod.refl {tv d n : Nat} (Γ : Ctx tv d n) : CtxWkMod Γ Γ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => mod_wk_refl _⟩

/-- `CtxWkMod` is stable under extending both sides with a common entry. -/
theorem CtxWkMod.cons {tv d n : Nat} {Γ₁ Γ : Ctx tv d n} (h : CtxWkMod Γ₁ Γ)
    (b : CtxEntry tv d) : CtxWkMod (Ctx.extend b Γ₁) (Ctx.extend b Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.ty j
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.loans j
  · intro z
    cases z using Fin.cases with
    | zero => exact mod_wk_refl _
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.mod j

/-- `CtxWkMod` is stable under a lexical region shift. -/
theorem CtxWkMod.shiftR {tv d n : Nat} {Γ₁ Γ : Ctx tv d n} (h : CtxWkMod Γ₁ Γ) :
    CtxWkMod (Ctx.shiftR Γ₁) (Ctx.shiftR Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.ty z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.loans z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get]; exact h.mod z

/-- `CtxWkMod` is stable under `end-reg_k` cutting. -/
theorem CtxWkMod.cut {tv d n : Nat} {Γ₁ Γ : Ctx tv d n} (h : CtxWkMod Γ₁ Γ) (k : Fin d) :
    CtxWkMod (Ctx.cut k Γ₁) (Ctx.cut k Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; rw [ctx_cut_get, ctx_cut_get, entryCut_ty, entryCut_ty, h.ty z]
  · intro z
    rw [ctx_cut_get, ctx_cut_get, entryCut, entryCut, h.ty z]
    by_cases hs : (Γ.get z).ty.survivesCut k = true
    · simp only [hs, ↓reduceIte, h.loans z]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
  · intro z
    rw [ctx_cut_get, ctx_cut_get, entryCut, entryCut, h.ty z]
    by_cases hs : (Γ.get z).ty.survivesCut k = true
    · simp only [hs, ↓reduceIte]; exact h.mod z
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact mod_wk_kill (h.mod z)

/-- `CtxWkMod` is stable under region-`0` exit (`popLocal`). -/
theorem CtxWkMod.popLocal {tv d n : Nat} {Γ₁ Γ : Ctx tv (d+1) n} (h : CtxWkMod Γ₁ Γ) :
    CtxWkMod (Ctx.popLocal Γ₁) (Ctx.popLocal Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.ty z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.loans z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get]; exact h.mod z

set_option linter.unusedVariables false in
/-- `CtxWkMod` is stable under recording the same loan on the same host. -/
theorem CtxWkMod.addLoan {tv d : Nat} : ∀ (n : Nat) {A B : Ctx tv d n} (h : CtxWkMod A B)
    (x : Fin n) (l : Loan d), CtxWkMod (Ctx.addLoan A x l) (Ctx.addLoan B x l)
  | 0, _, _, _, x, _ => by
      refine ⟨?_, ?_, ?_⟩
      · intro z; exact Fin.elim0 z
      · intro z; exact Fin.elim0 z
      · intro z; exact Fin.elim0 z
  | m+1, A, B, h, x, l => by
      cases A with
      | extend ba A' =>
        cases B with
        | extend bb B' =>
          have hAB : CtxWkMod A' B' :=
            ⟨fun z => by have := h.ty z.succ; rwa [ctx_get_succ, ctx_get_succ] at this,
             fun z => by have := h.loans z.succ; rwa [ctx_get_succ, ctx_get_succ] at this,
             fun z => by have := h.mod z.succ; rwa [ctx_get_succ, ctx_get_succ] at this⟩
          refine ⟨?_, ?_, ?_⟩
          · intro z; rw [addLoan_ty, addLoan_ty]; exact h.ty z
          · intro z
            by_cases hxz : x = z
            · subst hxz
              rw [ctx_addLoan_get_self, ctx_addLoan_get_self]
              exact congrArg (List.cons l) (h.loans x)
            · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz, h.loans z]
          · intro z
            by_cases hxz : x = z
            · subst hxz
              rw [ctx_addLoan_get_self, ctx_addLoan_get_self]
              exact h.mod x
            · rw [ctx_addLoan_get_ne _ _ hxz, ctx_addLoan_get_ne _ _ hxz]
              exact h.mod z

/-- `Ctx.setMod` preserves entry types. -/
theorem ctx_setMod_ty {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (m : Modality) :
    ∀ z : Fin n, ((Ctx.setMod Γ x m).get z).ty = (Γ.get z).ty := by
  intro z
  by_cases h : x = z
  · subst h; rw [ctx_setMod_get_self]
  · rw [ctx_setMod_get_ne _ Γ h]

/-- `Ctx.setMod` preserves active loans. -/
theorem ctx_setMod_loans {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) (m : Modality) :
    ∀ z : Fin n, ((Ctx.setMod Γ x m).get z).loans = (Γ.get z).loans := by
  intro z
  by_cases h : x = z
  · subst h; rw [ctx_setMod_get_self]
  · rw [ctx_setMod_get_ne _ Γ h]

/-- `CtxWkMod` is stable under dropping a common head entry. -/
theorem CtxWkMod.tail {tv d n : Nat} {b : CtxEntry tv d} {A B : Ctx tv d n}
    (h : CtxWkMod (Ctx.extend b A) (Ctx.extend b B)) : CtxWkMod A B :=
  ⟨fun z => by have := h.ty z.succ; rwa [ctx_get_succ, ctx_get_succ] at this,
   fun z => by have := h.loans z.succ; rwa [ctx_get_succ, ctx_get_succ] at this,
   fun z => by have := h.mod z.succ; rwa [ctx_get_succ, ctx_get_succ] at this⟩

/-- `CtxWkMod` is stable under replacing the same entry's modality by a `modWk`-related one
    (the `vVar` output). -/
theorem CtxWkMod.setMod {tv d n : Nat} {Γ₁ Γ : Ctx tv d n} (h : CtxWkMod Γ₁ Γ)
    (x : Fin n) {m₁ m : Modality} (hm : modWk m₁ m = true) :
    CtxWkMod (Ctx.setMod Γ₁ x m₁) (Ctx.setMod Γ x m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; rw [ctx_setMod_ty Γ₁ x m₁ z, ctx_setMod_ty Γ x m z, h.ty z]
  · intro z; rw [ctx_setMod_loans Γ₁ x m₁ z, ctx_setMod_loans Γ x m z, h.loans z]
  · intro z
    by_cases hz : x = z
    · subst hz; rw [ctx_setMod_get_self, ctx_setMod_get_self]; exact hm
    · rw [ctx_setMod_get_ne _ Γ₁ hz, ctx_setMod_get_ne _ Γ hz]; exact h.mod z

/-! ## S-5e — closure-entry transport

`ClosureEntry`'s captured arm is a nested match on `(mC.upper, mC.lower, bIn.mod)` whose two
outputs (body-side and leftover modality) are pure functions of those inputs.  Spelled out as
computable normal forms they turn the transport of a closure along `CtxWkMod` into 36-way closed
`decide` goals instead of a 216-way one. -/

/-- Body-side modality of the captured (`ClosureEntry` case 2) arm. -/
def closureArmIn (mC m : Modality) : Modality :=
  match mC.upper, mC.lower, m.upper, m.lower with
  | .uomega, .l0, .uomega, _ => ⟨.l0, .uomega⟩
  | .uomega, .l1, .uomega, l => ⟨l, .uomega⟩
  | .u1, .l0, .u1, .l0 => ⟨.l0, .u1⟩
  | .u1, .l0, .uomega, _ => ⟨.l0, .uomega⟩
  | .u1, .l1, .u1, _ => m
  | .u1, .l1, .uomega, _ => m
  | _, _, _, _ => Modality.zero

/-- Leftover modality of the captured (`ClosureEntry` case 2) arm. -/
def closureArmOut (mC m : Modality) : Modality :=
  match mC.upper, mC.lower, m.upper, m.lower with
  | .uomega, .l0, .uomega, l => ⟨l, .uomega⟩
  | .uomega, .l1, .uomega, _ => ⟨.l0, .uomega⟩
  | .u1, .l0, .u1, .l0 => ⟨.l0, .u0⟩
  | .u1, .l0, .uomega, l => ⟨l, .uomega⟩
  | .u1, .l1, .u1, _ => ⟨.l0, .u0⟩
  | .u1, .l1, .uomega, _ => ⟨.l0, .uomega⟩
  | _, _, _, _ => Modality.zero

/-- Transported body-context modality: an uncaptured (dead) body entry stays dead, a captured one
    moves to the earlier arm normal form. -/
def closureBodyIn (mC mIn mBodyIn : Modality) : Modality :=
  match mBodyIn with
  | ⟨_, .u0⟩ => Modality.zero
  | _ => closureArmIn mC mIn

theorem closureBodyIn_dead {mC mIn : Modality} {l : Lower} :
    closureBodyIn mC mIn ⟨l, .u0⟩ = Modality.zero := rfl

theorem closureBodyIn_live {mC mIn mBodyIn : Modality} (h : mBodyIn.upper ≠ .u0) :
    closureBodyIn mC mIn mBodyIn = closureArmIn mC mIn := by
  obtain ⟨l, u⟩ := mBodyIn
  cases u
  · exact absurd rfl h
  · rfl
  · rfl

/-- A `ClosureEntry` is either uncaptured (dead body entry, preserved leftover modality) or a
    captured arm matching the normal forms. -/
theorem closureEntry_arm {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    (bBodyIn.mod = Modality.zero ∧ bOut.mod = bIn.mod) ∨
    (bBodyIn.mod = closureArmIn mC bIn.mod ∧ bOut.mod = closureArmOut mC bIn.mod) := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, ho⟩ | ⟨-, -, hm⟩
  · exact Or.inl ⟨hb, ho⟩
  · rcases mC with ⟨ml, mu⟩
    rcases bIn with ⟨ty, md, ls⟩
    rcases bBodyIn with ⟨tyi, mdi, lsi⟩
    rcases bOut with ⟨tyo, mdo, lso⟩
    rcases md with ⟨l, u⟩
    rcases mdi with ⟨li, ui⟩
    rcases mdo with ⟨lo, uo⟩
    cases mu <;> cases ml <;> cases u <;> cases l <;> cases ui <;> cases li <;> cases uo <;>
      cases lo <;> simp_all [closureArmIn, closureArmOut]

/-- A captured `ClosureEntry` arm exposes the closure modality, the captured input modality and the
    normal forms (with the input modality alive). -/
theorem closureEntry_captured {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) (hdead : bBodyIn.mod.upper ≠ .u0) :
    bIn.ty.wfAt r = true ∧ mC.upper ≠ .u0 ∧ bIn.mod.upper ≠ .u0 ∧
      bBodyIn.mod = closureArmIn mC bIn.mod ∧ bOut.mod = closureArmOut mC bIn.mod := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, ho⟩ | ⟨hwf, hmu, hm⟩
  · exfalso
    rw [hb] at hdead
    exact hdead rfl
  · refine ⟨hwf, hmu, ?_⟩
    revert hm
    rcases mC with ⟨ml, mu⟩
    obtain ⟨ty, md, ls⟩ := bIn
    obtain ⟨tyi, mdi, lsi⟩ := bBodyIn
    obtain ⟨tyo, mdo, lso⟩ := bOut
    obtain ⟨l, u⟩ := md
    obtain ⟨li, ui⟩ := mdi
    obtain ⟨lo, uo⟩ := mdo
    cases mu <;> cases ml <;> cases u <;> cases l <;> cases ui <;> cases li <;> cases uo <;>
      cases lo <;> (intro hm; simp_all [closureArmIn, closureArmOut])

set_option linter.unusedSimpArgs false in
/-- A dead body entry forces the uncaptured arm. -/
theorem closureEntry_dead {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) (hdead : bBodyIn.mod.upper = .u0) :
    bBodyIn.mod = Modality.zero ∧ bOut.mod = bIn.mod := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, ho⟩ | ⟨-, -, hm⟩
  · exact ⟨hb, ho⟩
  · rcases mC with ⟨ml, mu⟩
    obtain ⟨ty, md, ls⟩ := bIn
    obtain ⟨tyi, mdi, lsi⟩ := bBodyIn
    obtain ⟨tyo, mdo, lso⟩ := bOut
    obtain ⟨l, u⟩ := md
    obtain ⟨li, ui⟩ := mdi
    obtain ⟨lo, uo⟩ := mdo
    cases mu <;> cases ml <;> cases u <;> cases l <;> cases ui <;> cases li <;> cases uo <;>
      cases lo <;> simp_all [closureArmIn, closureArmOut]

/-- The captured arm commutes with `modWk`: same arm, earlier inputs, earlier outputs, and the
    earlier arm is still a captured one. -/
theorem closureArm_transport {mC m₁ m : Modality} (hmu : mC.upper ≠ .u0)
    (hm : modWk m₁ m = true) (harm : closureArmIn mC m ≠ Modality.zero) :
    modWk (closureArmIn mC m₁) (closureArmIn mC m) = true ∧
    modWk (closureArmOut mC m₁) (closureArmOut mC m) = true ∧
    closureArmIn mC m₁ ≠ Modality.zero := by
  obtain ⟨ml, mu⟩ := mC
  obtain ⟨l, u⟩ := m
  obtain ⟨l₁, u₁⟩ := m₁
  revert hmu hm harm
  cases mu <;> cases ml <;> cases u <;> cases l <;> cases u₁ <;> cases l₁ <;> decide

/-- Lifting a captured arm to the transported spellings yields a `ClosureEntry`. -/
theorem closureEntry_arm_entry {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bIn₁ bBodyOut₁ : CtxEntry tv d}
    (hty : bIn₁.ty = bIn.ty) (hlo : bIn₁.loans = bIn.loans)
    (hwf : bIn.ty.wfAt r = true) (hmu : mC.upper ≠ .u0)
    (hm : modWk bIn₁.mod bIn.mod = true) (harm : closureArmIn mC bIn.mod ≠ Modality.zero)
    (hBOty : bBodyOut₁.ty = bIn.ty) (hBOlo : bBodyOut₁.loans = bIn.loans)
    (hBOdis : bBodyOut₁.mod.discharged = true) :
    ClosureEntry r mC bIn₁ ⟨bIn₁.ty, closureArmIn mC bIn₁.mod, bIn₁.loans⟩ bBodyOut₁
      ⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩ := by
  obtain ⟨ty, md, ls⟩ := bIn
  obtain ⟨ty₁, md₁, ls₁⟩ := bIn₁
  obtain ⟨tyB, mdB, lsB⟩ := bBodyOut₁
  obtain ⟨ml, mu⟩ := mC
  obtain ⟨l, u⟩ := md
  obtain ⟨l₁, u₁⟩ := md₁
  refine ⟨rfl, hBOty.trans hty.symm, rfl, rfl, hBOlo.trans hlo.symm, rfl, hBOdis, ?_⟩
  refine Or.inr ⟨?_, hmu, ?_⟩
  · rw [hty]; exact hwf
  · revert hmu hm harm
    cases mu <;> cases ml <;> cases u <;> cases l <;> cases u₁ <;> cases l₁ <;>
      dsimp only <;> decide

theorem closureBodyIn_mod_zero {mC mIn : Modality} :
    closureBodyIn mC mIn Modality.zero = Modality.zero := closureBodyIn_dead

/-- **Closure-entry transport.**  A `ClosureEntry` for the earlier input context, with the body
    context entry decided by `closureBodyIn` and the leftover modality recomputed from the earlier
    arm. -/
theorem closureEntry_exists {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut bIn₁ bBodyOut₁ : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut)
    (hty : bIn₁.ty = bIn.ty) (hlo : bIn₁.loans = bIn.loans)
    (hm : modWk bIn₁.mod bIn.mod = true)
    (hBOty : bBodyOut₁.ty = bIn.ty) (hBOlo : bBodyOut₁.loans = bIn.loans)
    (hBOdis : bBodyOut₁.mod.discharged = true) :
    ∃ bOut₁ : CtxEntry tv d,
      ClosureEntry r mC bIn₁ ⟨bIn₁.ty, closureBodyIn mC bIn₁.mod bBodyIn.mod, bIn₁.loans⟩
        bBodyOut₁ bOut₁ ∧ modWk bOut₁.mod bOut.mod = true := by
  by_cases hdead : bBodyIn.mod.upper = .u0
  · -- uncaptured: keep the body entry dead, preserve the leftover modality
    obtain ⟨hzero, hout⟩ := closureEntry_dead h hdead
    refine ⟨⟨bIn₁.ty, bIn₁.mod, bIn₁.loans⟩, ?_, ?_⟩
    · refine ⟨rfl, hBOty.trans hty.symm, rfl, rfl, hBOlo.trans hlo.symm, rfl, hBOdis,
        Or.inl ⟨?_, rfl⟩⟩
      rw [hzero]
      exact closureBodyIn_mod_zero (mC := mC) (mIn := bIn₁.mod)
    · rw [hout]; exact hm
  · -- captured: recompute the arm from the earlier input modality
    obtain ⟨hwf, hmu, hlive, hbodyEq, houtEq⟩ := closureEntry_captured h hdead
    have hbodyLive : bBodyIn.mod.upper ≠ .u0 := hdead
    have harm : closureArmIn mC bIn.mod ≠ Modality.zero := by
      intro hc
      exact hbodyLive (by rw [hbodyEq, hc]; rfl)
    obtain ⟨-, hwkOut, -⟩ := closureArm_transport hmu hm harm
    refine ⟨⟨bIn₁.ty, closureArmOut mC bIn₁.mod, bIn₁.loans⟩, ?_, ?_⟩
    · rw [closureBodyIn_live hbodyLive]
      exact closureEntry_arm_entry hty hlo hwf hmu hm harm hBOty hBOlo hBOdis
    · rw [houtEq]; exact hwkOut

/-! ## S-5e-2 — the entrywise output invariant for `typing_modMorphism`

The `tCase`-family obstruction documented below is resolved by carrying, next to
`CtxWkMod Γ₂ Γ_out`, the invariant `outInv`: the transported output entry must be the image of the
*same modality action* (untouched / `use` / `Ctx.cut` / freshly added) that produced the source
output entry. -/

/-- Entrywise output invariant of the modality morphism: the transported output entry is the image
    of the *same modality action* (untouched / `use` / `Ctx.cut` / freshly added) that produced the
    source output entry.  The `Ctx.cut` disjunct is stated through `killMod` equality so that
    `tEndReg`'s un-kill direction holds. -/
def outInv (m₁ mIn mOut m₂ : Modality) : Bool :=
  (m₂ == m₁ && mOut == mIn) ||
  (m₂ == killMod m₁ && mOut == killMod mIn) ||
  (Modality.use m₁ == some m₂ && Modality.use mIn == some mOut) ||
  (killMod m₁ == killMod mIn && m₂ == mOut)

/-- The 6 modalities, for closed `decide` checks. -/
def mods6 : List Modality :=
  [⟨.l0, .u0⟩, ⟨.l0, .u1⟩, ⟨.l0, .uomega⟩, ⟨.l1, .u0⟩, ⟨.l1, .u1⟩, ⟨.l1, .uomega⟩]

/-- The output invariant is *closed* under source-side leftover weakening: it is enough that some
    earlier stage of the source output matches the action (`tSub` consumes it through
    `mod_wk_le_right`). -/
def outInvLe (m₁ mIn mOut m₂ : Modality) : Bool :=
  mods6.any (fun mOut₀ => Modality.le mOut₀ mOut && outInv m₁ mIn mOut₀ m₂)

/-- The output invariant implies the output modality morphism. -/
theorem outInvLe_wk {m₁ mIn mOut m₂ : Modality} (h : modWk m₁ mIn = true)
    (hi : outInvLe m₁ mIn mOut m₂ = true) : modWk m₂ mOut = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  obtain ⟨lO, uO⟩ := mOut
  obtain ⟨l₂, u₂⟩ := m₂
  revert h hi
  cases l₁ <;> cases u₁ <;> cases lI <;> cases uI <;> cases lO <;> cases uO <;>
    cases l₂ <;> cases u₂ <;> decide

/-- Freshly added entries (the rule fixes head modalities identically on both sides). -/
theorem outInvLe_fresh {m mOut : Modality} : outInvLe m m mOut mOut = true := by
  obtain ⟨l, u⟩ := m
  obtain ⟨lO, uO⟩ := mOut
  cases l <;> cases u <;> cases lO <;> cases uO <;> decide

/-- The `vVar` action. -/
theorem outInvLe_use {m₁ mIn mOut m₂ : Modality} (h : modWk m₁ mIn = true)
    (h1 : Modality.use m₁ = some m₂) (h2 : Modality.use mIn = some mOut) :
    outInvLe m₁ mIn mOut m₂ = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  obtain ⟨lO, uO⟩ := mOut
  obtain ⟨l₂, u₂⟩ := m₂
  revert h h1 h2
  cases l₁ <;> cases u₁ <;> cases lI <;> cases uI <;> cases lO <;> cases uO <;>
    cases l₂ <;> cases u₂ <;> decide

/-- Untouched entries. -/
theorem outInvLe_untouched {m₁ mIn : Modality} : outInvLe m₁ mIn mIn m₁ = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  cases l₁ <;> cases u₁ <;> cases lI <;> cases uI <;> decide

/-- `Ctx.cut` un-kill: the invariant of the `cut` pair transfers back (`tEndReg`). -/
theorem outInvLe_unkill {m₁ mIn mOut m₂ : Modality} (h : modWk m₁ mIn = true)
    (hi : outInvLe (killMod m₁) (killMod mIn) mOut m₂ = true) : outInvLe m₁ mIn mOut m₂ = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  obtain ⟨lO, uO⟩ := mOut
  obtain ⟨l₂, u₂⟩ := m₂
  revert h hi
  cases l₁ <;> cases u₁ <;> cases lI <;> cases uI <;> cases lO <;> cases uO <;>
    cases l₂ <;> cases u₂ <;> decide

/-- Candidate search used by the `tCase`-family join of two transported branches. -/
def joinPick (m₁ mIn mOut a b : Modality) : Modality :=
  let ok := fun C => outInvLe m₁ mIn mOut C && Modality.le a C && Modality.le b C && modWk C mOut
  if ok m₁ then m₁
  else if ok mOut then mOut
  else if ok (killMod m₁) then killMod m₁
  else if ok ⟨.l0, .u0⟩ then ⟨.l0, .u0⟩
  else if ok ⟨.l1, .u0⟩ then ⟨.l1, .u0⟩
  else if ok ⟨.l0, .u1⟩ then ⟨.l0, .u1⟩
  else if ok ⟨.l1, .u1⟩ then ⟨.l1, .u1⟩
  else if ok ⟨.l0, .uomega⟩ then ⟨.l0, .uomega⟩
  else ⟨.l1, .uomega⟩

set_option maxHeartbeats 4000000 in
/-- **The `tCase`-family join.**  Two `outInvLe` candidates below the same source output have a
    common `le`-upper bound which is again an `outInvLe` candidate below that output, so the two
    transported branches of `tCase`/`tSplit`/`tCaseRef`/`tSplitRef` can be unified by `tSub`. -/
theorem outInvLe_join {m₁ mIn mOut a b : Modality} (h : modWk m₁ mIn = true)
    (ha : outInvLe m₁ mIn mOut a = true) (hb : outInvLe m₁ mIn mOut b = true)
    (hwa : modWk a mOut = true) (hwb : modWk b mOut = true) :
    outInvLe m₁ mIn mOut (joinPick m₁ mIn mOut a b) = true ∧
    Modality.le a (joinPick m₁ mIn mOut a b) = true ∧
    Modality.le b (joinPick m₁ mIn mOut a b) = true ∧
    modWk (joinPick m₁ mIn mOut a b) mOut = true := by
  obtain ⟨l₁, u₁⟩ := m₁
  obtain ⟨lI, uI⟩ := mIn
  obtain ⟨lO, uO⟩ := mOut
  obtain ⟨lA, uA⟩ := a
  obtain ⟨lB, uB⟩ := b
  revert h ha hb hwa hwb
  cases l₁ <;> cases u₁ <;> cases lI <;> cases uI <;> cases lO <;> cases uO <;>
    cases lA <;> cases uA <;> cases lB <;> cases uB <;> decide

/-- Captured closure arms satisfy the output invariant (`vLam`), with the source arm output as the
    witness stage. -/
theorem closureArm_outInv {mC mIn m₁ : Modality} (hmu : mC.upper ≠ .u0)
    (hm : modWk m₁ mIn = true) (harm : closureArmIn mC mIn ≠ Modality.zero) :
    outInvLe m₁ mIn (closureArmOut mC mIn) (closureArmOut mC m₁) = true := by
  obtain ⟨ml, mu⟩ := mC
  obtain ⟨lI, uI⟩ := mIn
  obtain ⟨l₁, u₁⟩ := m₁
  revert hmu hm harm
  cases mu <;> cases ml <;> cases uI <;> cases lI <;> cases u₁ <;> cases l₁ <;> decide

/-! ## S-5e-3 status — the remaining gap in `typing_modMorphism`

Everything consumed by the *local* step of the 34-case induction is proven above:

| need | landed lemma |
|---|---|
| output typing relation from the invariant | `outInvLe_wk` (`outInvLe → modWk`) |
| `vVar` | `outInvLe_use` (+ `CtxWkMod.setMod`) |
| untouched / fresh head entries | `outInvLe_untouched`, `outInvLe_fresh` |
| `tEndReg` un-kill | `outInvLe_unkill` (+ `CtxWkMod.cut`) |
| `tSub` | `outInvLe` is le-closed by construction; `mod_wk_le_right` |
| `tCase`/`tSplit`/`tCaseRef`/`tSplitRef` | `outInvLe_join` + `joinPick` (two `tSub`s) |
| `vLam` | `closureArm_outInv`, `closureEntry_exists`, `closureArm_transport` |
| context plumbing | `CtxWkMod.{tail,setMod,shiftR,cut,popLocal,addLoan}` |

What is **not** yet discharged is *composition*: the invariant must survive being fed from one
transport into the next (chained rules `tApp`/`tReplace`/`tResume`, and rule sequences inside a
branch).  Machine checks over the 6-element lattice:

* `modWk` is transitive (proved: `mod_wk_trans`) and le-composable (`mod_wk_le_right`), and
  le-closure of the invariant in the source-output slot is what makes `tSub` work (`outInvLe`);
* **`outInvLe` does not compose**: `outInvLe m₁ mIn mMid mA → outInvLe mA mMid mOut m₂ →
  outInvLe m₁ mIn mOut m₂` is *false* (e.g. `m₁=mIn=⟨l1,uω⟩`, consume-then-`tSub` chains);
* the obvious composable candidate `modWk m₁ m₂ && modWk m₂ mOut` is also wrong: it fails both
  joinability and `vVar` (`modWk (use ⟨l0,u1⟩) ⟨l0,uω⟩ = false`), and rule-fixed head modalities do
  not satisfy `modWk` of the fresh input modality.

## S-5e-8 finding — the **tight word invariant** passes all six `decide` checks

Take the action monoid `WORDS` = closure of `{id, use, kill}` under composition (7 elements on the
6-element modality lattice) and the *tight* output invariant

```
invT m₁ mIn mOut m₂ := ∃ w ∈ WORDS, w mIn = some mOut ∧ w m₁ = some m₂
```

Machine checks over the whole lattice (`decide`, no `Classical.choice`):

| property | statement | result |
|---|---|---|
| `wk` | `modWk m₁ mIn → invT → modWk m₂ mOut` | ✅ |
| `use` | `use m₁ = m₂ → use mIn = mOut → modWk m₁ mIn → invT` | ✅ |
| `untouched` | `invT m₁ mIn mIn m₁` | ✅ |
| `join` | two `invT` candidates below the same `mOut` have a common `le`-upper bound that is again `invT` and `modWk`-below `mOut` | ✅ |
| `unkill` | `modWk m₁ mIn → invT (kill m₁) (kill mIn) mOut m₂ → invT m₁ mIn mOut m₂` | ✅ |
| `comp` | `invT m₁ mIn mMid mA → invT mA mMid mOut m₂ → invT m₁ mIn mOut m₂` | ✅ |
| `fresh` | `invT m m mOut mOut` (jump for a rule-introduced head modality) | ❌ |

So the *tight* invariant is the right one (previous rounds' candidates each failed one of the six;
`(A)`-tight passes all of them).  The single failing item is the joker needed for the *head positions
that a rule introduces into a premise* (e.g. `tSplit`'s `⟨a1, m1_out, []⟩`, where the rule allows an
arbitrary `m1_out`).  That joker cannot be composed — but it never *needs* to be: every `cons`-rule
**drops** its heads in the conclusion, so a head position of a premise never reaches an intermediate
context of a chained rule.  Hence the statement should carry the joker as a separate disjunct

```
inv m₁ mIn mOut m₂ := invT m₁ mIn mOut m₂ ∨ (m₁ == mIn && m₂ == mOut)
```

and `comp` must be proved in its *guarded* form (case on the two disjuncts of the first hypothesis):

* tight ∘ tight: word closure;
* tight ∘ fresh: take the same word w.r.t. the identical input slot;
* fresh ∘ fresh: conclusion is the fresh disjunct;
* fresh ∘ tight: needs `mIn == mMid` — which is **exactly** the realisable configuration (the head's
  input modality is literally the same term `tyMod` on both sides), so the guarded lemma is provable
  where the unconditional one is not.

With `invT` + the guarded `comp`, the 34-case induction is mechanical: `vVar` via `use_of_modWk` +
`CtxWkMod.setMod`, `vLam` via `closureEntry_exists` + `closureArm_transport` (+ `CtxWkMod.tail`),
`tEndReg` via `CtxWkMod.cut` + `unkill`, `tSub` via `mod_wk_le_right` + the `le`-witness (skip the
transported weakening), `tCase`/`tSplit`/`tCaseRef`/`tSplitRef` via `join` + two `tSub`s, `tAbsurd`
via the flexible disjunct, and `ty/loans` by `typing_out_ty` plus a loans mirror (`typing_out_loans`
on the *transported* side, per-rule). -/


/-! ## S-5f-1 — the 36-state reachability table for the modality morphism

The output invariant of `typing_modMorphism` is a product-automaton reachability on
`Modality x Modality` (source slot, transported slot) with steps

* a synchronised word step `(a, b) -> (w a, w b)` for `w` in the 7-element closure of
  `{id, use, kill}` (so `Ctx.cut` and `vVar` are covered), and
* a source-only `le` step `(a, b) -> (a', b)`: at `tSub` the transported side stays put and is
  weakened afterwards by an ordinary `Typing.tSub`.

The transitive closure is precomputed below as a table of reachable *pair indices*
(`pairIdx a b = 6 * modIdx a + modIdx b`), so `decide` can evaluate it (a `partial` BFS cannot).

The invariant is split by a per-entry 1-bit flag `d`:

* `d = true` (diagonal): `m1 = mIn` and `m2 = mOut`; both sides evolve identically, everything is
  trivial, and rule-introduced head entries land here;
* `d = false` (`P`-channel): `P mIn m1` (i.e. `m1` is discharged or `mIn` is not `uomega`) plus the
  table reachability.  `P` is preserved by every step and by `Ctx.cut`, and `modWk m1 mIn` always
  lands in one of the two channels (`modWk_dich`). -/

/-- Side condition of the `P`-channel of the invariant. -/
def P (a b : Modality) : Bool := (b.lower == .l0) || (a.upper != .uomega)

/-- Index of a modality in the 6-element enumeration. -/
def modIdx (m : Modality) : Nat := mods6.idxOf m

/-- Index of a modality *pair* (`source slot`, `transported slot`). -/
def pairIdx (a b : Modality) : Nat := 6 * modIdx a + modIdx b

/-- Precomputed transitive closure of the product automaton: row `pairIdx mIn m1` lists the
    reachable target pair indices. -/
def reachRows : List (List Nat) :=
[
  [0],
  [0, 1],
  [0, 2],
  [3],
  [3, 4],
  [3, 5],
  [0, 6],
  [1, 0, 7],
  [0, 2, 8],
  [3, 9],
  [4, 3, 0, 10],
  [5, 0, 3, 2, 11],
  [30, 24, 18, 6, 0, 12],
  [30, 24, 18, 6, 31, 25, 19, 7, 1, 0, 12, 13],
  [18, 32, 26, 20, 8, 2, 0, 14],
  [33, 27, 21, 9, 3, 15],
  [21, 30, 24, 18, 6, 34, 28, 22, 10, 4, 0, 3, 12, 16],
  [18, 21, 32, 26, 20, 8, 2, 35, 29, 23, 11, 5, 0, 3, 14, 17],
  [18],
  [18, 19],
  [18, 20],
  [21],
  [21, 22],
  [21, 23],
  [18, 24],
  [19, 18, 0, 25],
  [20, 0, 18, 2, 26],
  [21, 27],
  [22, 21, 0, 28],
  [23, 0, 21, 2, 29],
  [24, 18, 30],
  [30, 24, 6, 25, 19, 0, 18, 12, 31],
  [8, 2, 26, 20, 0, 18, 14, 32],
  [27, 21, 33],
  [30, 24, 18, 6, 28, 22, 0, 21, 12, 34],
  [18, 32, 26, 20, 8, 2, 29, 23, 0, 21, 14, 35],
]

/-- Product-automaton reachability from `(mIn, m1)` to `(mOut, m2)`. -/
def reachNoRaise (m1 mIn mOut m2 : Modality) : Bool :=
  (reachRows.getD (pairIdx mIn m1) []).contains (pairIdx mOut m2)

/-- The output invariant, indexed by the per-entry channel flag. -/
def invD (d : Bool) (m1 mIn mOut m2 : Modality) : Bool :=
  if d then (m1 == mIn && m2 == mOut) else (P mIn m1 && reachNoRaise m1 mIn mOut m2)

/-- Reachability is reflexive (the empty path). -/
theorem reachNoRaise_self (m1 mIn : Modality) : reachNoRaise m1 mIn mIn m1 = true := by
  obtain ⟨la, ua⟩ := m1
  obtain ⟨lI, uI⟩ := mIn
  cases la <;> cases ua <;> cases lI <;> cases uI <;> decide

/-- **Channel dichotomy**: every `modWk`-related pair is either diagonal or lands in the
    `P`-channel.  This is what makes the per-entry flag well defined. -/
theorem modWk_dich {m1 mIn : Modality} (h : modWk m1 mIn = true) :
    m1 = mIn ∨ P mIn m1 = true := by
  obtain ⟨la, ua⟩ := m1
  obtain ⟨lI, uI⟩ := mIn
  revert h
  cases la <;> cases ua <;> cases lI <;> cases uI <;> decide

/-- `P` is stable under `Ctx.cut` (so the flag survives `tEndReg`). -/
theorem P_kill {m1 mIn : Modality} (h : P mIn m1 = true) :
    P (killMod mIn) (killMod m1) = true := by
  obtain ⟨la, ua⟩ := m1
  obtain ⟨lI, uI⟩ := mIn
  revert h
  cases la <;> cases ua <;> cases lI <;> cases uI <;> decide


/-! ### The eight pointwise lemmas for `invD`

Each lemma is stated for both channels at once; the `P`-channel side condition arrives as the
hypothesis `hP : flag = false → P mIn m1` (supplied by `CtxInvD.chan` at the context level). -/

set_option maxHeartbeats 4000000 in
/-- The invariant implies the output morphism. -/
theorem invD_wk {d : Bool} {m1 mIn mOut m2 : Modality} (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h : modWk m1 mIn = true) (hi : invD d m1 mIn mOut m2 = true) : modWk m2 mOut = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
  revert hE hE hP h hi
  cases d <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> cases lc <;> cases uc <;>
    cases ld <;> cases ud <;> decide

set_option maxHeartbeats 4000000 in
/-- The `vVar` action. -/
theorem invD_use {d : Bool} {m1 mIn mOut m2 : Modality} (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h : modWk m1 mIn = true) (h1 : Modality.use m1 = some m2)
    (h2 : Modality.use mIn = some mOut) : invD d m1 mIn mOut m2 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
  revert hE hE hP h h1 h2
  cases d <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> cases lc <;> cases uc <;>
    cases ld <;> cases ud <;> decide

set_option maxHeartbeats 4000000 in
/-- Untouched entries. -/
theorem invD_untouched {d : Bool} {m1 mIn : Modality} (hE : d = true → m1 = mIn)
    (hP : d = false → P mIn m1 = true) (h : modWk m1 mIn = true) :
    invD d m1 mIn mIn m1 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  revert hE hP h
  cases d <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> decide

set_option maxHeartbeats 4000000 in
/-- `tEndReg` un-kill. -/
theorem invD_unkill {d : Bool} {m1 mIn mOut m2 : Modality} (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h : modWk m1 mIn = true)
    (hi : invD (d) (killMod m1) (killMod mIn) mOut m2 = true) :
    invD d m1 mIn mOut m2 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn
  obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
  revert hE hE hP h hi
  cases d <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> cases lc <;> cases uc <;>
    cases ld <;> cases ud <;> decide

set_option maxHeartbeats 4000000 in
/-- Chained rules. -/
theorem invD_comp {d : Bool} {m1 mIn mMid mA mOut m2 : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h1 : invD d m1 mIn mMid mA = true) (h2 : invD d mA mMid mOut m2 = true) :
    invD d m1 mIn mOut m2 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mIn; obtain ⟨lc, uc⟩ := mMid
  obtain ⟨ld, ud⟩ := mA; obtain ⟨le, ue⟩ := mOut; obtain ⟨lf, uf⟩ := m2
  revert hE hP h1 h2
  cases d <;> cases la <;> cases ua <;> cases lb <;> cases ub <;> cases lc <;> cases uc <;>
    cases ld <;> cases ud <;> cases le <;> cases ue <;> cases lf <;> cases uf <;> decide

set_option maxHeartbeats 8000000 in
/-- The closure-arm action (`vLam`). -/
theorem invD_arm {d : Bool} {mC mIn m1 : Modality} (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (hmu : mC.upper ≠ .u0) (h : modWk m1 mIn = true)
    (harm : closureArmIn mC mIn ≠ Modality.zero) :
    invD d m1 mIn (closureArmOut mC mIn) (closureArmOut mC m1) = true := by
  obtain ⟨lM, uM⟩ := mC; obtain ⟨lb, ub⟩ := mIn; obtain ⟨la, ua⟩ := m1
  revert hE hP hmu h harm
  cases d <;> cases lM <;> cases uM <;> cases lb <;> cases ub <;> cases la <;> cases ua <;> decide


private theorem mem_mods6 (m : Modality) : m ∈ mods6 := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

/-- `Modality.le` is reflexive (the `tSub` witness of the diagonal channel). -/
theorem mod_le_refl (m : Modality) : Modality.le m m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

/-- The diagonal channel of `invD` holds for every modality. -/
theorem invD_diag (m : Modality) : invD true m m m m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

set_option maxHeartbeats 4000000 in
/-- The diagonal channel pins both modality pairs. -/
theorem invD_true_eq {m1 mIn mOut m2 : Modality} (h : invD true m1 mIn mOut m2 = true) :
    m1 = mIn ∧ m2 = mOut := by
  obtain ⟨l1, u1⟩ := m1; obtain ⟨l2, u2⟩ := mIn
  obtain ⟨l3, u3⟩ := mOut; obtain ⟨l4, u4⟩ := m2
  revert h
  cases l1 <;> cases u1 <;> cases l2 <;> cases u2 <;> cases l3 <;> cases u3 <;>
    cases l4 <;> cases u4 <;> decide

set_option maxHeartbeats 4000000 in
/-- The `P`-channel carries the side condition `P`. -/
theorem invD_false_P {m1 mIn mOut m2 : Modality} (h : invD false m1 mIn mOut m2 = true) :
    P mIn m1 = true := by
  obtain ⟨l1, u1⟩ := m1; obtain ⟨l2, u2⟩ := mIn
  obtain ⟨l3, u3⟩ := mOut; obtain ⟨l4, u4⟩ := m2
  revert h
  cases l1 <;> cases u1 <;> cases l2 <;> cases u2 <;> cases l3 <;> cases u3 <;>
    cases l4 <;> cases u4 <;> decide

set_option maxHeartbeats 4000000 in
/-- `Ctx.cut` kills an entry's modalities, and `invD` survives that kill *when the two outputs die
    in lockstep with the inputs* (`ho`, `h2`).  The hypotheses are necessary: the reachability
    table has no `le`-step out of `⟨_, u0⟩`, so a killed input pair only ever reaches itself. -/
theorem invD_killed {d : Bool} {m1 mIn mOut m2 : Modality}
    (h : invD d m1 mIn mOut m2 = true) (ho : mOut = killMod mIn) (h2 : m2 = killMod m1) :
    invD d (killMod m1) (killMod mIn) (killMod mOut) (killMod m2) = true := by
  rw [ho, h2]
  cases d with
  | true =>
    have h1 : m1 = mIn := (invD_true_eq h).1
    rw [h1]
    exact invD_diag (killMod mIn)
  | false =>
    obtain ⟨l1, u1⟩ := m1; obtain ⟨l2, u2⟩ := mIn
    cases l1 <;> cases u1 <;> cases l2 <;> cases u2 <;> decide

private theorem invD_tSub_false_all :
    mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mMid =>
      mods6.all (fun m2 => mods6.all (fun mOut =>
        !(P mIn m1 && modWk m1 mIn && invD false m1 mIn mMid m2 && Modality.le mMid mOut) ||
        invD false m1 mIn mOut m2))))) = true := by decide

/-- `tSub`: the transported side is weakened by an ordinary `Typing.tSub`.  Witness is O(1):
    `mOut` in the diagonal channel, `m₂` itself in the `P`-channel (the `le` step never touches
    the transported slot). -/
theorem invD_tSub_step {d : Bool} {m1 mIn mMid mOut m2 : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true) (h : modWk m1 mIn = true)
    (hi : invD d m1 mIn mMid m2 = true) (hle : Modality.le mMid mOut = true) :
    ∃ m2', Modality.le m2 m2' = true ∧ invD d m1 mIn mOut m2' = true := by
  cases d with
  | true =>
    have hm1 : m1 = mIn := hE rfl
    subst hm1
    have hEq : m2 = mMid := by
      revert hi
      obtain ⟨la, ua⟩ := m1; obtain ⟨lb, ub⟩ := mMid; obtain ⟨lc, uc⟩ := m2
      cases la <;> cases ua <;> cases lb <;> cases ub <;> cases lc <;> cases uc <;> decide
    subst hEq
    refine ⟨mOut, hle, ?_⟩
    obtain ⟨la, ua⟩ := m1; obtain ⟨lc, uc⟩ := mOut
    cases la <;> cases ua <;> cases lc <;> cases uc <;> decide
  | false =>
    refine ⟨m2, ?_, ?_⟩
    · obtain ⟨ld, ud⟩ := m2; cases ld <;> cases ud <;> decide
    · have hPf : P mIn m1 = true := hP rfl
      have h1 := List.all_eq_true.mp invD_tSub_false_all m1 (mem_mods6 m1)
      have h2 := List.all_eq_true.mp h1 mIn (mem_mods6 mIn)
      have h3 := List.all_eq_true.mp h2 mMid (mem_mods6 mMid)
      have h4 := List.all_eq_true.mp h3 m2 (mem_mods6 m2)
      have h5 := List.all_eq_true.mp h4 mOut (mem_mods6 mOut)
      rw [hPf, h, hi, hle] at h5
      exact h5

/-- Closed-form join witness for the `P`-channel. -/
def joinWit (a b : Modality) : Modality :=
  if Modality.le a b then b
  else if Modality.le b a then a
  else ⟨a.lower, Upper.meet a.upper b.upper⟩

private theorem invD_join_false_all :
    mods6.all (fun m1 => mods6.all (fun mIn => mods6.all (fun mOut =>
      mods6.all (fun a => mods6.all (fun b =>
        !(P mIn m1 && modWk m1 mIn && invD false m1 mIn mOut a && invD false m1 mIn mOut b &&
          modWk a mOut && modWk b mOut) ||
        (Modality.le a (joinWit a b) && Modality.le b (joinWit a b) &&
          invD false m1 mIn mOut (joinWit a b))))))) = true := by decide

/-- The `tCase`-family join.  Witness: `mOut` in the diagonal channel, and the closed form
    `joinWit a b` in the `P`-channel. -/
theorem invD_join {d : Bool} {m1 mIn mOut a b : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true) (h : modWk m1 mIn = true)
    (ha : invD d m1 mIn mOut a = true) (hb : invD d m1 mIn mOut b = true)
    (hwa : modWk a mOut = true) (hwb : modWk b mOut = true) :
    ∃ c : Modality, Modality.le a c = true ∧ Modality.le b c = true ∧
      invD d m1 mIn mOut c = true := by
  cases d with
  | true =>
    have hm1 : m1 = mIn := hE rfl
    subst hm1
    have haEq : a = mOut := by
      revert ha
      obtain ⟨la, ua⟩ := m1; obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := a
      cases la <;> cases ua <;> cases lc <;> cases uc <;> cases ld <;> cases ud <;> decide
    have hbEq : b = mOut := by
      revert hb
      obtain ⟨la, ua⟩ := m1; obtain ⟨lc, uc⟩ := mOut; obtain ⟨le, ue⟩ := b
      cases la <;> cases ua <;> cases lc <;> cases uc <;> cases le <;> cases ue <;> decide
    refine ⟨a, mod_le_refl a, ?_, ha⟩
    rw [hbEq, haEq]
    exact mod_le_refl mOut
  | false =>
    have hPf : P mIn m1 = true := hP rfl
    have h1 := List.all_eq_true.mp invD_join_false_all m1 (mem_mods6 m1)
    have h2 := List.all_eq_true.mp h1 mIn (mem_mods6 mIn)
    have h3 := List.all_eq_true.mp h2 mOut (mem_mods6 mOut)
    have h4 := List.all_eq_true.mp h3 a (mem_mods6 a)
    have h5 := List.all_eq_true.mp h4 b (mem_mods6 b)
    rw [hPf, h, ha, hb, hwa, hwb] at h5
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h5
    exact ⟨joinWit a b, h5.1.1, h5.1.2, h5.2⟩

/-! ## S-5f-3 — the four-context invariant `CtxInvD`

`typing_modMorphism` replays a derivation in a *transported* context whose entry modalities have
been weakened by the calling rule.  The entrywise data it needs is

* same types and same active loans on the input side (`ty`, `loans`) and on the output side
  (`tyOut`, `loansOut`) — these are what the rules actually read (`canBorrow`, the types of the
  rule-introduced head entries), so a rule can be replayed on the transported side at all;
* `wk`: the input modalities are `modWk`-related;
* `inv`: the channel invariant `invD (fl z)` on the four modalities of entry `z`, which by
  `invD_wk` already yields the *output* modality morphism (`CtxInvD.outWk`).

`fl z` is the per-entry channel flag (`true` = diagonal, `false` = `P`-channel table).

The lifts below are the context-level counterparts of the pointwise `invD_*` lemmas: they mirror
`CtxWkMod.{refl,cons,shiftR,cut,popLocal,addLoan,tail,setMod}` one for one, and add the three
combinators (`comp`, `join`, `tSub_step`) that the chained rules, the `tCase` family and `tSub`
consume.  Every witness is a closed form (`joinWit`, `if fl z then mOut else m₂`), so nothing here
needs `Classical.choice`.

### Loans: why there is no global `typing_out_loans`

A *single* derivation does **not** preserve an entry's loan list, so `typing_out_ty` has no plain
loans mirror:

* `tBorrowOuter` re-runs its body in `Ctx.addLoan Γ_in x ⟨.local r, bk⟩` and returns the body's
  leftover `Γ_out`, so `(Γ_out.get x).loans = ⟨.local r, bk⟩ :: (Γ_in.get x).loans`
  (`ctx_addLoan_get_self`) — the loan list *grows* at the borrow host;
* `tEndReg` cuts with `Ctx.cut k`, whose non-surviving branch sets `loans := []` and whose
  surviving branch filters by `Loan.survivesCut` (`entryCut_loans_nil`) — the loan list *shrinks*.

What the transport needs is the *parallel* equation (source context vs. transported context, at the
same stage), which is exactly `loans`/`loansOut` above: every rule either records the same loan on
both sides (`addLoan`) or edits both sides identically (`cut`, `popLocal`), so the lift lemmas below
keep it.  The `popLocal` arithmetic that a per-rule loans argument needs is landed as
`loan_strengthen_shiftR` / `filterMap_strengthen_map_shiftR` below. -/

/-- The closed-form join witness is diagonal on equal modalities. -/
theorem joinWit_diag (m : Modality) : joinWit m m = m := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

set_option maxHeartbeats 4000000 in
/-- `invD_join` with the witness made explicit (`joinWit`), so that the context-level join can be
    built choice-free. -/
theorem invD_joinWit {d : Bool} {m1 mIn mOut a b : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true) (h : modWk m1 mIn = true)
    (ha : invD d m1 mIn mOut a = true) (hb : invD d m1 mIn mOut b = true)
    (hwa : modWk a mOut = true) (hwb : modWk b mOut = true) :
    Modality.le a (joinWit a b) = true ∧ Modality.le b (joinWit a b) = true ∧
      invD d m1 mIn mOut (joinWit a b) = true := by
  cases d with
  | true =>
    have haEq : a = mOut := (invD_true_eq ha).2
    have hbEq : b = mOut := (invD_true_eq hb).2
    have hj : joinWit a b = a := by rw [haEq, hbEq, joinWit_diag]
    refine ⟨?_, ?_, ?_⟩
    · rw [hj]; exact mod_le_refl a
    · rw [hj, hbEq, haEq]; exact mod_le_refl mOut
    · rw [hj]; exact ha
  | false =>
    have hPf : P mIn m1 = true := hP rfl
    have h1 := List.all_eq_true.mp invD_join_false_all m1 (mem_mods6 m1)
    have h2 := List.all_eq_true.mp h1 mIn (mem_mods6 mIn)
    have h3 := List.all_eq_true.mp h2 mOut (mem_mods6 mOut)
    have h4 := List.all_eq_true.mp h3 a (mem_mods6 a)
    have h5 := List.all_eq_true.mp h4 b (mem_mods6 b)
    rw [hPf, h, ha, hb, hwa, hwb] at h5
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h5
    exact ⟨h5.1.1, h5.1.2, h5.2⟩

set_option maxHeartbeats 4000000 in
/-- `tSub` with an explicit (choice-free) witness: the transported side keeps `m₂` on the
    `P`-channel and takes the source output `mOut` on the diagonal channel. -/
theorem invD_tSub_wit {d : Bool} {m1 mIn mMid mOut m2 : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h : modWk m1 mIn = true) (hi : invD d m1 mIn mMid m2 = true)
    (hle : Modality.le mMid mOut = true) :
    Modality.le m2 (if d then mOut else m2) = true ∧
      invD d m1 mIn mOut (if d then mOut else m2) = true := by
  cases d with
  | true =>
    have hm1 : m1 = mIn := hE rfl
    have hm2 : m2 = mMid := (invD_true_eq hi).2
    refine ⟨?_, ?_⟩
    · rw [hm2]; exact hle
    · rw [hm1]
      obtain ⟨lb, ub⟩ := mIn; obtain ⟨lc, uc⟩ := mOut; obtain ⟨ld, ud⟩ := m2
      cases lb <;> cases ub <;> cases lc <;> cases uc <;> cases ld <;> cases ud <;> decide
  | false =>
    refine ⟨?_, ?_⟩
    · exact mod_le_refl m2
    · have hPf : P mIn m1 = true := hP rfl
      have h1 := List.all_eq_true.mp invD_tSub_false_all m1 (mem_mods6 m1)
      have h2 := List.all_eq_true.mp h1 mIn (mem_mods6 mIn)
      have h3 := List.all_eq_true.mp h2 mMid (mem_mods6 mMid)
      have h4 := List.all_eq_true.mp h3 m2 (mem_mods6 m2)
      have h5 := List.all_eq_true.mp h4 mOut (mem_mods6 mOut)
      rw [hPf, h, hi, hle] at h5
      exact h5

/-- The four-context invariant of `typing_modMorphism`. -/
structure CtxInvD {tv d n : Nat} (fl : Fin n → Bool) (Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n) : Prop where
  /-- Entry types agree on the input side. -/
  ty : ∀ z : Fin n, (Γ₁.get z).ty = (Γ_in.get z).ty
  /-- Active loans agree on the input side. -/
  loans : ∀ z : Fin n, (Γ₁.get z).loans = (Γ_in.get z).loans
  /-- Entry types agree on the output side. -/
  tyOut : ∀ z : Fin n, (Γ_out.get z).ty = (Γ₂.get z).ty
  /-- Active loans agree on the output side. -/
  loansOut : ∀ z : Fin n, (Γ_out.get z).loans = (Γ₂.get z).loans
  /-- The transported input modality is an earlier state of the source one. -/
  wk : ∀ z : Fin n, modWk ((Γ₁.get z).mod) ((Γ_in.get z).mod) = true
  /-- The channel invariant on the four modalities of entry `z`. -/
  inv : ∀ z : Fin n,
    invD (fl z) ((Γ₁.get z).mod) ((Γ_in.get z).mod) ((Γ_out.get z).mod) ((Γ₂.get z).mod) = true

/-- Diagonal entries have literally equal modalities on both sides. -/
theorem CtxInvD.hE {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) :
    ∀ z : Fin n, fl z = true → (Γ₁.get z).mod = (Γ_in.get z).mod := by
  intro z hz
  have hi := h.inv z
  rw [hz] at hi
  exact (invD_true_eq hi).1

/-- `P`-channel entries satisfy the side condition `P`. -/
theorem CtxInvD.hP {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) :
    ∀ z : Fin n, fl z = false → P (Γ_in.get z).mod (Γ₁.get z).mod = true := by
  intro z hz
  have hi := h.inv z
  rw [hz] at hi
  exact invD_false_P hi

/-- The output modality morphism, read off the invariant (`modWk m₂ mOut`). -/
theorem CtxInvD.outWk {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) :
    ∀ z : Fin n, modWk ((Γ₂.get z).mod) ((Γ_out.get z).mod) = true :=
  fun z => invD_wk (h.hE z) (h.hP z) (h.wk z) (h.inv z)

/-- `CtxInvD` holds on the diagonal for identical contexts. -/
theorem CtxInvD.refl {tv d n : Nat} (Γ : Ctx tv d n) :
    CtxInvD (fun _ => true) Γ Γ Γ Γ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => mod_wk_refl _,
   fun z => invD_diag (Γ.get z).mod⟩

/-- Extending all four contexts with rule-introduced head entries (`cons`, the dual of `tail`).
    The head entry is fixed by the rule on both sides and lives in the diagonal channel. -/
theorem CtxInvD.cons {tv d n : Nat} {fl : Fin (n+1) → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD (fun z => fl z.succ) Γ₁ Γ_in Γ_out Γ₂) (bIn bOut : CtxEntry tv d)
    (hinv : invD (fl 0) bIn.mod bIn.mod bOut.mod bOut.mod = true) :
    CtxInvD fl (Ctx.extend bIn Γ₁) (Ctx.extend bIn Γ_in) (Ctx.extend bOut Γ_out)
      (Ctx.extend bOut Γ₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.ty j
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.loans j
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.tyOut j
  · intro z
    cases z using Fin.cases with
    | zero => rfl
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.loansOut j
  · intro z
    cases z using Fin.cases with
    | zero => exact mod_wk_refl _
    | succ j => rw [ctx_get_succ, ctx_get_succ]; exact h.wk j
  · intro z
    cases z using Fin.cases with
    | zero => exact hinv
    | succ j =>
        rw [ctx_get_succ, ctx_get_succ, ctx_get_succ, ctx_get_succ]
        exact h.inv j

/-- A lexical region shift preserves the invariant (it leaves modalities alone). -/
theorem CtxInvD.shiftR {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) :
    CtxInvD fl (Ctx.shiftR Γ₁) (Ctx.shiftR Γ_in) (Ctx.shiftR Γ_out) (Ctx.shiftR Γ₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.ty z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.loans z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.tyOut z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get, entryShiftR, entryShiftR, h.loansOut z]
  · intro z; rw [ctx_shiftR_get, ctx_shiftR_get]; exact h.wk z
  · intro z
    rw [ctx_shiftR_get, ctx_shiftR_get, ctx_shiftR_get, ctx_shiftR_get]
    exact h.inv z

set_option maxHeartbeats 4000000 in
/-- `end-reg` cutting preserves the invariant, *provided* the source input and the source output
    entries die together (`hs`) and a dying entry's two outputs are already dead (`hk`).  Both are
    necessary: the `P`-channel table has no `le`-step out of `⟨_, u0⟩`, so a killed input pair only
    ever reaches itself — exactly the extra information the `tEndReg` case must supply. -/
theorem CtxInvD.cut {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) (k : Fin d)
    (hs : ∀ z : Fin n, (Γ_out.get z).ty.survivesCut k = (Γ₁.get z).ty.survivesCut k)
    (hk : ∀ z : Fin n, (Γ₁.get z).ty.survivesCut k = false →
      (Γ_out.get z).mod = killMod ((Γ_in.get z).mod) ∧
        (Γ₂.get z).mod = killMod ((Γ₁.get z).mod)) :
    CtxInvD fl (Ctx.cut k Γ₁) (Ctx.cut k Γ_in) (Ctx.cut k Γ_out) (Ctx.cut k Γ₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_cut_get, ctx_cut_get, entryCut_ty, entryCut_ty, h.ty z]
  · intro z
    rw [ctx_cut_get, ctx_cut_get, entryCut, entryCut, h.ty z]
    by_cases hc : (Γ_in.get z).ty.survivesCut k = true
    · simp only [hc, ↓reduceIte, h.loans z]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  · intro z; rw [ctx_cut_get, ctx_cut_get, entryCut_ty, entryCut_ty, h.tyOut z]
  · intro z
    rw [ctx_cut_get, ctx_cut_get, entryCut, entryCut, h.tyOut z]
    by_cases hc : (Γ₂.get z).ty.survivesCut k = true
    · simp only [hc, ↓reduceIte, h.loansOut z]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  · intro z
    rw [ctx_cut_get, ctx_cut_get, entryCut, entryCut, h.ty z]
    by_cases hc : (Γ_in.get z).ty.survivesCut k = true
    · simp only [hc, ↓reduceIte]; exact h.wk z
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact mod_wk_kill (h.wk z)
  · intro z
    rw [ctx_cut_get, ctx_cut_get, ctx_cut_get, ctx_cut_get, entryCut, entryCut, entryCut, entryCut,
      h.ty z, h.tyOut z]
    have hsAB : (Γ₂.get z).ty.survivesCut k = (Γ_in.get z).ty.survivesCut k := by
      rw [← h.ty z, ← h.tyOut z]
      exact hs z
    by_cases hc : (Γ_in.get z).ty.survivesCut k = true
    · have hc2 : (Γ₂.get z).ty.survivesCut k = true := by rw [hsAB]; exact hc
      rw [hc, hc2]
      simp only [↓reduceIte]
      exact h.inv z
    · have hfin : (Γ_in.get z).ty.survivesCut k = false := by
        cases hb : (Γ_in.get z).ty.survivesCut k with
        | false => rfl
        | true => exact absurd hb hc
      have hf1 : (Γ₁.get z).ty.survivesCut k = false := by rw [← h.ty z]; exact hfin
      have hfo : (Γ_out.get z).ty.survivesCut k = false := by rw [hs z]; exact hf1
      have hf2 : (Γ₂.get z).ty.survivesCut k = false := by rw [hsAB]; exact hfin
      obtain ⟨ho, h2⟩ := hk z hf1
      rw [hfin, hf1, hfo, hf2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact invD_killed (h.inv z) ho h2

/-- Region-`0` exit preserves the invariant (it leaves modalities alone, like `shiftR`). -/
theorem CtxInvD.popLocal {tv d n : Nat} {fl : Fin n → Bool}
    {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv (d+1) n} (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) :
    CtxInvD fl (Ctx.popLocal Γ₁) (Ctx.popLocal Γ_in) (Ctx.popLocal Γ_out) (Ctx.popLocal Γ₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.ty z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.loans z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.tyOut z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get, entryPop, entryPop, h.loansOut z]
  · intro z; rw [ctx_popLocal_get, ctx_popLocal_get]; exact h.wk z
  · intro z
    rw [ctx_popLocal_get, ctx_popLocal_get, ctx_popLocal_get, ctx_popLocal_get]
    exact h.inv z

/-- Recording the same loan on the same host in all four contexts preserves the invariant. -/
theorem CtxInvD.addLoan {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) (x : Fin n) (l : Loan d) :
    CtxInvD fl (Ctx.addLoan Γ₁ x l) (Ctx.addLoan Γ_in x l) (Ctx.addLoan Γ_out x l)
      (Ctx.addLoan Γ₂ x l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [addLoan_ty, addLoan_ty]; exact h.ty z
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_addLoan_get_self, ctx_addLoan_get_self]
      exact congrArg (List.cons l) (h.loans x)
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.loans z
  · intro z; rw [addLoan_ty, addLoan_ty]; exact h.tyOut z
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_addLoan_get_self, ctx_addLoan_get_self]
      exact congrArg (List.cons l) (h.loansOut x)
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.loansOut z
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_addLoan_get_self, ctx_addLoan_get_self]; exact h.wk x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz]; exact h.wk z
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_addLoan_get_self, ctx_addLoan_get_self, ctx_addLoan_get_self,
        ctx_addLoan_get_self]
      exact h.inv x
    · rw [ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz, ctx_addLoan_get_ne _ _ hz,
        ctx_addLoan_get_ne _ _ hz]
      exact h.inv z

/-- Dropping the common head entries (`tail`). -/
theorem CtxInvD.tail {tv d n : Nat} {fl : Fin (n+1) → Bool} {bIn bOut : CtxEntry tv d}
    {A B C D : Ctx tv d n}
    (h : CtxInvD fl (Ctx.extend bIn A) (Ctx.extend bIn B) (Ctx.extend bOut C)
      (Ctx.extend bOut D)) :
    CtxInvD (fun z => fl z.succ) A B C D :=
  ⟨fun z => by have hh := h.ty z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.loans z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.tyOut z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.loansOut z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by have hh := h.wk z.succ; rwa [ctx_get_succ, ctx_get_succ] at hh,
   fun z => by
     have hh := h.inv z.succ
     rwa [ctx_get_succ, ctx_get_succ, ctx_get_succ, ctx_get_succ] at hh⟩

/-- Replacing the same entry's four modalities by an `invD`-related quadruple (`vVar` and the
    rule-introduced head updates). -/
theorem CtxInvD.setMod {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂) (x : Fin n) {m₁ mIn mOut m₂ : Modality}
    (hmwk : modWk m₁ mIn = true) (hinv : invD (fl x) m₁ mIn mOut m₂ = true) :
    CtxInvD fl (Ctx.setMod Γ₁ x m₁) (Ctx.setMod Γ_in x mIn) (Ctx.setMod Γ_out x mOut)
      (Ctx.setMod Γ₂ x m₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [ctx_setMod_ty Γ₁ x m₁ z, ctx_setMod_ty Γ_in x mIn z, h.ty z]
  · intro z; rw [ctx_setMod_loans Γ₁ x m₁ z, ctx_setMod_loans Γ_in x mIn z, h.loans z]
  · intro z; rw [ctx_setMod_ty Γ_out x mOut z, ctx_setMod_ty Γ₂ x m₂ z, h.tyOut z]
  · intro z; rw [ctx_setMod_loans Γ_out x mOut z, ctx_setMod_loans Γ₂ x m₂ z, h.loansOut z]
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_setMod_get_self, ctx_setMod_get_self]; exact hmwk
    · rw [ctx_setMod_get_ne _ Γ₁ hz, ctx_setMod_get_ne _ Γ_in hz]; exact h.wk z
  · intro z
    by_cases hz : x = z
    · rw [← hz, ctx_setMod_get_self, ctx_setMod_get_self, ctx_setMod_get_self,
        ctx_setMod_get_self]
      exact hinv
    · rw [ctx_setMod_get_ne _ Γ₁ hz, ctx_setMod_get_ne _ Γ_in hz, ctx_setMod_get_ne _ Γ_out hz,
        ctx_setMod_get_ne _ Γ₂ hz]
      exact h.inv z

/-- Chained rules, correctly wired: the second stage's invariant relates `mMid` (source) with `mA`
    (transported), so the two channels chain by transitivity of the reachability table. -/
set_option maxHeartbeats 8000000 in
theorem invD_comp_chain {d : Bool} {m1 mIn mMid mA mOut m2 : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h1 : invD d m1 mIn mMid mA = true) (h2 : invD d mMid mA mOut m2 = true) :
    invD d m1 mIn mOut m2 = true := by
  obtain ⟨l1, u1⟩ := m1; obtain ⟨l2, u2⟩ := mIn; obtain ⟨l3, u3⟩ := mMid
  obtain ⟨l4, u4⟩ := mA; obtain ⟨l5, u5⟩ := mOut; obtain ⟨l6, u6⟩ := m2
  revert hE hP h1 h2
  cases d <;> cases l1 <;> cases u1 <;> cases l2 <;> cases u2 <;> cases l3 <;> cases u3 <;>
    cases l4 <;> cases u4 <;> cases l5 <;> cases u5 <;> cases l6 <;> cases u6 <;> decide

/-- Chained rules (`tApp`/`tReplace`/`tResume`): feed one transport into the next. -/
theorem CtxInvD.comp {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ A B : Ctx tv d n}
    (h1 : CtxInvD fl Γ₁ Γ_in A B) (h2 : CtxInvD fl A B Γ_out Γ₂) :
    CtxInvD fl Γ₁ Γ_in Γ_out Γ₂ :=
  ⟨h1.ty, h1.loans, h2.tyOut, h2.loansOut, h1.wk,
   fun z => invD_comp_chain (h1.hE z) (h1.hP z) (h1.inv z) (h2.inv z)⟩

/-- Pointwise join of two transported output contexts (witness `joinWit`), keeping the first one's
    types and active loans. -/
def Ctx.joinMod {tv d n : Nat} (Γa Γb : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun z => ⟨(Γa.get z).ty, joinWit (Γa.get z).mod (Γb.get z).mod, (Γa.get z).loans⟩)

theorem ctx_joinMod_get {tv d n : Nat} (Γa Γb : Ctx tv d n) (z : Fin n) :
    (Ctx.joinMod Γa Γb).get z
      = ⟨(Γa.get z).ty, joinWit (Γa.get z).mod (Γb.get z).mod, (Γa.get z).loans⟩ :=
  Ctx.ofFn_get n _ z

set_option maxHeartbeats 4000000 in
/-- The `tCase` family: two transported output contexts below the same source output have a common
    `le`-upper bound that is again in the invariant (`invD_join` entrywise). -/
theorem CtxInvD.join {tv d n : Nat} {fl : Fin n → Bool}
    {Γ₁ Γ_in Γ_out Γ₂A Γ₂B : Ctx tv d n}
    (hA : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂A) (hB : CtxInvD fl Γ₁ Γ_in Γ_out Γ₂B)
    (hwa : ∀ z : Fin n, modWk ((Γ₂A.get z).mod) ((Γ_out.get z).mod) = true)
    (hwb : ∀ z : Fin n, modWk ((Γ₂B.get z).mod) ((Γ_out.get z).mod) = true) :
    CtxInvD fl Γ₁ Γ_in Γ_out (Ctx.joinMod Γ₂A Γ₂B) ∧
      (∀ z : Fin n, Modality.le ((Γ₂A.get z).mod) ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true) ∧
      (∀ z : Fin n, Modality.le ((Γ₂B.get z).mod) ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true) := by
  have hj : ∀ z : Fin n, Modality.le ((Γ₂A.get z).mod) ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true ∧
      Modality.le ((Γ₂B.get z).mod) ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true ∧
      invD (fl z) ((Γ₁.get z).mod) ((Γ_in.get z).mod) ((Γ_out.get z).mod)
        ((Ctx.joinMod Γ₂A Γ₂B).get z).mod = true := by
    intro z
    have hJ := invD_joinWit (hA.hE z) (hA.hP z) (hA.wk z) (hA.inv z) (hB.inv z) (hwa z) (hwb z)
    rw [ctx_joinMod_get]
    exact hJ
  refine ⟨⟨hA.ty, hA.loans, ?_, ?_, hA.wk, ?_⟩, ?_, ?_⟩
  · intro z; rw [ctx_joinMod_get]; exact hA.tyOut z
  · intro z; rw [ctx_joinMod_get]; exact hA.loansOut z
  · intro z; exact (hj z).2.2
  · intro z; exact (hj z).1
  · intro z; exact (hj z).2.1

/-- The `tSub` witness context: `mOut` on the diagonal channel, `m₂` unchanged on the `P`-channel. -/
def Ctx.subMod {tv d n : Nat} (fl : Fin n → Bool) (Γ_out Γ₂ : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun z =>
    ⟨(Γ₂.get z).ty, if fl z then (Γ_out.get z).mod else (Γ₂.get z).mod, (Γ₂.get z).loans⟩)

theorem ctx_subMod_get {tv d n : Nat} (fl : Fin n → Bool) (Γ_out Γ₂ : Ctx tv d n) (z : Fin n) :
    (Ctx.subMod fl Γ_out Γ₂).get z
      = ⟨(Γ₂.get z).ty, if fl z then (Γ_out.get z).mod else (Γ₂.get z).mod, (Γ₂.get z).loans⟩ :=
  Ctx.ofFn_get n _ z

set_option maxHeartbeats 4000000 in
/-- `tSub`: a source-side leftover weakening is consumed by transporting the witness entrywise
    (`invD_tSub_wit`), with the closed-form `Ctx.subMod` as the new transported output. -/
theorem CtxInvD.tSub_step {tv d n : Nat} {fl : Fin n → Bool}
    {Γ₁ Γ_in Γ_mid Γ_out Γ₂ : Ctx tv d n}
    (h : CtxInvD fl Γ₁ Γ_in Γ_mid Γ₂) (hle : CtxLe Γ_mid Γ_out) :
    CtxInvD fl Γ₁ Γ_in Γ_out (Ctx.subMod fl Γ_out Γ₂) ∧
      (∀ z : Fin n, Modality.le ((Γ₂.get z).mod) ((Ctx.subMod fl Γ_out Γ₂).get z).mod = true) := by
  have hw : ∀ z : Fin n, Modality.le ((Γ₂.get z).mod) ((Ctx.subMod fl Γ_out Γ₂).get z).mod = true ∧
      invD (fl z) ((Γ₁.get z).mod) ((Γ_in.get z).mod) ((Γ_out.get z).mod)
        ((Ctx.subMod fl Γ_out Γ₂).get z).mod = true := by
    intro z
    have hwz := invD_tSub_wit (h.hE z) (h.hP z) (h.wk z) (h.inv z) (hle z).2.2
    rw [ctx_subMod_get]
    exact hwz
  refine ⟨⟨h.ty, h.loans, ?_, ?_, h.wk, ?_⟩, ?_⟩
  · intro z; rw [ctx_subMod_get]; exact (hle z).1.trans (h.tyOut z)
  · intro z; rw [ctx_subMod_get]; exact (hle z).2.1.trans (h.loansOut z)
  · intro z; exact (hw z).2
  · intro z; exact (hw z).1

/-! ### The `popLocal` loan arithmetic

Needed by any *per-rule* loans argument (`tLet`, `tBorrowLocal`): region-`0` exit drops exactly the
depth-`0` loans and undoes the lexical region shift on the remaining ones. -/

/-- Strengthening after a lexical region shift is the identity. -/
theorem loan_strengthen_shiftR {d : Nat} (l : Loan d) :
    Loan.strengthen (Loan.shiftR l) = some l := by
  obtain ⟨r, k⟩ := l
  cases r <;> rfl

/-- Depth-`0` loans vanish on region-`0` exit. -/
theorem loan_strengthen_local_zero {d : Nat} (bk : BorrowKind) :
    Loan.strengthen ((⟨.local 0, bk⟩ : Loan (d+1))) = none := rfl

/-- `popLocal` undoes a lexical region shift on loan lists. -/
theorem filterMap_strengthen_map_shiftR {d : Nat} (ls : List (Loan d)) :
    (ls.map Loan.shiftR).filterMap Loan.strengthen = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, List.filterMap_cons, loan_strengthen_shiftR, ih]

end Irinquia.Proofs
