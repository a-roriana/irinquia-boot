import Init.Omega
import Typing
import Usage
import Syntax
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


end Irinquia.Proofs
