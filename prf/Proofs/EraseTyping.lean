import Proofs.FaithfulBridge
import Proofs.TypingMorph

namespace Irinquia.Proofs

/-! ## The phantom protocol state: `stripQ`

`stripQ` (defined in `Proofs.FaithfulBridge`, where the usage invariant needs it) erases the
protocol state stored in `contP` types, which no predicate of the fragment inspects.  A
fragment paired with a `Typing` derivation may disagree with it in exactly these state ids
(`SupportedFrag.withAlgAct` introduces its context entry with an arbitrary state), so
"the entry types agree modulo `stripQ`" is the invariant the erasure induction
(`erase_rtping_pos`) carries.  The lemmas below record that every predicate of the fragment
factors through `stripQ`. -/

/-- `stripQ` commutes with the type-variable shift. -/
theorem stripQ_shiftTV {tv d : Nat} :
    ∀ (a : Ty tv d), stripQ a.shiftTV = (stripQ a).shiftTV := by
  intro a
  induction a <;> simp_all [Ty.shiftTV]

/-- `stripQ` commutes with type-variable substitution. -/
theorem stripQ_substTV {tv' d : Nat} :
    ∀ (a : Ty tv' d) {tv : Nat} (ρ : Fin tv' → Ty tv d),
      stripQ (a.substTV ρ) = (stripQ a).substTV (fun i => stripQ (ρ i)) := by
  intro a
  induction a with
  | «var» i => intro tv ρ; simp only [stripQ_var, Ty.substTV]
  | unit => intro tv ρ; simp only [Ty.substTV, stripQ_unit]
  | bot => intro tv ρ; simp only [Ty.substTV, stripQ_bot]
  | prod a b iha ihb =>
      intro tv ρ; simp only [Ty.substTV, stripQ_prod, iha, ihb]
  | sum a b iha ihb =>
      intro tv ρ; simp only [Ty.substTV, stripQ_sum, iha, ihb]
  | mu body ih =>
      intro tv ρ; simp only [Ty.substTV, stripQ_mu]
      rw [ih (tv := tv + 1)]
      have hρ : (fun i => stripQ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i))
          = (fun i => Fin.cases (Ty.var 0) (fun j => (stripQ (ρ j)).shiftTV) i) := by
        funext i
        cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, stripQ_var]
        | succ j => simp only [Fin.cases_succ, stripQ_shiftTV]
      rw [hρ]
  | arrow r m a b iha ihb =>
      intro tv ρ; simp only [Ty.substTV, stripQ_arrow, iha, ihb]
  | forallTy k body ih =>
      intro tv ρ; simp only [Ty.substTV, stripQ_forallTy]
      rw [ih (tv := tv + 1)]
      have hρ : (fun i => stripQ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i))
          = (fun i => Fin.cases (Ty.var 0) (fun j => (stripQ (ρ j)).shiftTV) i) := by
        funext i
        cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, stripQ_var]
        | succ j => simp only [Fin.cases_succ, stripQ_shiftTV]
      rw [hρ]
  | forallReg r m bd a ih =>
      intro tv ρ; simp only [Ty.substTV, stripQ_forallReg, ih]
  | forallMod m1 m2 a ih =>
      intro tv ρ; simp only [Ty.substTV, stripQ_forallMod, ih]
  | forallSig s a ih => intro tv ρ; simp only [Ty.substTV, stripQ_forallSig, ih]
  | algPass r m s aid => intro tv ρ; rfl
  | algAct r m g b aid ih => intro tv ρ; simp only [Ty.substTV, stripQ_algAct, ih]
  | dyn s b ih => intro tv ρ; simp only [Ty.substTV, stripQ_dyn, ih]
  | ref r m a ih => intro tv ρ; simp only [Ty.substTV, stripQ_ref, ih]
  | contP r m g q => intro tv ρ; rfl
  | contD r m g q b ih => intro tv ρ; simp only [Ty.substTV, stripQ_contD, ih]

theorem stripQ_instTV {tv d : Nat} (body : Ty (tv + 1) d) (X : Ty tv d) :
    stripQ (body.instTV X) = (stripQ body).instTV (stripQ X) := by
  simp only [Ty.instTV, stripQ_substTV]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- `stripQ`-congruence of the one-step unfolding of a `μ`-type. -/
theorem stripQ_instTV_mu_congr {tv d : Nat} {b1 b2 : Ty (tv + 1) d}
    (h : stripQ b1 = stripQ b2) :
    stripQ (b1.instTV (.mu b1)) = stripQ (b2.instTV (.mu b2)) := by
  rw [stripQ_instTV, stripQ_instTV]
  rw [show stripQ (.mu b1) = .mu (stripQ b2) from (stripQ_mu _).trans (congrArg Ty.mu h)]
  exact congrArg (fun t => t.instTV (.mu (stripQ b2))) h

/-- A type-variable occurrence count ignores the phantom protocol state. -/
theorem occTV_stripQ {tv d : Nat} : ∀ (n : Nat) (a : Ty tv d),
    Ty.occTV n (stripQ a) = Ty.occTV n a := by
  intro n a
  induction a generalizing n <;> simp_all [Ty.occTV]

theorem muFlat_congr {tv d : Nat} {a b : Ty (tv + 1) d}
    (h : stripQ a = stripQ b) : Ty.muFlat a = Ty.muFlat b := by
  have h2 : Ty.occTV 0 a = Ty.occTV 0 b := by
    rw [← occTV_stripQ 0 a, h, occTV_stripQ 0 b]
  simp only [Ty.muFlat, h2]

/-- `rtOf` ignores the phantom protocol state. -/
theorem rtOf_stripQ {tv d : Nat} (a : Ty tv d) : rtOf (stripQ a) = rtOf a := by
  induction a <;> simp_all [rtOf]

theorem rtOf_congr {tv d : Nat} {a b : Ty tv d} (h : stripQ a = stripQ b) :
    rtOf a = rtOf b := by
  rw [← rtOf_stripQ a, h, rtOf_stripQ b]

/-- `rtOfP` ignores the phantom protocol state. -/
theorem rtOfP_stripQ {tv d : Nat} (σ : Fin d → Nat) (a : Ty tv d) :
    rtOfP σ (stripQ a) = rtOfP σ a := by
  induction a <;> simp_all [rtOfP, rtOf_stripQ]

theorem rtOfP_congr {tv d : Nat} {σ : Fin d → Nat} {a b : Ty tv d}
    (h : stripQ a = stripQ b) : rtOfP σ a = rtOfP σ b := by
  rw [← rtOfP_stripQ σ a, h, rtOfP_stripQ σ b]

/-- `TyPlain` ignores the phantom protocol state. -/
theorem tyPlain_stripQ {tv d : Nat} (a : Ty tv d) : TyPlain (stripQ a) = TyPlain a := by
  induction a <;> simp_all [TyPlain]

theorem tyPlain_congr {tv d : Nat} {a b : Ty tv d} (h : stripQ a = stripQ b) :
    TyPlain a = TyPlain b := by
  rw [← tyPlain_stripQ a, h, tyPlain_stripQ b]

/-- `Ty.wfAt` ignores the phantom protocol state. -/
theorem wfAt_stripQ {tv d : Nat} :
    ∀ (r : Reg d) (a : Ty tv d), Ty.wfAt r (stripQ a) = Ty.wfAt r a := by
  intro r a
  induction a <;> simp_all [Ty.wfAt]

theorem wfAt_congr {tv d : Nat} {r : Reg d} {a b : Ty tv d} (h : stripQ a = stripQ b) :
    Ty.wfAt r a = Ty.wfAt r b := by
  rw [← wfAt_stripQ r a, h, wfAt_stripQ r b]

/-- `noPromptB` ignores the phantom protocol state. -/
theorem noPromptB_stripQ {tv d : Nat} (a : Ty tv d) : noPromptB (stripQ a) = noPromptB a := by
  induction a <;> simp_all [noPromptB]

theorem noPromptB_congr {tv d : Nat} {a b : Ty tv d} (h : stripQ a = stripQ b) :
    noPromptB a = noPromptB b := by
  rw [← noPromptB_stripQ a, h, noPromptB_stripQ b]

/-- `Ty.muFlat` ignores the phantom protocol state. -/
theorem muFlat_stripQ {tv d : Nat} (body : Ty (tv + 1) d) :
    Ty.muFlat (stripQ body) = Ty.muFlat body := by
  simp only [Ty.muFlat, occTV_stripQ]

/-- `SupportedTy` ignores the phantom protocol state. -/
theorem supportedTy_stripQ {tv d : Nat} {Δ : TyEnv tv} :
    ∀ (a : Ty tv d), SupportedTy Δ (stripQ a) = SupportedTy Δ a := by
  intro a
  induction a with
  | mu body ih =>
      simp only [stripQ_mu, SupportedTy, muFlat_stripQ, ih]
  | forallTy k body ih => simp only [stripQ_forallTy, SupportedTy]
  | forallReg r m bd a ih => simp only [stripQ_forallReg, SupportedTy]
  | forallMod m1 m2 a ih => simp only [stripQ_forallMod, SupportedTy]
  | forallSig s a ih => simp only [stripQ_forallSig, SupportedTy]
  | var i => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb => simp only [stripQ_prod, SupportedTy, iha, ihb]
  | sum a b iha ihb => simp only [stripQ_sum, SupportedTy, iha, ihb]
  | arrow r m a b iha ihb =>
      simp only [stripQ_arrow, SupportedTy, wfAt_stripQ, tyPlain_stripQ, iha, ihb]
  | algPass r m s aid => rfl
  | algAct r m g b aid ih => simp only [stripQ_algAct, SupportedTy, ih]
  | dyn s b ih => simp only [stripQ_dyn, SupportedTy]
  | ref r m a ih => simp only [stripQ_ref, SupportedTy, wfAt_stripQ, ih]
  | contP r m g q => rfl
  | contD r m g q b ih => simp only [stripQ_contD, SupportedTy, ih]

theorem supportedTy_congr {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (h : stripQ a = stripQ b) : SupportedTy Δ a = SupportedTy Δ b := by
  rw [← supportedTy_stripQ a, h, supportedTy_stripQ b]

/-- `stripQ`-congruence for the binary type constructors. -/
theorem stripQ_prod_congr {tv d : Nat} {a b a' b' : Ty tv d}
    (h1 : stripQ a = stripQ a') (h2 : stripQ b = stripQ b') :
    stripQ (.prod a b) = stripQ (.prod a' b') := by
  rw [stripQ_prod, stripQ_prod, h1, h2]

theorem stripQ_sum_congr {tv d : Nat} {a b a' b' : Ty tv d}
    (h1 : stripQ a = stripQ a') (h2 : stripQ b = stripQ b') :
    stripQ (.sum a b) = stripQ (.sum a' b') := by
  rw [stripQ_sum, stripQ_sum, h1, h2]

theorem stripQ_arrow_congr {tv d : Nat} {r : Reg d} {m : Modality} {a b a' b' : Ty tv d}
    (h1 : stripQ a = stripQ a') (h2 : stripQ b = stripQ b') :
    stripQ (.arrow r m a b) = stripQ (.arrow r m a' b') := by
  rw [stripQ_arrow, stripQ_arrow, h1, h2]

theorem stripQ_ref_congr {tv d : Nat} {r : Reg d} {m : Modality} {a a' : Ty tv d}
    (h : stripQ a = stripQ a') : stripQ (.ref r m a) = stripQ (.ref r m a') := by
  rw [stripQ_ref, stripQ_ref, h]

theorem stripQ_mu_congr {tv d : Nat} {a a' : Ty (tv + 1) d}
    (h : stripQ a = stripQ a') : stripQ (.mu a) = stripQ (.mu a') := by
  rw [stripQ_mu, stripQ_mu, h]

theorem stripQ_algAct_congr {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {a a' : Ty tv d} {aid : AlgId} (h : stripQ a = stripQ a') :
    stripQ (.algAct r m g a aid) = stripQ (.algAct r m g a' aid) := by
  rw [stripQ_algAct, stripQ_algAct, h]

theorem stripQ_contD_congr {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {q : StateId} {a a' : Ty tv d} (h : stripQ a = stripQ a') :
    stripQ (.contD r m g q a) = stripQ (.contD r m g q a') := by
  rw [stripQ_contD, stripQ_contD, h]

theorem reg_strengthen_shift_inv {d : Nat} {r : Reg (d + 1)} {r' : Reg d}
    (h : r.strengthen = some r') : r = r'.shift := by
  cases r with
  | topReg => simp [Reg.strengthen] at h; subst h; rfl
  | «local» i =>
      cases i using Fin.cases with
      | zero => simp [Reg.strengthen] at h
      | succ j =>
          simp only [Reg.strengthen, Fin.cases_succ, Option.some.injEq] at h
          subst h; rfl

/-- Strengthening is the inverse of the region shift: a type that strengthens to `b` is
    exactly `b` with every region lifted by one. -/
theorem strengthen_shiftR : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → a = b.shiftR
  | _, _, .var _, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .unit, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .bot, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .prod a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [Ty.shiftR, strengthen_shiftR h1, strengthen_shiftR h2]
  | _, _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [Ty.shiftR, strengthen_shiftR h1, strengthen_shiftR h2]
  | _, _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [Ty.shiftR, strengthen_shiftR h1]
  | _, _, .arrow r m a1 a2, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              cases h2 : a2.strengthen with
              | none => simp [Ty.strengthen, hr, h1, h2] at h
              | some a2' =>
                  simp [Ty.strengthen, hr, h1, h2] at h
                  subst h
                  simp [Ty.shiftR, reg_strengthen_shift_inv hr, strengthen_shiftR h1,
                    strengthen_shiftR h2]
  | _, _, .forallTy k body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [Ty.shiftR, strengthen_shiftR h1]
  | _, _, .forallReg r m bd a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases hb : bd.strengthen with
          | none => simp [Ty.strengthen, hr, hb] at h
          | some bd' =>
              cases h1 : a1.strengthen with
              | none => simp [Ty.strengthen, hr, hb, h1] at h
              | some a1' =>
                  simp [Ty.strengthen, hr, hb, h1] at h
                  subst h
                  simp [Ty.shiftR, reg_strengthen_shift_inv hr,
                    reg_strengthen_shift_inv hb, strengthen_shiftR h1]
  | _, _, .forallMod m1 m2 a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [Ty.shiftR, strengthen_shiftR h1]
  | _, _, .forallSig s a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [Ty.shiftR, strengthen_shiftR h1]
  | _, _, .algPass r m s aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          simp [Ty.shiftR, reg_strengthen_shift_inv hr]
  | _, _, .algAct r m g b0 aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : b0.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some b0' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [Ty.shiftR, reg_strengthen_shift_inv hr, strengthen_shiftR h1]
  | _, _, .dyn sig b0, _, h => by
      cases h1 : b0.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some b0' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [Ty.shiftR, strengthen_shiftR h1]
  | _, _, .ref r m a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [Ty.shiftR, reg_strengthen_shift_inv hr, strengthen_shiftR h1]
  | _, _, .contP r m g q, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          simp [Ty.shiftR, reg_strengthen_shift_inv hr]
  | _, _, .contD r m g q a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [Ty.shiftR, reg_strengthen_shift_inv hr, strengthen_shiftR h1]

/-- Strengthening is `stripQ`-natural. -/
theorem stripQ_strengthen {tv d : Nat} {a : Ty tv (d + 1)} {b : Ty tv d}
    (h : a.strengthen = some b) : (stripQ a).strengthen = some (stripQ b) := by
  have hshift : a = b.shiftR := strengthen_shiftR h
  rw [hshift, stripQ_shiftR, ty_strengthen_shiftR]

/-! # Source typing determines its result type (`typing_frag_ty`)

Church-style core terms carry every type annotation (`inl v b`, `inr a v`, `roll body v`,
`absurd a v`, `lam r m a e`, …), so for a fixed term `t` and a fixed input context `Γ_in`
the result type of a `Typing` derivation is unique.  A paired `SupportedFrag` derivation
therefore determines the same type — `aF = a`. -/

/-- `ClosureCtx` preserves entry types pointwise (first conjunct of `ClosureEntry`). -/
theorem closureCtx_ty {tv d n : Nat} {r : Reg d} {m : Modality}
    {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n}
    (h : ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out) :
    ∀ z : Fin n, (Γ_bodyIn.get z).ty = (Γ_in.get z).ty := by
  intro z
  exact (h z).1

/-- `Ctx.shiftR` commutes with `get` on entry types. -/
theorem ctx_shiftR_get_ty {tv d n : Nat} (Γ : Ctx tv d n) (z : Fin n) :
    (Γ.shiftR.get z).ty = (Γ.get z).ty.shiftR := by
  induction Γ with
  | empty => exact Fin.elim0 z
  | extend b Γ ih =>
      cases z using Fin.cases with
      | zero => rfl
      | succ z' => exact ih z'

/-- The unique-result-type property of `Typing` on `SupportedFrag` terms, modulo the phantom
protocol state (`stripQ`): the fragment's context may differ from the typing's in the state ids
of its `contP` entries (exactly what `SupportedFrag.withAlgAct` allows). -/
theorem typing_frag_ty {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (F : Ctx tv d n) (aF : Ty tv d), SupportedFrag Δ F t aF →
      (∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_in.get z).ty) →
      stripQ aF = stripQ a := by
  induction ht with
  | vVar h1 h2 =>
      intro F aF hf hz
      cases hf with | var _ _ => exact hz _
  | vUnit =>
      intro F aF hf hz
      cases hf with | unit _ => rfl
  | vPair h1 h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | pair hf1 hf2 =>
        exact stripQ_prod_congr
          (ih1 F _ hf1 hz)
          (ih2 F _ hf2 fun z => (hz z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
  | vInl h hk ih =>
      intro F aF hf hz
      cases hf with | inl hf1 _ =>
        exact stripQ_sum_congr (ih F _ hf1 hz) rfl
  | vInr h hk ih =>
      intro F aF hf hz
      cases hf with | inr hf1 _ =>
        exact stripQ_sum_congr rfl (ih F _ hf1 hz)
  | vLam hK hC h hdis hwa hwb ih =>
      intro F aF hf hz
      cases hf with | lam _ _ _ _ _ hf1 =>
        exact congrArg (fun t => Ty.arrow _ _ (stripQ _) t) (ih _ _ hf1 (by
          intro z
          cases z using Fin.cases with
          | zero => rfl
          | succ z' =>
              exact (hz z').trans (congrArg stripQ (closureCtx_ty hC z')).symm))
  | tVal h ih =>
      intro F aF hf hz
      cases hf with | val hf1 => exact ih F aF hf1 hz
  | tApp h1 h2 hle ih1 ih2 =>
      intro F aF hf hz
      cases hf with | app hf1 _ =>
        have h := ih1 F _ hf1 hz
        simp only [stripQ_arrow, Ty.arrow.injEq] at h
        exact h.2.2.2
  | tLet h1 hK h2 hdis hls hstr ih1 ih2 =>
      intro F aF hf hz
      cases hf with | letIn hf1 _ _ hf2 hstr2 =>
        have hb := ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact stripQ_shiftR_congr (ih1 F _ hf1 hz)
          | succ z' =>
              simp only [extend_get_succ, ctx_shiftR_get_ty]
              exact stripQ_shiftR_congr
                ((hz z').trans (congrArg stripQ (typing_out_ty h1 z')).symm))
        exact Option.some.inj
          ((stripQ_strengthen hstr2).symm.trans ((congrArg _ hb).trans (stripQ_strengthen hstr)))
  | tSplit h1 h2 hd1 hd2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | split hf1 _ _ _ _ hf2 =>
        have hP := ih1 F _ hf1 hz
        simp only [stripQ_prod, Ty.prod.injEq] at hP
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact hP.2
          | succ z' => cases z' using Fin.cases with
            | zero => exact hP.1
            | succ z'' =>
                exact (hz z'').trans (congrArg stripQ (typing_out_ty h1 z'')).symm)
  | tCase h1 h2 h3 hd1 hd2 ih1 ih2 ih3 =>
      intro F aF hf hz
      cases hf with | case hf1 _ _ _ _ hf2 hf3 _ _ =>
        have hS := ih1 F _ hf1 hz
        simp only [stripQ_sum, Ty.sum.injEq] at hS
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact hS.1
          | succ z' =>
              exact (hz z').trans (congrArg stripQ (typing_out_ty h1 z')).symm)
  | tFix h ih =>
      intro F aF hf hz
      cases hf with | fix hf1 _ _ _ _ =>
        have h := ih F _ hf1 hz
        simp only [stripQ_arrow, Ty.arrow.injEq] at h
        exact h.2.2.1
  | tAbsurd _ _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tBorrowLocal _ _ _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tBorrowOuter _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tNew hl hK hwf h ih =>
      intro F aF hf hz
      cases hf with | new _ _ _ hf1 =>
        exact stripQ_ref_congr (ih F _ hf1 hz)
  | tGet h1 h2 hK h ih =>
      intro F aF hf hz
      cases hf with | get _ _ hf1 =>
        have h := ih F _ hf1 hz
        simp only [stripQ_ref, Ty.ref.injEq] at h
        exact h.2.2
  | tReplace hK h1 h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | replace hf1 hf2 =>
        have h := ih1 F _ hf1 hz
        simp only [stripQ_ref, Ty.ref.injEq] at h
        exact h.2.2
  | tReborrow _ _ =>
      intro F aF hf hz
      nomatch hf
  | tReborrowNested _ _ _ _ _ _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tToDyn _ _ =>
      intro F aF hf hz
      nomatch hf
  | tProjRefFst _ _ =>
      intro F aF hf hz
      nomatch hf
  | tProjRefSnd _ _ =>
      intro F aF hf hz
      nomatch hf
  | tSplitRef _ _ _ _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tCaseRef _ _ _ _ _ _ _ _ =>
      intro F aF hf hz
      nomatch hf
  | tWithAlgPass h1 hl h2 hd ih1 ih2 =>
      intro F aF hf hz
      cases hf with | withAlgPass _ hf1 hf2 =>
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact ih1 F _ hf1 hz
          | succ z' =>
              exact (hz z').trans (congrArg stripQ (typing_out_ty h1 z')).symm)
  | tWithAlgAct hp h1 hl hle h2 hd hls hstr ih1 ih2 =>
      intro F aF hf hz
      cases hf with | withAlgAct _ hf1 hf2 _ =>
        have h := ih1 F _ hf1 hz
        simp only [stripQ_algAct, Ty.algAct.injEq] at h
        exact h.2.2.2.1
  | vRoll h ih =>
      intro F aF hf hz
      cases hf with | roll _ _ _ => rfl
  | tUnroll h1 hm h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | unroll hf1 _ _ _ hf2 =>
        have hM := ih1 F _ hf1 hz
        simp only [stripQ_mu, Ty.mu.injEq] at hM
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact stripQ_instTV_mu_congr hM
          | succ z' =>
              exact (hz z').trans (congrArg stripQ (typing_out_ty h1 z')).symm)
  | vAlgAct _ =>
      intro F aF hf hz
      cases hf with | algAct _ _ _ => rfl
  | vAlgPass =>
      intro F aF hf hz
      cases hf with | algPass _ _ _ => rfl
  | tResume hp hres hdelt hobl hle h1 h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | resume _ hf1 hf2 _ _ =>
        have h := ih1 F _ hf1 hz
        simp only [stripQ_contD, Ty.contD.injEq] at h
        exact h.2.2.2.2
  | tSub h hle ih =>
      intro F aF hf hz
      exact ih F aF hf hz

/-! ## Bound-`0` mirror erasure `zap`

`RTyping` is not type-directed, so a reference-free term can be re-typed at bound `0` at a
*relaxed* type: linear arrows are flattened to `.arrow 0`, references/prompts/handles become
`.unit`, and every component stays well formed at bound `0`.  This is the `zap` translation
used by the `l0`-closure branch of `erase_preserves_typing`. -/

def zap {tv d : Nat} : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (zap a) (zap b)
  | .sum a b            => .sum (zap a) (zap b)
  | .mu body            => .mu (zap body)
  | .arrow _ _ a b      => .arrow 0 (zap a) (zap b)
  | .forallTy _ body    => zap body
  | .forallReg _ _ _ body => zap body
  | .forallMod _ _ body => zap body
  | .forallSig _ body   => zap body
  | .algPass _ _ _ _    => .algPass .unit
  | .algAct _ _ _ ret _ => .algAct (zap ret)
  | .dyn _ _            => .unit
  | .ref _ _ _          => .unit
  | .contP _ _ _ _      => .unit
  | .contD _ _ _ _ _    => .unit

theorem zap_wfB_zero {tv d : Nat} : (a : Ty tv d) → (zap a).wfB 0 = true
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by
      simp only [zap, RTy.wfB, Bool.and_eq_true]
      exact ⟨zap_wfB_zero a, zap_wfB_zero b⟩
  | .sum a b => by
      simp only [zap, RTy.wfB, Bool.and_eq_true]
      exact ⟨zap_wfB_zero a, zap_wfB_zero b⟩
  | .mu body => by
      simp only [zap, RTy.wfB]
      exact zap_wfB_zero body
  | .arrow _ _ a b => by
      simp only [zap, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.zero_le _, zap_wfB_zero a⟩, zap_wfB_zero b⟩
  | .forallTy _ body => by
      simp only [zap]
      exact zap_wfB_zero body
  | .forallReg _ _ _ body => by
      simp only [zap]
      exact zap_wfB_zero body
  | .forallMod _ _ body => by
      simp only [zap]
      exact zap_wfB_zero body
  | .forallSig _ body => by
      simp only [zap]
      exact zap_wfB_zero body
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by
      simp only [zap, RTy.wfB]
      exact zap_wfB_zero ret
  | .dyn _ _ => rfl
  | .ref _ _ _ => rfl
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

theorem zap_modality_lower {tv d : Nat} : (a : Ty tv d) → (zap a).modality.lower = .l0
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by
      simp only [zap, RTy.modality, Modality.meet, Lower.add, zap_modality_lower a,
        zap_modality_lower b]
  | .sum a b => by
      simp only [zap, RTy.modality, Modality.meet, Lower.add, zap_modality_lower a,
        zap_modality_lower b]
  | .mu body => by
      simp only [zap, RTy.modality]
      exact zap_modality_lower body
  | .arrow _ _ _ _ => rfl
  | .forallTy _ body => by
      simp only [zap]
      exact zap_modality_lower body
  | .forallReg _ _ _ body => by
      simp only [zap]
      exact zap_modality_lower body
  | .forallMod _ _ body => by
      simp only [zap]
      exact zap_modality_lower body
  | .forallSig _ body => by
      simp only [zap]
      exact zap_modality_lower body
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ _ _ => rfl
  | .dyn _ _ => rfl
  | .ref _ _ _ => rfl
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

theorem zap_eq_rtOf_of_plain {tv d : Nat} : (a : Ty tv d) → TyPlain a = true →
    zap a = rtOf a
  | .var _ => by intro _; rfl
  | .unit => by intro _; rfl
  | .bot => by intro _; rfl
  | .prod a b => by
      intro h
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain a h1, zap_eq_rtOf_of_plain b h2]
  | .sum a b => by
      intro h
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain a h1, zap_eq_rtOf_of_plain b h2]
  | .mu body => by
      intro h
      simp only [TyPlain] at h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain body h]
  | .arrow r m a b => by
      intro h
      simp only [TyPlain, Bool.and_eq_true] at h
      obtain ⟨⟨hm, hpa⟩, hpb⟩ := h
      have hm' : m.lower = .l0 := lower_eq_of_beq hm
      rw [rtOf_arrow_l0 hm']
      simp only [zap, zap_eq_rtOf_of_plain a hpa, zap_eq_rtOf_of_plain b hpb]
  | .forallTy _ body => by
      intro h
      simp only [TyPlain] at h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain body h]
  | .forallReg _ _ _ body => by
      intro h
      simp only [TyPlain] at h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain body h]
  | .forallMod _ _ body => by
      intro h
      simp only [TyPlain] at h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain body h]
  | .forallSig _ body => by
      intro h
      simp only [TyPlain] at h
      simp only [zap, rtOf, zap_eq_rtOf_of_plain body h]
  | .algPass _ m _ _ => by
      intro h
      simp only [TyPlain] at h
      have hm : m.lower = .l0 := lower_eq_of_beq h
      rw [rtOf_algPass_l0 hm]
      rfl
  | .algAct _ m _ ret _ => by
      intro h
      simp only [TyPlain, Bool.and_eq_true] at h
      obtain ⟨hm, hret⟩ := h
      have hm' : m.lower = .l0 := lower_eq_of_beq hm
      rw [rtOf_algAct_l0 hm']
      simp only [zap, zap_eq_rtOf_of_plain ret hret]
  | .dyn _ _ => by intro h; simp [TyPlain] at h
  | .ref _ _ _ => by intro h; simp [TyPlain] at h
  | .contP _ _ _ _ => by intro h; simp [TyPlain] at h
  | .contD _ _ _ _ _ => by intro h; simp [TyPlain] at h

theorem zap_shiftR {tv d : Nat} : (a : Ty tv d) → zap a.shiftR = zap a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp only [Ty.shiftR, zap, zap_shiftR a, zap_shiftR b]
  | .sum a b => by simp only [Ty.shiftR, zap, zap_shiftR a, zap_shiftR b]
  | .mu body => by simp only [Ty.shiftR, zap, zap_shiftR body]
  | .arrow _ _ a b => by simp only [Ty.shiftR, zap, zap_shiftR a, zap_shiftR b]
  | .forallTy _ body => by simp only [Ty.shiftR, zap, zap_shiftR body]
  | .forallReg _ _ _ body => by simp only [Ty.shiftR, zap, zap_shiftR body]
  | .forallMod _ _ body => by simp only [Ty.shiftR, zap, zap_shiftR body]
  | .forallSig _ body => by simp only [Ty.shiftR, zap, zap_shiftR body]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp only [Ty.shiftR, zap, zap_shiftR ret]
  | .dyn _ _ => rfl
  | .ref _ _ _ => rfl
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

theorem zap_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → zap b = zap a
  | _, _, .var _, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .unit, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .bot, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .prod a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [zap, zap_strengthen h1, zap_strengthen h2]
  | _, _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [zap, zap_strengthen h1, zap_strengthen h2]
  | _, _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [zap, zap_strengthen h1]
  | _, _, .arrow r m a1 a2, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              cases h2 : a2.strengthen with
              | none => simp [Ty.strengthen, hr, h1, h2] at h
              | some a2' =>
                  simp [Ty.strengthen, hr, h1, h2] at h
                  subst h
                  simp [zap, zap_strengthen h1, zap_strengthen h2]
  | _, _, .forallTy k body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [zap, zap_strengthen h1]
  | _, _, .forallReg r m bd a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases hb : bd.strengthen with
          | none => simp [Ty.strengthen, hr, hb] at h
          | some bd' =>
              cases h1 : a1.strengthen with
              | none => simp [Ty.strengthen, hr, hb, h1] at h
              | some a1' =>
                  simp [Ty.strengthen, hr, hb, h1] at h
                  subst h
                  simp [zap, zap_strengthen h1]
  | _, _, .forallMod m1 m2 a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [zap, zap_strengthen h1]
  | _, _, .forallSig s a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [zap, zap_strengthen h1]
  | _, _, .algPass r m s aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          rfl
  | _, _, .algAct r m g b0 aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : b0.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some b0' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [zap, zap_strengthen h1]
  | _, _, .dyn sig b0, _, h => by
      cases h1 : b0.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some b0' =>
          simp [Ty.strengthen, h1] at h
          subst h
          rfl
  | _, _, .ref r m a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              rfl
  | _, _, .contP r m g q, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          rfl
  | _, _, .contD r m g q a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              rfl

/-- Bound-`0` context translation through `zap`. -/
def zCtx {tv d n : Nat} : Ctx tv d n → RCtx n
  | .empty => RCtx.empty
  | .extend b Γ => RCtx.extend (zap b.ty) (zCtx Γ)

theorem zCtx_get {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n) :
    zCtx Γ x = some (zap (Γ.get x).ty) := by
  induction Γ with
  | empty => exact Fin.elim0 x
  | extend b Γ ih =>
      cases x using Fin.cases with
      | zero => rfl
      | succ k => simp only [zCtx, RCtx.extend]; exact ih k

theorem zCtx_shiftR {tv d n : Nat} (Γ : Ctx tv d n) : zCtx (Γ.shiftR) = zCtx Γ := by
  induction Γ with
  | empty => rfl
  | extend b Γ ih => simp only [Ctx.shiftR, zCtx, zap_shiftR b.ty, ih]

theorem ctxPlain_extend {tv d n : Nat} {b : CtxEntry tv d} {Γ : Ctx tv d n}
    (hb : TyPlain b.ty = true) (h : CtxPlain Γ) : CtxPlain (Ctx.extend b Γ) := by
  intro x
  cases x using Fin.cases with
  | zero => exact hb
  | succ k => exact h k

theorem ctxPlain_shiftR {tv d n : Nat} {Γ : Ctx tv d n} (h : CtxPlain Γ) :
    CtxPlain (Γ.shiftR) := by
  intro x
  rw [ctx_shiftR_get_ty, tyPlain_shiftR]
  exact h x

theorem zCtx_eq_rtCtxP_of_plain {tv d n : Nat} {σ : Fin d → Nat} {Γ : Ctx tv d n}
    (h : CtxPlain Γ) : zCtx Γ = rtCtxP σ Γ := by
  funext x
  rw [zCtx_get, rtCtxP_get, zap_eq_rtOf_of_plain (Γ.get x).ty (h x),
    tyPlain_rtOfP_eq_rtOf σ (Γ.get x).ty (h x)]

/-- A context whose entries are all well formed at `r` is unchanged by `filterWf r`. -/
theorem filterWf_eq_of_wfB {n r : Nat} {Γ : RCtx n}
    (h : ∀ x a, Γ x = some a → a.wfB r = true) : RCtx.filterWf r Γ = Γ := by
  funext x
  simp only [RCtx.filterWf]
  cases hx : Γ x with
  | none => rfl
  | some a => simp [h x a hx]

/-- Clamp a prompt environment at `p`: all regions map at most to `p`. -/
def clamp {d : Nat} (σ : Fin d → Nat) (p : Nat) : Fin d → Nat :=
  fun i => if σ i ≤ p then σ i else p

theorem clamp_le {d : Nat} (σ : Fin d → Nat) (p : Nat) (i : Fin d) : clamp σ p i ≤ p := by
  unfold clamp
  split <;> omega

theorem clamp_eq_of_le {d : Nat} {σ : Fin d → Nat} {p : Nat} {i : Fin d}
    (h : σ i ≤ p) : clamp σ p i = σ i := by
  unfold clamp
  split
  · rfl
  · omega

theorem envBound_clamp {d : Nat} (σ : Fin d → Nat) (p : Nat) :
    EnvBound (clamp σ p) (p + 1) := by
  intro i
  have := clamp_le σ p i
  omega

theorem envAntiMono_clamp {d : Nat} {σ : Fin d → Nat} {p : Nat}
    (h : EnvAntiMono σ) : EnvAntiMono (clamp σ p) := by
  intro i j hij
  have hle := h i j hij
  unfold clamp
  split <;> split <;> omega

theorem promptOf_le_of_le {d : Nat} (σ : Fin d → Nat) (hanti : EnvAntiMono σ)
    {r r' : Reg d} (h : Reg.le r r' = true) : promptOf σ r' ≤ promptOf σ r := by
  cases r with
  | topReg =>
      cases r' with
      | topReg => exact Nat.le_refl 0
      | «local» j => simp [Reg.le] at h
  | «local» i =>
      cases r' with
      | topReg => exact Nat.zero_le _
      | «local» j =>
          simp only [Reg.le, decide_eq_true_eq] at h
          exact hanti i j h

theorem promptOf_clamp_eq {d : Nat} {σ : Fin d → Nat} (hanti : EnvAntiMono σ)
    {r r' : Reg d} (h : Reg.le r r' = true) :
    promptOf (clamp σ (promptOf σ r)) r' = promptOf σ r' := by
  cases r' with
  | topReg => rfl
  | «local» j =>
      exact clamp_eq_of_le (promptOf_le_of_le σ hanti h)

theorem lower_cases (l : Lower) : l = .l0 ∨ l = .l1 := by
  cases l <;> simp

theorem lower_eq_l1_of_ne_l0 {l : Lower} (h : ¬ l = .l0) : l = .l1 := by
  cases l with
  | l0 => exact absurd rfl h
  | l1 => rfl

/-! ### Well-formedness of supported types at positive bounds

`SupportedTy` does not by itself bound the regions a type mentions, so the runtime
well-formedness of its erasure is proved in two modes: at `promptOf σ r + 1` under the
region bound `a.wfAt r`, and at an arbitrary positive bound under `EnvBound`.  The two
modes are mutually recursive (a reference payload is checked at its interior bound). -/

theorem supportedTy_arrow_l0 {tv d : Nat} {Δ : TyEnv tv} {r : Reg d} {m : Modality}
    {a b : Ty tv d} (hm : m.lower = .l0) (hs : SupportedTy Δ (.arrow r m a b) = true) :
    TyPlain a = true ∧ TyPlain b = true := by
  change (a.wfAt r && b.wfAt r &&
    (if m.lower == .l1 then m.upper == .u1 else Reg.le .topReg r) &&
    (if m.lower == .l0 then TyPlain a && TyPlain b else true) &&
    SupportedTy Δ a && SupportedTy Δ b) = true at hs
  rw [hm] at hs
  have h1 : (Lower.l0 == Lower.l1) = false := rfl
  have h2 : (Lower.l0 == Lower.l0) = true := rfl
  rw [h1, h2] at hs
  simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, and_assoc] at hs
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩

theorem supportedTy_arrow_l1 {tv d : Nat} {Δ : TyEnv tv} {r : Reg d} {m : Modality}
    {a b : Ty tv d} (hm : m.lower = .l1) (hs : SupportedTy Δ (.arrow r m a b) = true) :
    a.wfAt r = true ∧ b.wfAt r = true ∧ SupportedTy Δ a = true ∧ SupportedTy Δ b = true := by
  change (a.wfAt r && b.wfAt r &&
    (if m.lower == .l1 then m.upper == .u1 else Reg.le .topReg r) &&
    (if m.lower == .l0 then TyPlain a && TyPlain b else true) &&
    SupportedTy Δ a && SupportedTy Δ b) = true at hs
  rw [hm] at hs
  have h1 : (Lower.l1 == Lower.l1) = true := rfl
  have h2 : (Lower.l1 == Lower.l0) = false := rfl
  rw [h1, h2] at hs
  simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, and_assoc] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

theorem supportedTy_wfB_inner {tv d : Nat} {Δ : TyEnv tv} {σ : Fin d → Nat}
    (hanti : EnvAntiMono σ) :
    (a : Ty tv d) → (r : Reg d) → SupportedTy Δ a = true → a.wfAt r = true →
      (rtOfP σ a).wfB (promptOf σ r + 1) = true
  | .var _ => by intro r hs _; simp [SupportedTy] at hs
  | .unit => by intro r _ _; rfl
  | .bot => by intro r _ _; rfl
  | .prod a b => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨supportedTy_wfB_inner hanti a r hs.1 hw.1,
        supportedTy_wfB_inner hanti b r hs.2 hw.2⟩
  | .sum a b => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨supportedTy_wfB_inner hanti a r hs.1 hw.1,
        supportedTy_wfB_inner hanti b r hs.2 hw.2⟩
  | .mu body => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [Ty.wfAt] at hw
      simp only [rtOfP, RTy.wfB]
      exact supportedTy_wfB_inner hanti body r hs.2 hw
  | .arrow r' m a b => by
      by_cases hm : m.lower = .l0
      · intro r hs hw
        obtain ⟨hpa, hpb⟩ := supportedTy_arrow_l0 hm hs
        rw [rtOfP_arrow_l0 hm]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.zero_le _, tyPlain_rtOf_wfB_zero a hpa⟩, tyPlain_rtOf_wfB_zero b hpb⟩
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        intro r hs hw
        obtain ⟨hwr, hwa, hsa, hsb⟩ := supportedTy_arrow_l1 hm1 hs
        change (r'.wfAt r && a.wfAt r && b.wfAt r) = true at hw
        simp only [Bool.and_eq_true] at hw
        have hrt : rtOfP σ (.arrow r' m a b) =
            .arrow (promptOf σ r' + 1) (rtOfP σ a) (rtOfP σ b) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        have hle : promptOf σ r' + 1 ≤ promptOf σ r + 1 := by
          have h := promptOf_le_of_le σ hanti hw.1.1
          omega
        exact ⟨⟨hle, supportedTy_wfB_inner hanti a r' hsa hwr⟩,
          supportedTy_wfB_inner hanti b r' hsb hwa⟩
  | .forallTy _ _ => by intro r hs _; simp [SupportedTy] at hs
  | .forallReg _ _ _ _ => by intro r hs _; simp [SupportedTy] at hs
  | .forallMod _ _ _ => by intro r hs _; simp [SupportedTy] at hs
  | .forallSig _ _ => by intro r hs _; simp [SupportedTy] at hs
  | .algPass r' m s aid => by
      intro r _ hw
      simp only [Ty.wfAt] at hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algPass_l0 hm]; rfl
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (Ty.algPass (tv := tv) (d := d) r' m s aid) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hw) (Nat.lt_succ_self _)
  | .algAct r' m g ret aid => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hcond, hsa⟩ := hs
      obtain ⟨hwr, hwa⟩ := hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algAct_l0 hm]
        simp only [RTy.wfB]
        exact supportedTy_wfB_inner hanti ret r hsa hwa
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (.algAct r' m g ret aid) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hwr) (Nat.lt_succ_self _)
  | .dyn _ _ => by intro r hs _; simp [SupportedTy] at hs
  | .ref r' m a => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true, and_assoc] at hs
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hwa', hcond, hsa⟩ := hs
      obtain ⟨hwr, hwa_r⟩ := hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_ref_l0 hm]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        have hle : promptOf σ r' < promptOf σ r + 1 :=
          Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hwr) (Nat.lt_succ_self _)
        exact ⟨hle, supportedTy_wfB_inner hanti a r' hsa hwa'⟩
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (.ref r' m a) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hwr) (Nat.lt_succ_self _)
  | .contP r' m g q => by
      intro r _ hw
      simp only [Ty.wfAt] at hw
      by_cases hm : m.lower = .l0
      · have hrt : rtOfP σ (Ty.contP (tv := tv) (d := d) r' m g q) = .contP (promptOf σ r') := by
          rw [rtOfP, hm]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hw) (Nat.lt_succ_self _)
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (Ty.contP (tv := tv) (d := d) r' m g q) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact Nat.lt_of_le_of_lt (promptOf_le_of_le σ hanti hw) (Nat.lt_succ_self _)
  | .contD r' m g q ret => by
      intro r hs hw
      simp only [SupportedTy, Bool.and_eq_true, and_assoc] at hs
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hwr, hwa⟩ := hw
      show (RTy.contD (promptOf σ r') (rtOfP σ ret)).wfB (promptOf σ r + 1) = true
      simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, supportedTy_wfB_inner hanti ret r hs.2.2 hwa⟩

theorem supportedTy_wfB {tv d : Nat} {Δ : TyEnv tv} {σ : Fin d → Nat}
    (hanti : EnvAntiMono σ) :
    (a : Ty tv d) → SupportedTy Δ a = true → ∀ bound, 1 ≤ bound → EnvBound σ bound →
      (rtOfP σ a).wfB bound = true
  | .var _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .unit => by intro _ _ _ _; rfl
  | .bot => by intro _ _ _ _; rfl
  | .prod a b => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨supportedTy_wfB hanti a hs.1 bound hb henv,
        supportedTy_wfB hanti b hs.2 bound hb henv⟩
  | .sum a b => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨supportedTy_wfB hanti a hs.1 bound hb henv,
        supportedTy_wfB hanti b hs.2 bound hb henv⟩
  | .mu body => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true] at hs
      simp only [rtOfP, RTy.wfB]
      exact supportedTy_wfB hanti body hs.2 bound hb henv
  | .arrow r m a b => by
      by_cases hm : m.lower = .l0
      · intro hs bound hb henv
        obtain ⟨hpa, hpb⟩ := supportedTy_arrow_l0 hm hs
        rw [rtOfP_arrow_l0 hm]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.zero_le _, tyPlain_rtOf_wfB_zero a hpa⟩, tyPlain_rtOf_wfB_zero b hpb⟩
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        intro hs bound hb henv
        obtain ⟨hwa, hwb, hsa, hsb⟩ := supportedTy_arrow_l1 hm1 hs
        have hrt : rtOfP σ (.arrow r m a b) =
            .arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ b) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        have hple : promptOf σ r + 1 ≤ bound := by
          have := promptOf_lt σ hb henv r
          omega
        exact ⟨⟨hple, supportedTy_wfB_inner hanti a r hsa hwa⟩,
          supportedTy_wfB_inner hanti b r hsb hwb⟩
  | .forallTy _ _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .forallReg _ _ _ _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .forallMod _ _ _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .forallSig _ _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .algPass r m s aid => by
      intro _ bound hb henv
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algPass_l0 hm]; rfl
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (Ty.algPass (tv := tv) (d := d) r m s aid) = .linRes (promptOf σ r) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact promptOf_lt σ hb henv r
  | .algAct r m g ret aid => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true] at hs
      obtain ⟨hcond, hsa⟩ := hs
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algAct_l0 hm]
        simp only [RTy.wfB]
        exact supportedTy_wfB hanti ret hsa bound hb henv
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (.algAct r m g ret aid) = .linRes (promptOf σ r) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact promptOf_lt σ hb henv r
  | .dyn _ _ => by intro hs _ _ _; simp [SupportedTy] at hs
  | .ref r m a => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true, and_assoc] at hs
      obtain ⟨hwa, hcond, hsa⟩ := hs
      by_cases hm : m.lower = .l0
      · rw [rtOfP_ref_l0 hm]
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨promptOf_lt σ hb henv r, supportedTy_wfB_inner hanti a r hsa hwa⟩
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (.ref r m a) = .linRes (promptOf σ r) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact promptOf_lt σ hb henv r
  | .contP r m g q => by
      intro _ bound hb henv
      by_cases hm : m.lower = .l0
      · have hrt : rtOfP σ (Ty.contP (tv := tv) (d := d) r m g q) = .contP (promptOf σ r) := by
          rw [rtOfP, hm]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact promptOf_lt σ hb henv r
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP σ (Ty.contP (tv := tv) (d := d) r m g q) = .linRes (promptOf σ r) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt]
        simp only [RTy.wfB, decide_eq_true_eq]
        exact promptOf_lt σ hb henv r
  | .contD r m g q ret => by
      intro hs bound hb henv
      simp only [SupportedTy, Bool.and_eq_true, and_assoc] at hs
      show (RTy.contD (promptOf σ r) (rtOfP σ ret)).wfB bound = true
      simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨zero_lt_of_one_le hb, supportedTy_wfB hanti ret hs.2.2 bound hb henv⟩

/-- Pointwise agreement of the clamped environment on a type that is well formed at `r`. -/
theorem rtOfP_clamp_eq_of_wfAt {tv d : Nat} {σ : Fin d → Nat} (hanti : EnvAntiMono σ) :
    (a : Ty tv d) → (r : Reg d) → a.wfAt r = true →
      rtOfP (clamp σ (promptOf σ r)) a = rtOfP σ a
  | .var _ => by intro r _; rfl
  | .unit => by intro r _; rfl
  | .bot => by intro r _; rfl
  | .prod a b => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti a r hw.1,
        rtOfP_clamp_eq_of_wfAt hanti b r hw.2]
  | .sum a b => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti a r hw.1,
        rtOfP_clamp_eq_of_wfAt hanti b r hw.2]
  | .mu body => by
      intro r hw
      simp only [Ty.wfAt] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti body r hw]
  | .arrow r' m a b => by
      by_cases hm : m.lower = .l0
      · intro r _
        rw [rtOfP_arrow_l0 hm, rtOfP_arrow_l0 hm]
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        intro r hw
        change (r'.wfAt r && a.wfAt r && b.wfAt r) = true at hw
        simp only [Bool.and_eq_true] at hw
        have hwr := hw.1.1
        have hwa := hw.1.2
        have hwb := hw.2
        have hrt : rtOfP (clamp σ (promptOf σ r)) (.arrow r' m a b) =
            .arrow (promptOf (clamp σ (promptOf σ r)) r' + 1)
              (rtOfP (clamp σ (promptOf σ r)) a) (rtOfP (clamp σ (promptOf σ r)) b) := by
          rw [rtOfP, hm1]; rfl
        have hrt' : rtOfP σ (.arrow r' m a b) =
            .arrow (promptOf σ r' + 1) (rtOfP σ a) (rtOfP σ b) := by
          rw [rtOfP, hm1]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti hwr,
          rtOfP_clamp_eq_of_wfAt hanti a r hwa, rtOfP_clamp_eq_of_wfAt hanti b r hwb]
  | .forallTy _ body => by
      intro r hw
      simp only [Ty.wfAt] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti body r hw]
  | .forallReg r' _ _ body => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true, and_assoc] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti body r hw.2.2]
  | .forallMod _ _ body => by
      intro r hw
      simp only [Ty.wfAt] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti body r hw]
  | .forallSig _ body => by
      intro r hw
      simp only [Ty.wfAt] at hw
      simp only [rtOfP, rtOfP_clamp_eq_of_wfAt hanti body r hw]
  | .algPass r' m s aid => by
      intro r hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algPass_l0 hm, rtOfP_algPass_l0 hm]
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP (clamp σ (promptOf σ r)) (Ty.algPass (tv := tv) (d := d) r' m s aid) =
            .linRes (promptOf (clamp σ (promptOf σ r)) r') := by
          rw [rtOfP, hm1]; rfl
        have hrt' : rtOfP σ (Ty.algPass (tv := tv) (d := d) r' m s aid) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti (show Reg.le r r' = true from hw)]
  | .algAct r' m g ret aid => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hwr, hwa⟩ := hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_algAct_l0 hm, rtOfP_algAct_l0 hm]
        rw [rtOfP_clamp_eq_of_wfAt hanti ret r hwa]
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP (clamp σ (promptOf σ r)) (.algAct r' m g ret aid) =
            .linRes (promptOf (clamp σ (promptOf σ r)) r') := by
          rw [rtOfP, hm1]; rfl
        have hrt' : rtOfP σ (.algAct r' m g ret aid) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti hwr]
  | .dyn _ _ => by intro r _; rfl
  | .ref r' m a => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hwr, hwa⟩ := hw
      by_cases hm : m.lower = .l0
      · rw [rtOfP_ref_l0 hm, rtOfP_ref_l0 hm]
        rw [promptOf_clamp_eq hanti hwr, rtOfP_clamp_eq_of_wfAt hanti a r hwa]
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP (clamp σ (promptOf σ r)) (.ref r' m a) =
            .linRes (promptOf (clamp σ (promptOf σ r)) r') := by
          rw [rtOfP, hm1]; rfl
        have hrt' : rtOfP σ (.ref r' m a) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti hwr]
  | .contP r' m g q => by
      intro r hw
      by_cases hm : m.lower = .l0
      · have hrt : rtOfP (clamp σ (promptOf σ r)) (Ty.contP (tv := tv) (d := d) r' m g q) =
            .contP (promptOf (clamp σ (promptOf σ r)) r') := by
          rw [rtOfP, hm]; rfl
        have hrt' : rtOfP σ (Ty.contP (tv := tv) (d := d) r' m g q) = .contP (promptOf σ r') := by
          rw [rtOfP, hm]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti hw]
      · have hm1 : m.lower = .l1 := lower_eq_l1_of_ne_l0 hm
        have hrt : rtOfP (clamp σ (promptOf σ r)) (Ty.contP (tv := tv) (d := d) r' m g q) =
            .linRes (promptOf (clamp σ (promptOf σ r)) r') := by
          rw [rtOfP, hm1]; rfl
        have hrt' : rtOfP σ (Ty.contP (tv := tv) (d := d) r' m g q) = .linRes (promptOf σ r') := by
          rw [rtOfP, hm1]; rfl
        rw [hrt, hrt', promptOf_clamp_eq hanti hw]
  | .contD r' m g q ret => by
      intro r hw
      simp only [Ty.wfAt, Bool.and_eq_true] at hw
      obtain ⟨hwr, hwa⟩ := hw
      show RTy.contD (promptOf (clamp σ (promptOf σ r)) r')
          (rtOfP (clamp σ (promptOf σ r)) ret) = RTy.contD (promptOf σ r') (rtOfP σ ret)
      rw [promptOf_clamp_eq hanti hwr, rtOfP_clamp_eq_of_wfAt hanti ret r hwa]

theorem rtCtxP_clamp_eq_of_wfAt {tv d n : Nat} {σ : Fin d → Nat} (hanti : EnvAntiMono σ)
    {Γ : Ctx tv d n} {r : Reg d} (h : ∀ z : Fin n, (Γ.get z).ty.wfAt r = true) :
    rtCtxP (clamp σ (promptOf σ r)) Γ = rtCtxP σ Γ := by
  funext z
  rw [rtCtxP_get, rtCtxP_get, rtOfP_clamp_eq_of_wfAt hanti (Γ.get z).ty r (h z)]

/-! ## Bound-`0` re-typing of the reference-free fragment

`noRef` certifies that a term's erasure can be typed at runtime bound `0`, at the relaxed
type `zap a`.  The proof is structural: closures are `l0` (so their body is again a bound-`0`
term), and the only binder obligations are the affine `Or.inl` ones supplied by
`zap_modality_lower`. -/


theorem supportedTy_strengthen {tv d : Nat} {Δ : TyEnv tv} {a : Ty tv (d + 1)}
    {b : Ty tv d} (h : a.strengthen = some b) (ha : SupportedTy Δ a = true) :
    SupportedTy Δ b = true := by
  have hshift := strengthen_shiftR h
  rw [hshift, supportedTy_shiftR] at ha
  exact ha


/-- A value of arrow type has a supported arrow type: the only value constructors producing an
    arrow are variables (whose context entry is supported) and closures (whose rule carries
    `SupportedTy` outright). -/
theorem supportedFrag_val_arrow_supportedTy {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ : Ctx tv d n} {t : Term s tv d n} {A : Ty tv d},
      SupportedFrag Δ Γ t A → s = .val →
      ∀ {r : Reg d} {m : Modality} {a b : Ty tv d}, A = .arrow r m a b →
        SupportedTy Δ A = true := by
  intro s d n Γ t A hf
  induction hf with
  | var x hctx =>
      intro _ r m a b hA
      simpa [hA] using (hctx x).1
  | lam hctx hsty h0 h1 hq hbody =>
      intro _ r m a b hA
      cases hA
      exact hsty
  | unit hctx => intro _ r m a b hA; cases hA
  | pair h1 h2 ih1 ih2 => intro _ r m a b hA; cases hA
  | inl h1 hsty ih => intro _ r m a b hA; cases hA
  | inr h1 hsty ih => intro _ r m a b hA; cases hA
  | algPass hm hctx hsty => intro _ r m a b hA; cases hA
  | algAct hm hctx hsty => intro _ r m a b hA; cases hA
  | roll h1 hmf hsty ih => intro _ r m a b hA; cases hA
  | val h1 ih => intro hval; cases hval
  | letIn h1 hsty hq h2 hstr ih1 ih2 => intro hval; cases hval
  | split h1 s1 s2 q1 q2 h2 ih1 ih2 => intro hval; cases hval
  | new hr hnp hsty h1 ih => intro hval; cases hval
  | get hm hobl h1 ih => intro hval; cases hval
  | replace h1 h2 ih1 ih2 => intro hval; cases hval
  | withAlgPass hm0 h1 h2 ih1 ih2 => intro hval; cases hval
  | withAlgAct hm0 h1 h2 hstr ih1 ih2 => intro hval; cases hval
  | app h1 h2 ih1 ih2 => intro hval; cases hval
  | case h1 s1 s2 q1 q2 h3 h4 hflow h0 ihv ihe1 ihe2 => intro hval; cases hval
  | unroll h1 hmf hsty hq h2 ih1 ih2 => intro hval; cases hval
  | fix h1 hrec hwf hnp hobl ih => intro hval; cases hval
  | resume hmK h1 h2 hb hp ih1 ih2 => intro hval; cases hval

/-! ### Binder obligations with the fragment context separated from the typing context

The usage invariant `usage_lin_gen` already allows the fragment context `F` to differ from the
typing context as long as their entry *types* agree.  The three helpers below expose that
freedom in the shapes the erasure induction needs. -/

theorem binder_upper_eq_u1_of_typing {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out F : Ctx tv d n} {e : Expr tv d n} {b bF : Ty tv d} {m : Modality} {z : Fin n}
    (ht : Typing Δ Γ_in e b Γ_out)
    (hfrag : SupportedFrag Δ F e bF)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_in.get z).ty)
    (hin : (Γ_in.get z).mod = m)
    (hout : (Γ_out.get z).mod.discharged = true)
    (hq : m.lower = .l1 → Upper.le m.upper .u1 = true)
    (hl : m.lower = .l1) : m.upper = .u1 := by
  by_cases hne : m.upper = .u1
  · exact hne
  · have hle := hq hl
    have hup : m.upper = .u0 := by
      cases hu : m.upper with
      | u0 => rfl
      | u1 => exact absurd hu hne
      | uomega => simp [hu, Upper.le] at hle
    have hdep : m = Modality.dep := by
      rcases hmm : m with ⟨lo, up⟩
      have hlo : lo = .l1 := by rw [hmm] at hl; exact hl
      have hup' : up = .u0 := by rw [hmm] at hup; exact hup
      simp [Modality.dep, hlo, hup']
    have hin' : (Γ_in.get z).mod = Modality.dep := by rw [hin, hdep]
    have houtdep := (usage_lin_gen ht F bF hfrag z (hty z)).2.2.2.2.1 hin'
    have hdis' : (Γ_out.get z).mod.lower = .l0 :=
      lower_eq_of_beq (by simpa [Modality.discharged] using hout)
    rw [houtdep] at hdis'
    simp [Modality.dep] at hdis'

theorem usage_binderOK_gen {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_ty Γ_out F : Ctx tv d n} {a aF b bF : Ty tv d} {m mF m_out : Modality}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_ty) e b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨aF, mF, []⟩ F) e bF)
    (haF : stripQ aF = stripQ a)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_ty.get z).ty)
    (hdis : m_out.discharged = true)
    (hq : m.lower = .l1 → Upper.le m.upper .u1 = true)
    (hmod : m.lower = (tyMod Δ a).lower) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := by
    have h := supportedFrag_get_supportedTy hfrag (0 : Fin (n + 1))
    rwa [← supportedTy_congr haF]
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  have hty' : ∀ z : Fin (n + 1),
      stripQ ((Ctx.extend ⟨aF, mF, []⟩ F).get z).ty =
        stripQ ((Ctx.extend ⟨a, m, []⟩ Γ_ty).get z).ty := by
    intro z
    cases z using Fin.cases with
    | zero => exact haF
    | succ k => exact hty k
  cases hl : m.lower with
  | l0 => exact Or.inl (by rw [hlow, ← hmod, hl])
  | l1 =>
      refine Or.inr ?_
      have hmu := binder_upper_eq_u1_of_typing (z := (0 : Fin (n + 1))) ht hfrag hty' rfl
        (by change m_out.discharged = true; exact hdis) hq hl
      have hlin : m = Modality.lin := by
        rcases m with ⟨lo, up⟩
        simp only [Modality.lin]
        rw [show lo = Lower.l1 from hl, show up = Upper.u1 from hmu]
      have htyl : (tyMod Δ a).lower = .l1 := by rw [← hmod, hl]
      have hdis' : m_out.lower = .l0 :=
        lower_eq_of_beq (by simpa [Modality.discharged] using hdis)
      have hkey : oblCount (erase e) (0 : Fin (n + 1)) = 1 :=
        (usage_lin_gen ht (Ctx.extend ⟨aF, mF, []⟩ F) bF hfrag 0 (hty' 0)).2.2.1
          hlin htyl hdis'
      have hce := oblCount_eq_usesLevel (sizeOf (erase e)) (N := n + 1) (erase e) rfl 0
      exact hce.symm.trans hkey

theorem usage_binderOK_loans_gen {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_ty Γ_out F : Ctx tv d n} {a aF b bF : Ty tv d} {m mF m_out : Modality}
    {ls : List (Loan d)} {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_ty) e b (Ctx.extend ⟨a, m_out, ls⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨aF, mF, []⟩ F) e bF)
    (haF : stripQ aF = stripQ a)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_ty.get z).ty)
    (hdis : m_out.discharged = true)
    (hq : m.lower = .l1 → Upper.le m.upper .u1 = true)
    (hmod : m.lower = (tyMod Δ a).lower) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := by
    have h := supportedFrag_get_supportedTy hfrag (0 : Fin (n + 1))
    rwa [← supportedTy_congr haF]
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  have hty' : ∀ z : Fin (n + 1),
      stripQ ((Ctx.extend ⟨aF, mF, []⟩ F).get z).ty =
        stripQ ((Ctx.extend ⟨a, m, []⟩ Γ_ty).get z).ty := by
    intro z
    cases z using Fin.cases with
    | zero => exact haF
    | succ k => exact hty k
  cases hl : m.lower with
  | l0 => exact Or.inl (by rw [hlow, ← hmod, hl])
  | l1 =>
      refine Or.inr ?_
      have hmu := binder_upper_eq_u1_of_typing (z := (0 : Fin (n + 1))) ht hfrag hty' rfl
        (by change m_out.discharged = true; exact hdis) hq hl
      have hlin : m = Modality.lin := by
        rcases m with ⟨lo, up⟩
        simp only [Modality.lin]
        rw [show lo = Lower.l1 from hl, show up = Upper.u1 from hmu]
      have htyl : (tyMod Δ a).lower = .l1 := by rw [← hmod, hl]
      have hdis' : m_out.lower = .l0 :=
        lower_eq_of_beq (by simpa [Modality.discharged] using hdis)
      have hkey : oblCount (erase e) (0 : Fin (n + 1)) = 1 :=
        (usage_lin_gen ht (Ctx.extend ⟨aF, mF, []⟩ F) bF hfrag 0 (hty' 0)).2.2.1
          hlin htyl hdis'
      have hce := oblCount_eq_usesLevel (sizeOf (erase e)) (N := n + 1) (erase e) rfl 0
      exact hce.symm.trans hkey

theorem usage_binderOK_meet_gen {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_ty Γ_out F : Ctx tv d n} {a b bF : Ty tv d} {m m_out : Modality}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_ty) e b
      (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ F) e bF)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_ty.get z).ty)
    (hdis : m_out.discharged = true)
    (hq : (Modality.meet (tyMod Δ a) m).lower = .l1 →
      Upper.le (Modality.meet (tyMod Δ a) m).upper .u1 = true) :
    BinderOK (rtOfP σ a) (erase e) := by
  have hsup : SupportedTy Δ a = true := by
    have h := supportedFrag_get_supportedTy hfrag (0 : Fin (n + 1))
    exact h
  have hlow : (rtOfP σ a).modality.lower = (tyMod Δ a).lower :=
    supportedTy_modality_lower Δ σ a hsup
  cases hl : (tyMod Δ a).lower with
  | l0 => exact Or.inl (by rw [hlow, hl])
  | l1 =>
      have hqlin : (Modality.meet (tyMod Δ a) m).lower = .l1 := by
        show Lower.add (tyMod Δ a).lower m.lower = .l1
        rw [hl]; rfl
      refine usage_binderOK_gen (aF := a) (mF := Modality.meet (tyMod Δ a) m) ht hfrag rfl
        hty hdis hq ?_
      rw [hqlin, hl]

theorem erase_rtping_zero {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      SupportedFrag Δ Γ t a → noRef t = true → ∀ ST : StoreTy,
        RTyping ST 0 (zCtx Γ) (erase t) (zap a) := by
  intro s d n Γ t a hf
  induction hf with
  | var x hctx =>
      rename_i d' n' Γ'
      intro _ ST
      exact .rVar (zCtx_get Γ' x) (zap_wfB_zero (Γ'.get x).ty)
  | unit hctx =>
      intro _ ST
      exact .rUnit
  | pair h1 h2 ih1 ih2 =>
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      exact .rPair (ih1 hnr.1 ST) (ih2 hnr.2 ST)
  | inl h1 hsty ih =>
      intro hnr ST
      simp only [noRef] at hnr
      exact .rInl (ih hnr ST) (zap_wfB_zero _)
  | inr h1 hsty ih =>
      intro hnr ST
      simp only [noRef] at hnr
      exact .rInr (ih hnr ST) (zap_wfB_zero _)
  | algPass hm hctx hsty =>
      intro hnr ST
      simp [noRef] at hnr
  | algAct hm hctx hsty =>
      intro hnr ST
      simp [noRef] at hnr
  | val h1 ih =>
      intro hnr ST
      simp only [noRef] at hnr
      exact .rVal (ih hnr ST)
  | letIn h1 hsty hq h2 hstr ih1 ih2 =>
      rename_i d' n' Γ' e1' e2' a' bBody' b'
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      have h1' := ih1 hnr.1 ST
      have h2' := ih2 hnr.2 ST
      change RTyping ST 0 (RCtx.extend (zap (a'.shiftR)) (zCtx (Γ'.shiftR))) (erase e2')
        (zap bBody') at h2'
      rw [zap_shiftR a', zCtx_shiftR Γ'] at h2'
      rw [← zap_strengthen hstr] at h2'
      exact .rLetReg h1' (zap_wfB_zero a') (zap_wfB_zero b') h2'
        (Or.inl (zap_modality_lower a'))
  | split h1 s1 s2 q1 q2 h2 ih1 ih2 =>
      rename_i d' n' Γ' v' e' a1' a2' b'
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      exact .rSplit (ih1 hnr.1 ST) (ih2 hnr.2 ST)
        ⟨Or.inl (zap_modality_lower a1'), Or.inl (zap_modality_lower a2')⟩
  | new hr hnp hsty h1 ih =>
      intro hnr ST
      simp [noRef] at hnr
  | get hm hobl h1 ih =>
      intro hnr ST
      simp [noRef] at hnr
  | replace h1 h2 ih1 ih2 =>
      intro hnr ST
      simp [noRef] at hnr
  | withAlgPass hm0 h1 h2 ih1 ih2 =>
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      exact .rWithAlgPass (ih1 hnr.1 ST) (ih2 hnr.2 ST) (Or.inl rfl)
  | withAlgAct hm0 h1 h2 hstr ih1 ih2 =>
      intro hnr ST
      simp [noRef] at hnr
  | lam hctx hsty h0 h1 hq hbody ih =>
      rename_i d' n' Γ' r' m' a' b' e'
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      obtain ⟨hm0, hnre⟩ := hnr
      have hm0' : m'.lower = .l0 := lower_eq_of_beq hm0
      obtain ⟨hr, hplain, hnre', hobl⟩ := h0 hm0'
      obtain ⟨hpa, hpb⟩ := supportedTy_arrow_l0 hm0' hsty
      have hbodyty := ih hnre' ST
      change RTyping ST 0 (RCtx.extend (zap a') (zCtx Γ')) (erase e') (zap b') at hbodyty
      rw [zap_eq_rtOf_of_plain b' hpb] at hbodyty
      have hfilt : RCtx.filterWf 0 (zCtx Γ') = zCtx Γ' := by
        refine filterWf_eq_of_wfB (fun x a'' hx => ?_)
        rw [zCtx_get] at hx
        injection hx with hx'
        subst a''
        exact zap_wfB_zero (Γ'.get x).ty
      rw [zap_eq_rtOf_of_plain a' hpa] at hbodyty
      rw [← hfilt] at hbodyty
      change RTyping ST 0 (zCtx Γ') (.lam (erase e')) (.arrow 0 (zap a') (zap b'))
      rw [zap_eq_rtOf_of_plain a' hpa, zap_eq_rtOf_of_plain b' hpb]
      exact .rLam (r := 0) (by omega) (tyPlain_rtOf_wfB_zero a' hpa)
        (tyPlain_rtOf_wfB_zero b' hpb) hbodyty (Or.inl (tyPlain_rtOf_l0 a' hpa))
  | app h1 h2 ih1 ih2 =>
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      exact .rApp (ih1 hnr.1 ST) (ih2 hnr.2 ST)
  | case h1 s1 s2 q1 q2 h3 h4 hflow h0 ihv ihe1 ihe2 =>
      rename_i d' n' Γ' v' e1' e2' a1' a2' b'
      intro hnr ST
      simp only [noRef, Bool.and_eq_true] at hnr
      exact .rCase (ihv hnr.1.1 ST) (ihe1 hnr.1.2 ST) (ihe2 hnr.2 ST)
        (Or.inl (zap_modality_lower a1')) (Or.inl (zap_modality_lower a2'))
  | roll h1 hmf hsty ih =>
      intro hnr ST
      simp [noRef] at hnr
  | unroll h1 hmf hsty hq h2 ih1 ih2 =>
      intro hnr ST
      simp [noRef] at hnr
  | fix h1 hrec hwf hnp hobl ih =>
      intro hnr ST
      simp [noRef] at hnr
  | resume hmK h1 h2 hb hp ih1 ih2 =>
      intro hnr ST
      simp [noRef] at hnr

/-! ## Positive-bound re-typing of supported terms

`erase_rtping_pos` is the main induction: a `SupportedFrag` derivation paired with its
`Typing` derivation erases to a runtime typing at *any* positive bound, at the
prompt-parameterized types, in the prompt-parameterized context of the *fragment* context.

The non-structural steps are the affine closure (re-typed at bound `0` by
`erase_rtping_zero`), the linear closure (its body is re-typed under the clamped environment),
and the prompt scope (its body is re-typed in the extended store typing).

The induction additionally carries the *bound-independent* well-formedness `SW` of the
result type, which the `let`/scope rules need because their body types live one region up:
the body's type is `bBody` with `bBody.strengthen = some b`, and the runtime rule
(`rLetReg`, `rWithAlgAct`) demands the *strengthened* type at the ambient bound.
-/

/-- `SW Δ a`: the erasure of `a` is well formed at every positive bound and every
anti-monotone environment placing all regions below it.  Unlike `SupportedTy`-derived
well-formedness this is a statement about the *erased* type only, so it also covers result
types (`resume`) whose source type is unconstrained. -/
def SW {tv d : Nat} (_Δ : TyEnv tv) (a : Ty tv d) : Prop :=
  ∀ (σ : Fin d → Nat) (b : Nat), 1 ≤ b → EnvAntiMono σ → EnvBound σ b →
    (rtOfP σ a).wfB b = true

theorem sw_of_supportedTy {tv d : Nat} {Δ : TyEnv tv} {a : Ty tv d}
    (h : SupportedTy Δ a = true) : SW Δ a := by
  intro σ b hb hanti henv
  exact supportedTy_wfB hanti a h b hb henv

theorem sw_unit {tv d : Nat} {Δ : TyEnv tv} : SW Δ (.unit : Ty tv d) := by
  intro σ b _ _ _
  rfl

theorem sw_prod {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (ha : SW Δ a) (hb : SW Δ b) : SW Δ (.prod a b) := by
  intro σ n hn hanti henv
  simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
  exact ⟨ha σ n hn hanti henv, hb σ n hn hanti henv⟩

theorem sw_sum {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (ha : SW Δ a) (hb : SW Δ b) : SW Δ (.sum a b) := by
  intro σ n hn hanti henv
  simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
  exact ⟨ha σ n hn hanti henv, hb σ n hn hanti henv⟩

/-- A reference payload inherits the well-formedness of the reference: on an affine reference
the erasure is `.ref p ·`, whose interior bound is `p + 1`. -/
theorem sw_of_ref {tv d : Nat} {Δ : TyEnv tv} {r : Reg d} {m : Modality} {a : Ty tv d}
    (hm : m.lower = .l0) (h : SW Δ (.ref r m a)) : SW Δ a := by
  intro σ b hb hanti henv
  have h1 := h σ b hb hanti henv
  rw [rtOfP_ref_l0 hm] at h1
  simp only [RTy.wfB, Bool.and_eq_true] at h1
  obtain ⟨_, h2⟩ := h1
  exact wfB_mono (rtOfP σ a) h2 (by have := promptOf_lt σ hb henv r; omega)

/-- A reference *type* is supported as soon as its payload is. -/
theorem sw_ref {tv d : Nat} {Δ : TyEnv tv} {r : Reg d} {m : Modality} {a : Ty tv d}
    (hm : m.lower = .l0) (hs : SupportedTy Δ a = true) (hw : a.wfAt r = true) :
    SW Δ (.ref r m a) := by
  intro σ b hb hanti henv
  rw [rtOfP_ref_l0 hm]
  simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨promptOf_lt σ hb henv r, supportedTy_wfB_inner hanti a r hs hw⟩

/-- Permutation of the environment by an inner region: the `Fin.cases` extension needed when a
`let`/prompt scope introduces the *innermost* region is anti-monotone whenever the new prompt
is at least as high as every existing one. -/
theorem envAntiMono_cases {d : Nat} {σ : Fin d → Nat} {k : Nat}
    (hk : ∀ i : Fin d, σ i ≤ k) (hanti : EnvAntiMono σ) :
    EnvAntiMono (Fin.cases k σ) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => exact Nat.le_refl k
      | succ j' => simpa using hk j'
  | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simpa using hanti i' j' (by simpa using hij)

/-- Transfer `SupportedTy` along a `stripQ`-equality. -/
theorem supportedTy_of_stripQ_congr {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (h : stripQ a = stripQ b) (ha : SupportedTy Δ a = true) : SupportedTy Δ b = true := by
  rwa [← supportedTy_congr h]

/-- `SW` only speaks about the erasure, so it is `stripQ`-invariant. -/
theorem sw_of_stripQ {tv d : Nat} {Δ : TyEnv tv} {a b : Ty tv d}
    (h : SW Δ a) (hb : stripQ b = stripQ a) : SW Δ b := by
  intro σ n hn hanti henv
  rw [rtOfP_congr hb]
  exact h σ n hn hanti henv

/-- Strengthening one region off a type keeps `SW`: the strengthened type lives one region up,
so it is well formed at the same bound under the environment extended at the top. -/
theorem sw_strengthen {tv d : Nat} {Δ : TyEnv tv} {a : Ty tv (d + 1)} {b : Ty tv d}
    (h : SW Δ a) (hs : a.strengthen = some b) : SW Δ b := by
  intro σ n hn hanti henv
  have hshift : a = b.shiftR := strengthen_shiftR hs
  have hanti' : EnvAntiMono (Fin.cases (n - 1) σ) := by
    refine envAntiMono_cases (k := n - 1) (fun i => ?_) hanti
    have := henv i
    omega
  have henv' : EnvBound (Fin.cases (n - 1) σ) n := by
    refine envBound_cases (k := n - 1) (by omega) henv
  have h1 := h (Fin.cases (n - 1) σ) n hn hanti' henv'
  rw [hshift, rtOfP_shiftR, finCases_succ_fun] at h1
  exact h1

/-- All the side information a `SupportedTy` arrow yields at an affine (`l0`) modality. -/
theorem supportedTy_arrow_l0_all {tv d : Nat} {Δ : TyEnv tv} {r : Reg d} {m : Modality}
    {a b : Ty tv d} (hm : m.lower = .l0) (hs : SupportedTy Δ (.arrow r m a b) = true) :
    a.wfAt r = true ∧ b.wfAt r = true ∧ TyPlain a = true ∧ TyPlain b = true ∧
      SupportedTy Δ a = true ∧ SupportedTy Δ b = true := by
  change (a.wfAt r && b.wfAt r &&
    (if m.lower == .l1 then m.upper == .u1 else Reg.le .topReg r) &&
    (if m.lower == .l0 then TyPlain a && TyPlain b else true) &&
    SupportedTy Δ a && SupportedTy Δ b) = true at hs
  rw [hm] at hs
  have h1 : (Lower.l0 == Lower.l1) = false := rfl
  have h2 : (Lower.l0 == Lower.l0) = true := rfl
  rw [h1, h2] at hs
  simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, and_assoc] at hs
  obtain ⟨h1, h2, _, h3, h4, h5, h6⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6⟩



/-- `split`'s two-binder side condition: the *inner* binder (index `0`, the second pair
component) is discharged by `usage_binderOK_gen` on the same typing derivation, while the outer
binder (index `1`, the first component) is discharged by the usage invariant at its own index --
the two components are bound in reverse order, so the `⟨a, m, []⟩`-shaped helpers do not reach
the outer one directly. -/
theorem usage_binderOK2_gen {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_ty Γ_out F : Ctx tv d n} {a1 a2 a1F a2F b bF : Ty tv d}
    {m1 m2 m1_out m2_out : Modality}
    {e : Expr tv d (n + 2)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ_ty)) e b
      (Ctx.extend ⟨a2, m2_out, []⟩ (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out)))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a2F, tyMod Δ a2F, []⟩
      (Ctx.extend ⟨a1F, tyMod Δ a1F, []⟩ F)) e bF)
    (ha1 : stripQ a1F = stripQ a1) (ha2 : stripQ a2F = stripQ a2)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_ty.get z).ty)
    (hdis1 : m1_out.discharged = true) (hdis2 : m2_out.discharged = true)
    (hq1 : m1.lower = .l1 → Upper.le m1.upper .u1 = true)
    (hq2 : m2.lower = .l1 → Upper.le m2.upper .u1 = true)
    (hmod1 : m1.lower = (tyMod Δ a1).lower) (hmod2 : m2.lower = (tyMod Δ a2).lower) :
    BinderOK2 (rtOfP σ a1) (rtOfP σ a2) (erase e) := by
  have hty1 : ∀ z : Fin (n + 1),
      stripQ ((Ctx.extend ⟨a1F, tyMod Δ a1F, []⟩ F).get z).ty =
        stripQ ((Ctx.extend ⟨a1, m1, []⟩ Γ_ty).get z).ty := by
    intro z
    cases z using Fin.cases with
    | zero => exact ha1
    | succ k => exact hty k
  have htyAll : ∀ z : Fin (n + 2),
      stripQ ((Ctx.extend ⟨a2F, tyMod Δ a2F, []⟩
        (Ctx.extend ⟨a1F, tyMod Δ a1F, []⟩ F)).get z).ty =
        stripQ ((Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ_ty)).get z).ty := by
    intro z
    cases z using Fin.cases with
    | zero => exact ha2
    | succ k => exact hty1 k
  have hsup1 : SupportedTy Δ a1 = true := by
    have h := supportedFrag_get_supportedTy hfrag (0 : Fin (n + 1)).succ
    rw [ctx_get_succ, ctx_get_zero] at h
    rwa [← supportedTy_congr ha1]
  refine ⟨?_, usage_binderOK_gen (Γ_ty := Ctx.extend ⟨a1, m1, []⟩ Γ_ty)
    (F := Ctx.extend ⟨a1F, tyMod Δ a1F, []⟩ F) (mF := tyMod Δ a2F) ht hfrag ha2 hty1
    hdis2 hq2 hmod2⟩
  cases hl : m1.lower with
  | l0 =>
      refine Or.inl ?_
      rw [supportedTy_modality_lower Δ σ a1 hsup1, ← hmod1, hl]
  | l1 =>
      refine Or.inr ?_
      have hgetIn : (Ctx.extend ⟨a2, m2, []⟩
          (Ctx.extend ⟨a1, m1, []⟩ Γ_ty)).get (1 : Fin (n + 2)) = ⟨a1, m1, []⟩ := rfl
      have hgetOut : (Ctx.extend ⟨a2, m2_out, []⟩
          (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out)).get (1 : Fin (n + 2)) = ⟨a1, m1_out, []⟩ := rfl
      have hout1 : ((Ctx.extend ⟨a2, m2_out, []⟩
          (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out)).get (1 : Fin (n + 2))).mod.discharged = true := by
        rw [hgetOut]
        exact hdis1
      have hu1 : m1.upper = .u1 :=
        binder_upper_eq_u1_of_typing (z := (1 : Fin (n + 2))) ht hfrag htyAll (by rw [hgetIn]) hout1
          hq1 hl
      have hlin : m1 = Modality.lin := by
        rcases m1 with ⟨lo, up⟩
        simp only [Modality.lin]
        rw [show lo = Lower.l1 from hl, show up = Upper.u1 from hu1]
      have htyl : (tyMod Δ a1).lower = .l1 := by rw [← hmod1, hl]
      have hdis1' : m1_out.lower = .l0 :=
        lower_eq_of_beq (by simpa [Modality.discharged] using hdis1)
      have hkey : oblCount (erase e) (1 : Fin (n + 2)) = 1 := by
        refine (usage_lin_gen ht (Ctx.extend ⟨a2F, tyMod Δ a2F, []⟩
            (Ctx.extend ⟨a1F, tyMod Δ a1F, []⟩ F)) bF hfrag
          (1 : Fin (n + 2)) (htyAll 1)).2.2.1 ?_ ?_ ?_
        · rw [hgetIn]; exact hlin
        · rw [hgetIn]; exact htyl
        · rw [hgetOut]; exact hdis1'
      have hce := oblCount_eq_usesLevel (sizeOf (erase e)) (N := n + 2) (erase e) rfl
        (1 : Fin (n + 2))
      exact hce.symm.trans hkey

/-! ### The main induction -/

/-- The prompt the `let` rule assigns to the body's phantom innermost region: the prompt of the
outermost region, which `EnvBound` keeps below the bound and `hST` keeps active in the store
typing (so that the body can be re-typed in the extended environment). -/
def letPrompt {d : Nat} (σ : Fin d → Nat) : Nat :=
  if h : 0 < d then σ ⟨0, h⟩ else 0

theorem envAntiMono_letPrompt {d : Nat} {σ : Fin d → Nat} (hanti : EnvAntiMono σ) :
    EnvAntiMono (Fin.cases (letPrompt σ) σ) := by
  refine envAntiMono_cases (k := letPrompt σ) (fun i => ?_) hanti
  unfold letPrompt
  split
  · rename_i h
    exact hanti ⟨0, h⟩ i (Nat.zero_le _)
  · have hd : d = 0 := by omega
    subst hd
    exact Fin.elim0 i

theorem envBound_letPrompt {d : Nat} {σ : Fin d → Nat} {bound : Nat}
    (henv : EnvBound σ bound) (hb : 1 ≤ bound) :
    EnvBound (Fin.cases (letPrompt σ) σ) bound := by
  refine envBound_cases (k := letPrompt σ) ?_ henv
  unfold letPrompt
  split
  · rename_i h
    exact henv ⟨0, h⟩
  · omega

theorem storeTyping_letPrompt {d : Nat} {σ : Fin d → Nat} {ST : StoreTy}
    (hST : ∀ r : Reg d, ∃ tys, ST[promptOf σ r]? = some (.active tys)) :
    ∀ r : Reg (d + 1), ∃ tys,
      ST[promptOf (Fin.cases (letPrompt σ) σ) r]? = some (.active tys) := by
  intro r
  cases r with
  | topReg => exact hST .topReg
  | «local» i =>
      cases i using Fin.cases with
      | zero =>
          unfold letPrompt
          split
          · rename_i h
            exact hST (.local ⟨0, h⟩)
          · exact hST .topReg
      | succ j => exact hST (.local j)

/-- The `SupportedFrag`-side context premise of the `unroll` body. -/
theorem stripQ_ctx_unroll_hty {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 F : Ctx tv d n}
    {mF : Modality} {bf b : Ty (tv + 1) d} {v : Val tv d n} {a : Ty tv d}
    (h1 : Typing Δ Γ0 v a Γ1) (hbdy : stripQ bf = stripQ b)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ0.get z).ty) :
    ∀ z : Fin (n + 1),
      stripQ ((Ctx.extend ⟨bf.instTV (.mu bf), mF, []⟩ F).get z).ty =
        stripQ ((Ctx.extend ⟨b.instTV (.mu b), tyMod Δ (b.instTV (.mu b)), []⟩ Γ1).get z).ty := by
  intro z
  cases z using Fin.cases with
  | zero => exact stripQ_instTV_mu_congr hbdy
  | succ k =>
      show stripQ ((F.get k).ty) = stripQ ((Γ1.get k).ty)
      exact (hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm

/-- The `SupportedFrag`-side context premise of the `withAlgAct` body: the fragment's context
carries an *arbitrary* protocol state where the typing has `proto.q0`, which is exactly what
`stripQ` erases. -/
theorem stripQ_ctx_contP_hty {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 F : Ctx tv d n}
    {m : Modality} {g : ProtoId} {q q' : StateId} {v : Val tv d n} {a : Ty tv d}
    (h1 : Typing Δ Γ0 v a Γ1)
    (hty : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ0.get z).ty) :
    ∀ z : Fin (n + 1),
      stripQ ((Ctx.extend ⟨.contP (Reg.local 0) m g q, m, []⟩ F.shiftR).get z).ty =
        stripQ ((Ctx.extend ⟨.contP (Reg.local 0) m g q', m, []⟩ Γ1.shiftR).get z).ty := by
  intro z
  cases z using Fin.cases with
  | zero => rfl
  | succ k =>
      show stripQ ((F.shiftR).get k).ty = stripQ ((Γ1.shiftR).get k).ty
      rw [ctx_shiftR_get_ty, ctx_shiftR_get_ty]
      exact stripQ_shiftR_congr
        ((hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm)

/-- The `unroll` step of the positive-bound induction: the fragment's flat `μ`-body erases to
itself (`rtOfP_instTV_eq`), and the bound-indexed well-formedness of the payload comes from the
`SW` invariant on `.mu body`. -/
theorem rtp_unroll_step {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {bound : Nat}
    {ST : StoreTy} {σ : Fin d → Nat} {F : Ctx tv d n} {v : Val tv d n}
    {body : Ty (tv + 1) d} {e : Expr tv d (n + 1)} {b : Ty tv d}
    (hmf : Ty.muFlat body = true) (hb : 1 ≤ bound) (hanti : EnvAntiMono σ)
    (henv : EnvBound σ bound)
    (hv : RTyping ST bound (rtCtxP σ F) (erase v) (rtOfP σ (.mu body)))
    (he : RTyping ST bound (RCtx.extend (rtOfP σ (body.instTV (.mu body))) (rtCtxP σ F))
        (erase e) (rtOfP σ b))
    (bok : BinderOK (rtOfP σ (body.instTV (.mu body))) (erase e))
    (sw : SW Δ (.mu body)) :
    RTyping ST bound (rtCtxP σ F) (erase (.unroll v e)) (rtOfP σ b) := by
  have hinst : rtOfP σ (body.instTV (.mu body)) = rtOfP σ body :=
    rtOfP_instTV_eq σ (by simpa [Ty.muFlat] using hmf) _
  have hwf : (rtOfP σ (body.instTV (.mu body))).wfB bound = true := by
    rw [hinst]
    simpa only [rtOfP, RTy.wfB] using sw σ bound hb hanti henv
  have hv' : RTyping ST bound (rtCtxP σ F) (erase v)
      (.mu (rtOfP σ (body.instTV (.mu body)))) := by
    rw [hinst]
    simpa only [rtOfP] using hv
  exact .rUnroll hv' hwf he bok

theorem erase_rtping_pos {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (F : Ctx tv d n) (aF : Ty tv d), SupportedFrag Δ F t aF →
      (∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_in.get z).ty) →
      ∀ (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat), 1 ≤ bound → EnvBound σ bound →
      EnvAntiMono σ →
      (∀ r : Reg d, ∃ tys, ST[promptOf σ r]? = some (.active tys)) →
      stripQ aF = stripQ a ∧ RTyping ST bound (rtCtxP σ F) (erase t) (rtOfP σ aF) ∧ SW Δ aF := by
  induction ht with
  | vVar hl hu =>
      rename_i d n Γ x m'
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | var y hctx =>
          exact ⟨hty x, .rVar (rtCtxP_get σ F x)
            (supportedTy_wfB hanti _ (hctx x).1 bound hb henv), sw_of_supportedTy (hctx x).1⟩
  | vUnit =>
      rename_i d n Γ
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | unit hctx => exact ⟨rfl, .rUnit, sw_unit⟩
  | vPair h1 h2 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v1 v2 a b
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | pair hf1 hf2 =>
          obtain ⟨e1, r1, s1⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨e2, r2, s2⟩ :=
            ih2 F _ hf2 (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
              ST bound σ hb henv hanti hST
          exact ⟨stripQ_prod_congr e1 e2, .rPair r1 r2, sw_prod s1 s2⟩
  | vInl h1 hk ih =>
      rename_i d n Γ_in Γ_out v a b
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | inl hf hsty =>
          obtain ⟨e1, r1, s1⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          exact ⟨stripQ_sum_congr e1 rfl, .rInl r1 (supportedTy_wfB hanti _ hsty bound hb henv),
            sw_sum s1 (sw_of_supportedTy hsty)⟩
  | vInr h1 hk ih =>
      rename_i d n Γ_in Γ_out v a b
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | inr hf hsty =>
          obtain ⟨e1, r1, s1⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          exact ⟨stripQ_sum_congr rfl e1, .rInr r1 (supportedTy_wfB hanti _ hsty bound hb henv),
            sw_sum (sw_of_supportedTy hsty) s1⟩
  | vLam hk hcl hbody hdis hwa hwb ih =>
      rename_i d n Γ_in Γ_bodyIn Γ_bodyOut Γ_out r m a b e m_arg_out
      intro F aF hfrag hty ST bound σ hbd henv hanti hST
      cases hfrag with
      | lam hctx hsty hl0 hl1 hmeet hfe =>
          rename_i bF
          have hty' : ∀ z : Fin n, stripQ (F.get z).ty = stripQ (Γ_bodyIn.get z).ty :=
            fun z => (hty z).trans (congrArg stripQ (closureCtx_ty hcl z)).symm
          have htyExt : ∀ z : Fin (n + 1),
              stripQ ((Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ F).get z).ty =
              stripQ ((Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_bodyIn).get z).ty := by
            intro z
            cases z using Fin.cases with
            | zero => rfl
            | succ z' => exact hty' z'
          have hbF : stripQ bF = stripQ b := typing_frag_ty hbody _ _ hfe htyExt
          have hbOK : BinderOK (rtOfP σ a) (erase e) :=
            usage_binderOK_meet_gen hbody hfe hty' hdis hmeet
          refine ⟨stripQ_arrow_congr rfl hbF, ?_, sw_of_supportedTy hsty⟩
          cases hm : m.lower with
          | l0 =>
              obtain ⟨_, hcp, hnr, _⟩ := hl0 hm
              obtain ⟨_, _, hpa, hpb, _, _⟩ := supportedTy_arrow_l0_all hm hsty
              have hzero := erase_rtping_zero hfe hnr ST
              have hzCtx : zCtx (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ F) =
                  RCtx.extend (rtOf a) (RCtx.filterWf 0 (rtCtxP σ F)) := by
                funext z
                cases z using Fin.cases with
                | zero =>
                    rw [zCtx_get, RCtx.extend]
                    simp only [Fin.cases_zero]
                    exact congrArg some (zap_eq_rtOf_of_plain a hpa)
                | succ z' =>
                    have hfw : RCtx.filterWf 0 (rtCtxP σ F) = rtCtxP σ F := by
                      refine filterWf_eq_of_wfB (fun x rx hrx => ?_)
                      rw [rtCtxP_get] at hrx
                      injection hrx with hrx
                      rw [← hrx, tyPlain_rtOfP_eq_rtOf σ (F.get x).ty (hcp x)]
                      exact tyPlain_rtOf_wfB_zero (F.get x).ty (hcp x)
                    rw [hfw, zCtx_get, RCtx.extend]
                    simp only [Fin.cases_succ, extend_get_succ]
                    rw [rtCtxP_get, zap_eq_rtOf_of_plain (F.get z').ty (hcp z'),
                      tyPlain_rtOfP_eq_rtOf σ (F.get z').ty (hcp z')]
              rw [hzCtx, zap_eq_rtOf_of_plain bF hpb] at hzero
              show RTyping ST bound (rtCtxP σ F) (.lam (erase e))
                (if m.lower == .l1 then .arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ bF)
                 else .arrow 0 (rtOf a) (rtOf bF))
              rw [hm]
              change RTyping ST bound (rtCtxP σ F) (.lam (erase e))
                (.arrow 0 (rtOf a) (rtOf bF))
              refine .rLam (Nat.zero_le _) (tyPlain_rtOf_wfB_zero a hpa)
                (tyPlain_rtOf_wfB_zero bF hpb) hzero ?_
              rw [← tyPlain_rtOfP_eq_rtOf σ a hpa]
              exact hbOK
          | l1 =>
              obtain ⟨_, hwfF⟩ := hl1 hm
              obtain ⟨hwaF, hwbF, hsa, hsb⟩ := supportedTy_arrow_l1 hm hsty
              have hp_lt : promptOf σ r < bound := promptOf_lt σ hbd henv r
              have hp_le : promptOf σ r + 1 ≤ bound := by omega
              have hST_clamp : ∀ r' : Reg d,
                  ∃ tys, ST[promptOf (clamp σ (promptOf σ r)) r']? = some (.active tys) := by
                intro r'
                cases r' with
                | topReg => exact hST .topReg
                | «local» i =>
                    show ∃ tys, ST[min (σ i) (promptOf σ r)]? = some (.active tys)
                    if hle : σ i ≤ promptOf σ r then
                      rw [Nat.min_eq_left hle]; exact hST (.local i)
                    else
                      rw [Nat.min_eq_right (by omega)]; exact hST r
              obtain ⟨_, rbody, _⟩ := ih _ _ hfe htyExt ST (promptOf σ r + 1)
                (clamp σ (promptOf σ r)) (by omega)
                (envBound_clamp σ (promptOf σ r)) (envAntiMono_clamp hanti) hST_clamp
              have hctx_eq : rtCtxP (clamp σ (promptOf σ r))
                  (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ F) =
                  RCtx.extend (rtOfP σ a) (RCtx.filterWf (promptOf σ r + 1) (rtCtxP σ F)) := by
                have hfw : RCtx.filterWf (promptOf σ r + 1) (rtCtxP σ F) = rtCtxP σ F := by
                  refine filterWf_eq_of_wfB (fun x rx hrx => ?_)
                  rw [rtCtxP_get] at hrx
                  injection hrx with hrx
                  rw [← hrx]
                  exact supportedTy_wfB_inner hanti (F.get x).ty r (hctx x).1 (hwfF x).1
                rw [hfw, rtCtxP_extend, rtOfP_clamp_eq_of_wfAt hanti a r hwaF,
                  rtCtxP_clamp_eq_of_wfAt hanti (fun z => (hwfF z).1)]
              rw [hctx_eq, rtOfP_clamp_eq_of_wfAt hanti bF r hwbF] at rbody
              show RTyping ST bound (rtCtxP σ F) (.lam (erase e))
                (if m.lower == .l1 then .arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ bF)
                 else .arrow 0 (rtOf a) (rtOf bF))
              rw [hm]
              change RTyping ST bound (rtCtxP σ F) (.lam (erase e))
                (.arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ bF))
              exact .rLam hp_le
                (supportedTy_wfB_inner hanti a r hsa hwaF)
                (supportedTy_wfB_inner hanti bF r hsb hwbF)
                rbody hbOK
  | tVal h1 ih =>
      rename_i d n Γ_in Γ_out v a
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | val hf =>
          obtain ⟨e1, r1, s1⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          exact ⟨e1, .rVal r1, s1⟩
  | tApp h1 h2 hupper ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v1 v2 r m a b
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | app hf1 hf2 =>
          obtain ⟨e1, r1, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨e2, r2, -⟩ :=
            ih2 F _ hf2 (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
              ST bound σ hb henv hanti hST
          obtain ⟨hr, hm, ha, hb⟩ := by
            simpa only [stripQ_arrow, Ty.arrow.injEq] using e1
          have hsty : SupportedTy Δ (.arrow r m a b) = true := by
            have h0 := supportedFrag_val_arrow_supportedTy hf1 rfl rfl
            rw [hr, hm, supportedTy_congr (stripQ_arrow_congr ha hb)] at h0
            exact h0
          rw [hr, hm] at r1
          rw [rtOfP_congr (stripQ_arrow_congr ha hb)] at r1
          cases hml : m.lower with
          | l0 =>
              obtain ⟨hpa, hpb⟩ := supportedTy_arrow_l0 hml hsty
              obtain ⟨-, -, -, -, -, hsb⟩ := supportedTy_arrow_l0_all hml hsty
              refine ⟨hb, ?_, ?_⟩
              · rw [rtOfP_arrow_l0 hml] at r1
                have hr2 : RTyping ST bound (rtCtxP σ F) (erase v2) (rtOf a) := by
                  rw [← tyPlain_rtOfP_eq_rtOf σ a hpa, ← rtOfP_congr ha]
                  exact r2
                rw [rtOfP_congr hb, tyPlain_rtOfP_eq_rtOf σ b hpb]
                exact .rApp r1 hr2
              · exact sw_of_stripQ (sw_of_supportedTy hsb) hb
          | l1 =>
              obtain ⟨-, -, -, hsb⟩ := supportedTy_arrow_l1 hml hsty
              have hrt : rtOfP σ (.arrow r m a b)
                  = .arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ b) := by
                rw [rtOfP, hml]
                rfl
              refine ⟨hb, ?_, ?_⟩
              · rw [hrt] at r1
                have hr2 : RTyping ST bound (rtCtxP σ F) (erase v2) (rtOfP σ a) := by
                  rw [← rtOfP_congr ha]
                  exact r2
                rw [rtOfP_congr hb]
                exact .rApp r1 hr2
              · exact sw_of_stripQ (sw_of_supportedTy hsb) hb
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 e1 e2 a bBody b m_x_out ls_x_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | letIn hf1 hsty hq hf2 hstrF =>
          obtain ⟨ea, r1, s1⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          rw [tyMod_congr ea] at hq
          rw [rtOfP_congr ea] at r1
          have s1' : SW Δ a := sw_of_stripQ s1 ea.symm
          obtain ⟨e2eq, r2, s2⟩ := ih2 _ _ hf2 (fun z => by
            cases z using Fin.cases with
            | zero => exact stripQ_shiftR_congr ea
            | succ k =>
                show stripQ ((F.shiftR).get k).ty = stripQ ((Γ1.shiftR).get k).ty
                rw [ctx_shiftR_get_ty, ctx_shiftR_get_ty]
                exact stripQ_shiftR_congr
                  ((hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm))
            ST bound (Fin.cases (letPrompt σ) σ) hb
            (envBound_letPrompt henv hb) (envAntiMono_letPrompt hanti)
            (storeTyping_letPrompt hST)
          rw [rtCtxP_let σ (letPrompt σ) _ _ _] at r2
          rw [← rtOfP_strengthen σ (letPrompt σ) hstrF] at r2
          have hbok : BinderOK (rtOfP σ a) (erase e2) := by
            have hb0 := usage_binderOK_loans_gen (Δ := Δ) (a := a.shiftR) (m := tyMod Δ a)
              (ls := ls_x_out) (Γ_ty := Γ1.shiftR) (Γ_out := Γ2) (F := F.shiftR)
              (σ := Fin.cases (letPrompt σ) σ)
              h2 hf2 (stripQ_shiftR_congr ea) (fun z => by
                show stripQ ((F.shiftR).get z).ty = stripQ ((Γ1.shiftR).get z).ty
                rw [ctx_shiftR_get_ty, ctx_shiftR_get_ty]
                exact stripQ_shiftR_congr
                  ((hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm))
              hdis (by simpa only [tyMod_shiftR] using hq) (by simp only [tyMod_shiftR])
            rw [rtOfP_shiftR, finCases_succ_fun] at hb0
            exact hb0
          have hbeq : stripQ aF = stripQ b := by
            have h1' : (stripQ bBody).strengthen = some (stripQ aF) := by
              rw [← e2eq]
              exact stripQ_strengthen hstrF
            exact Option.some.inj (h1'.symm.trans (stripQ_strengthen hstr))
          have hr2 : RTyping ST bound (RCtx.extend (rtOfP σ a) (rtCtxP σ F)) (erase e2)
              (rtOfP σ aF) := by
            rw [← rtOfP_congr ea]
            exact r2
          exact ⟨hbeq, .rLetReg r1 (s1' σ bound hb hanti henv)
            ((sw_strengthen s2 hstrF) σ bound hb hanti henv) hr2 hbok,
            sw_strengthen s2 hstrF⟩
  | tSplit h1 h2 hdis2 hdis1 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v a1 a2 b e m1_out m2_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | split hf1 hs1 hs2 hq1 hq2 hf2 =>
          obtain ⟨e1, rv, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨ha1, ha2⟩ := by
            simpa only [stripQ_prod, Ty.prod.injEq] using e1
          rw [tyMod_congr ha1] at hq1
          rw [tyMod_congr ha2] at hq2
          obtain ⟨e2, re, s2⟩ := ih2 _ _ hf2 (fun z => by
            cases z using Fin.cases with
            | zero => exact ha2
            | succ k =>
                cases k using Fin.cases with
                | zero => exact ha1
                | succ j =>
                    exact (hty j).trans (congrArg stripQ (typing_out_ty h1 j)).symm)
            ST bound σ hb henv hanti hST
          have hbok2 := usage_binderOK2_gen (σ := σ) (a1 := a1) (a2 := a2)
            (m1 := tyMod Δ a1) (m2 := tyMod Δ a2)
            h2 hf2 ha1 ha2
            (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
            hdis1 hdis2 hq1 hq2 rfl rfl
          refine ⟨e2, .rSplit rv re ?_, s2⟩
          rw [rtOfP_congr ha1, rtOfP_congr ha2]
          exact hbok2
  | tCase h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      rename_i d n Γ0 Γ1 Γ_out v a1 a2 b e1 e2 m1_out m2_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | case hf1 hs1 hs2 hq1 hq2 hf2 hf3 hflow h0 =>
          obtain ⟨eb, rv, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨ha1, ha2⟩ := by
            simpa only [stripQ_sum, Ty.sum.injEq] using eb
          rw [tyMod_congr ha1] at hq1
          rw [tyMod_congr ha2] at hq2
          obtain ⟨e2eq, r2, s2⟩ := ih2 _ _ hf2 (fun z => by
            cases z using Fin.cases with
            | zero => exact ha1
            | succ k => exact (hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm)
            ST bound σ hb henv hanti hST
          obtain ⟨e3eq, r3, -⟩ := ih3 _ _ hf3 (fun z => by
            cases z using Fin.cases with
            | zero => exact ha2
            | succ k => exact (hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm)
            ST bound σ hb henv hanti hST
          have hb2 : BinderOK (rtOfP σ a1) (erase e1) :=
            usage_binderOK_gen (a := a1) (m := tyMod Δ a1) h2 hf2 ha1
              (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm) hdis1 hq1 rfl
          have hb3 : BinderOK (rtOfP σ a2) (erase e2) :=
            usage_binderOK_gen (a := a2) (m := tyMod Δ a2) h3 hf3 ha2
              (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm) hdis2 hq2 rfl
          refine ⟨e2eq, .rCase rv r2 r3 ?_ ?_, s2⟩
          · rw [rtOfP_congr ha1]
            exact hb2
          · rw [rtOfP_congr ha2]
            exact hb3
  | tFix h1 ih =>
      rename_i d n Γ_in Γ_out v r a
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | fix hf1 hrec hwf hnp hobl =>
          obtain ⟨e1, r1, -⟩ := ih F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨-, -, ha, -⟩ := by
            simpa only [stripQ_arrow, Ty.arrow.injEq] using e1
          have hany : (Modality.any : Modality).lower = .l0 := rfl
          have hsty : SupportedTy Δ (.arrow r Modality.any a a) = true := by
            have h0 := supportedFrag_val_arrow_supportedTy hf1 rfl rfl
            exact supportedTy_of_stripQ_congr e1 h0
          obtain ⟨-, -, hpa, -, -, hsa⟩ := supportedTy_arrow_l0_all hany hsty
          rw [rtOfP_arrow_l0 hany] at r1
          rw [rtOf_congr ha] at r1
          have hpa' : rtOfP σ a = rtOf a := tyPlain_rtOfP_eq_rtOf σ a hpa
          refine ⟨ha, ?_, sw_of_stripQ (sw_of_supportedTy hsa) ha⟩
          rw [show rtOfP σ aF = rtOf a from (rtOfP_congr ha).trans hpa']
          refine .rFix ?_ ?_
          · rw [rtOf_congr ha] at hrec
            exact hrec
          · exact r1
  | tAbsurd h1 hty' hupp ih => intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tBorrowLocal hcan hb' hdis hls hstr ih =>
      intro F aF hfrag hty ST bound σ hbv henv hanti hST; cases hfrag
  | tBorrowOuter hwf hcan hb' hdis ih =>
      intro F aF hfrag hty ST bound σ hbv henv hanti hST; cases hfrag
  | tNew hmod hk hwf h1 ih =>
      rename_i d n Γ_in Γ_out r v a
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | new hr hnp hsty hf =>
          obtain ⟨e1, rv, sv⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          subst hr
          obtain ⟨tys, hst⟩ := hST (.topReg)
          refine ⟨stripQ_ref_congr e1, ?_,
            sw_ref (m := Modality.aff) rfl hsty (by rw [wfAt_congr e1]; exact hwf)⟩
          rw [rtOfP_ref_top (m := Modality.aff) rfl]
          refine .rRefNew (r := 0) (zero_lt_of_one_le hb) hst ?_ ?_ rv
          · rw [supportedTy_modality_lower Δ σ _ hsty, tyMod_congr e1]
            exact hmod
          · have h := supportedTy_wfB_inner hanti _ (.topReg) hsty
              (by rw [wfAt_congr e1]; exact hwf)
            rw [promptOf_topReg] at h
            simpa [RTy.wf] using h
  | tGet hupper hupper2 hk h1 ih =>
      rename_i d n Γ_in Γ_out r mRef v a
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | get hm hobl hf =>
          obtain ⟨e1, rv, sv⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          obtain ⟨-, -, ha⟩ := by
            simpa only [stripQ_ref, Ty.ref.injEq] using e1
          refine ⟨ha, ?_, sw_of_ref hm sv⟩
          rw [rtOfP_ref_l0 hm] at rv
          exact .rGet rv
  | tReplace hk h1 h2 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r v1 v2 a
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | replace hf1 hf2 =>
          obtain ⟨e1, r1, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨-, r2, s2⟩ :=
            ih2 F _ hf2 (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
              ST bound σ hb henv hanti hST
          obtain ⟨-, -, ha⟩ := by
            simpa only [stripQ_ref, Ty.ref.injEq] using e1
          refine ⟨ha, ?_, s2⟩
          rw [rtOfP_ref_l0 (m := Modality.aff) rfl] at r1
          exact .rReplace r1 r2
  | tReborrow hle hsat hupper hk h1 ih =>
      intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tReborrowNested hle1 hle2 hu1 hu2 hsat hk h1 ih =>
      intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tToDyn h1 ih => intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tProjRefFst h1 ih => intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tProjRefSnd h1 ih => intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tSplitRef h1 h2 hdis2 hdis1 ih1 ih2 =>
      intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tCaseRef h1 h2 h3 hdis1 hdis2 ih1 ih2 ih3 =>
      intro F aF hfrag hty ST bound σ hb henv hanti hST; cases hfrag
  | tWithAlgPass h1 hle h2 hdis ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 sig aid vAlg e bRet m0_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | withAlgPass hm0 hf1 hf2 =>
          obtain ⟨e1, r1, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨e2, r2, s2⟩ := ih2 _ _ hf2 (fun z => by
            cases z using Fin.cases with
            | zero => exact e1
            | succ k => exact (hty k).trans (congrArg stripQ (typing_out_ty h1 k)).symm)
            ST bound σ hb henv hanti hST
          refine ⟨e2, ?_, s2⟩
          rw [rtOfP_algPass_l0 hm0] at r1
          rw [rtCtxP_algPass σ _ _ _ _ _ hm0] at r2
          exact .rWithAlgPass r1 r2 (BinderOK_of_l0 rfl)
  | tWithAlgAct hproto h1 hle hupper h2 hdis hls hstr ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r rAlg m0 g proto aid vAlg e bBody bRet m0_out ls0_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | withAlgAct hm0 hf1 hf2 hstrF =>
          obtain ⟨e1, r1, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨rfl, rfl, rfl, haF, rfl⟩ := by
            simpa only [stripQ_algAct, Ty.algAct.injEq] using e1
          rw [rtOfP_algAct_l0 hm0] at r1
          obtain ⟨-, -, s2⟩ := ih2 _ _ hf2 (stripQ_ctx_contP_hty (F := F) h1 hty)
            ST bound (Fin.cases (letPrompt σ) σ) hb (envBound_letPrompt henv hb)
            (envAntiMono_letPrompt hanti) (storeTyping_letPrompt hST)
          refine ⟨haF, ?_, sw_strengthen s2 hstrF⟩
          refine .rWithAlgAct (by omega) r1
            ((sw_strengthen (Δ := Δ) s2 hstrF) σ bound hb hanti henv) ?_ (BinderOK_of_l0 rfl)
          intro ST' p hp_le hp_len hle
          obtain ⟨tys, htz⟩ := hST (.topReg)
          obtain ⟨tys', htz'⟩ := exists_active_zero_of_cellsLe (by omega) hle htz
          have happ : (ST' ++ [RegTy.active ([] : List RTy)])[0]? =
              some (.active tys') := storeTy_append_active_zero htz'
          have hST_ext : ∀ r' : Reg (d + 1),
              ∃ tys, (ST' ++ [RegTy.active ([] : List RTy)])[promptOf (Fin.cases p σ) r']? =
                some (.active tys) := by
            intro r'
            cases r' with
            | topReg => exact ⟨tys', happ⟩
            | «local» i =>
                cases i using Fin.cases with
                | zero =>
                    show ∃ tys, (ST' ++ [RegTy.active ([] : List RTy)])[p]? = some (.active tys)
                    refine ⟨[], ?_⟩
                    rw [hp_len, List.getElem?_append_right (Nat.le_refl _)]
                    simp
                | succ j =>
                    show ∃ tys, (ST' ++ [RegTy.active ([] : List RTy)])[σ j]? = some (.active tys)
                    obtain ⟨tj, htj⟩ := hST (.local j)
                    change ST[σ j]? = some (.active tj) at htj
                    have hj_lt : σ j < bound := henv j
                    have hcell := hle (σ j) hj_lt
                    rw [htj] at hcell
                    cases hstj : ST'[σ j]? with
                    | none => simp [CellListLe, hstj] at hcell
                    | some e =>
                        cases e with
                        | active tj' =>
                            refine ⟨tj', ?_⟩
                            rw [List.getElem?_append_left (by rw [← hp_len]; omega)]
                            exact hstj
                        | freed => simp [CellListLe, hstj] at hcell
          obtain ⟨-, hbody, -⟩ := ih2 _ _ hf2 (stripQ_ctx_contP_hty (F := F) h1 hty)
            (ST' ++ [RegTy.active ([] : List RTy)]) (p + 1) (Fin.cases p σ) (by omega)
            (envBound_cases (bound := p + 1) (k := p) (by omega)
              (fun i => by have hi := henv i; omega))
            (envAntiMono_cases (k := p) (fun i => by have hi := henv i; omega) hanti)
            hST_ext
          rw [rtCtxP_promptBinder σ p _ _ _ _ hm0] at hbody
          rw [← rtOfP_strengthen σ p hstrF] at hbody
          exact hbody
  | vRoll h1 ih =>
      rename_i d n Γ_in Γ_out v body
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | roll hf hmf hsty =>
          obtain ⟨-, r1, -⟩ := ih F _ hf hty ST bound σ hb henv hanti hST
          have hinst : rtOfP σ (body.instTV (.mu body)) = rtOfP σ body :=
            rtOfP_instTV_eq σ (by simpa [Ty.muFlat] using hmf) (.mu body)
          refine ⟨rfl, ?_, sw_of_supportedTy hsty⟩
          rw [show (rtOfP σ (.mu body) : RTy) = .mu (rtOfP σ (body.instTV (.mu body))) from by
            rw [hinst]
            rfl]
          exact .rRoll r1
  | tUnroll h1 h2 hdis ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 v body e b m_out
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | unroll hf1 hmf hsty hq hf2 =>
          obtain ⟨e1, rv, sv⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          have hbdy := by
            simpa only [stripQ_mu, Ty.mu.injEq] using e1
          rw [tyMod_congr (stripQ_instTV_mu_congr hbdy)] at hq
          obtain ⟨e2, he, s2⟩ := ih2 _ _ hf2
            (stripQ_ctx_unroll_hty h1 hbdy hty)
            ST bound σ hb henv hanti hST
          have hbok : BinderOK (rtOfP σ (body.instTV (.mu body))) (erase e)
              := usage_binderOK_gen (m := tyMod Δ (body.instTV (.mu body)))
                h2 hf2 (stripQ_instTV_mu_congr hbdy)
                (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
                hdis hq rfl
          refine ⟨e2, ?_, s2⟩
          refine rtp_unroll_step hmf hb hanti henv rv he ?_ sv
          rw [rtOfP_congr (stripQ_instTV_mu_congr hbdy)]
          exact hbok
  | vAlgAct hk =>
      rename_i d n Γ r m g ret aid
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | algAct hm _ hsty =>
          obtain ⟨-, hsr⟩ : ((m.lower == .l0 || m.upper == .u1) = true) ∧
              SupportedTy Δ ret = true := by
            simpa only [SupportedTy, Bool.and_eq_true] using hsty
          refine ⟨rfl, ?_, sw_of_supportedTy hsty⟩
          rw [rtOfP_algAct_l0 hm]
          exact .rAlgAct (supportedTy_wfB hanti ret hsr bound hb henv)
  | vAlgPass =>
      rename_i d n Γ r m sig aid
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | algPass hm _ hsty =>
          refine ⟨rfl, ?_, sw_of_supportedTy hsty⟩
          rw [rtOfP_algPass_l0 hm]
          exact .rAlgPass rfl
  | tResume hproto hres hdelta hobl hupper h1 h2 ih1 ih2 =>
      rename_i d n Γ0 Γ1 Γ2 r g proto qD beta qP mK vK v bRet
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      cases hfrag with
      | resume hmK hf1 hf2 hbu hbp =>
          obtain ⟨e1, r1, -⟩ := ih1 F _ hf1 hty ST bound σ hb henv hanti hST
          obtain ⟨e2, r2, -⟩ := ih2 F _ hf2
            (fun z => (hty z).trans (congrArg stripQ (typing_out_ty h1 z)).symm)
            ST bound σ hb henv hanti hST
          obtain ⟨-, -, -, -, hret⟩ := by
            simpa only [stripQ_contD, Ty.contD.injEq] using e1
          refine ⟨hret, ?_, ?_⟩
          · rw [hbu σ]
            simp only [rtOfP] at r1
            rw [hbu σ] at r1
            rw [hbp σ] at r2
            exact .rResume r1 r2
          · intro σ' b hb' _ _
            rw [hbu σ']
            rfl
  | tSub h1 hle ih =>
      intro F aF hfrag hty ST bound σ hb henv hanti hST
      exact ih F aF hfrag hty ST bound σ hb henv hanti hST
/-! ## Top-level erasure bridge theorems (`Theorems.lean`) -/

theorem erase_preserves_typing {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (hfrag : SupportedFrag Δ Γ_in t a)
    (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat)
    (hb : 1 ≤ bound) (henv : EnvBound σ bound) (hanti : EnvAntiMono σ)
    (hST : ∀ r : Reg d, ∃ tys, ST[promptOf σ r]? = some (.active tys)) :
    RTyping ST bound (rtCtxP σ Γ_in) (erase t) (rtOfP σ a) :=
  (erase_rtping_pos ht Γ_in a hfrag (fun _ => rfl) ST bound σ hb henv hanti hST).2.1

theorem typing_implies_config_typing_lin_cov {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    ConfigTypingLinCov (.running (erase e) [] srcS [])
      (rtOfP (fun i => Fin.elim0 i) a) := by
  have hrt : RTyping srcST 1 RCtx.empty (erase e) (rtOfP (fun i => Fin.elim0 i) a) := by
    have hb := erase_preserves_typing ht hfrag srcST 1 (fun i => Fin.elim0 i)
      (by omega) (fun i => Fin.elim0 i) (fun i _ _ => Fin.elim0 i)
      (fun r => by cases r with | topReg => exact ⟨[], rfl⟩ | «local» i => exact Fin.elim0 i)
    rwa [rtCtxP_empty] at hb
  obtain ⟨hcov, hlin, hnoc⟩ := usage_preserves_lin_cov ht hfrag
  obtain ⟨_, hcont⟩ := usage_preserves_cont_1shot ht hfrag
  have hobl : LinAccounting srcS
      (exprObligs srcS (erase e) ++ stackObligs srcS ([] : List Frame)) := by
    rw [stackObligs_nil_of_emptyCells srcS_emptyCells, List.append_nil]
    exact hlin
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  exact ConfigTypingLinCov.mk (ST := srcST) (bound := 1)
    (a := rtOfP (fun i => Fin.elim0 i) a) (b := rtOfP (fun i => Fin.elim0 i) a)
    (by simp [srcST]) src_activeBelow src_storeOk src_storeLin src_storeUnlocked
    hrt .sNil hobl hcov trivial src_storeCover hnoc trivial hcont

theorem typing_soundness_no_trap {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a)
    {st' : MachineState}
    (hstar : StepStar (.running (erase e) [] srcS []) st') :
    ConfigTypingLinCov st' (rtOfP (fun i => Fin.elim0 i) a) ∧
    (st'.isFinal ∨ ∃ st'', Step st' st'') ∧
    ¬ st'.isTrapped ∧
    st' ≠ .trapped .dangled ∧
    st' ≠ .trapped .leaked ∧
    st' ≠ .trapped .reentered := by
  have hcfg : ConfigTypingLinCov st' (rtOfP (fun i => Fin.elim0 i) a) :=
    stepStar_preservation_lin_cov (typing_implies_config_typing_lin_cov ht hfrag) hstar
  have hnt : ¬ st'.isTrapped :=
    type_safety_no_trap_lin_cov (typing_implies_config_typing_lin_cov ht hfrag) hstar
  refine ⟨hcfg, progress_lin_cov hcfg, hnt, ?_, ?_, ?_⟩
  · intro heq; exact hnt (by rw [heq]; trivial)
  · intro heq; exact hnt (by rw [heq]; trivial)
  · intro heq; exact hnt (by rw [heq]; trivial)

end Irinquia.Proofs
