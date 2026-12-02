import Init.Omega
import Proofs.TypingMeta

namespace Irinquia.Proofs

attribute [local semireducible] Ty.strengthen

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
  | tAbsurd _ hs _ ih => intro z; exact (hs z).1.trans (ih z)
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
  | _, _, _, _, _, .inl v _, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .inr _ v, j, σ, τ, h0, hagree => by
      simp only [subTerm, hasFreeVar] at h0 ⊢
      rw [subTerm_congr v j σ τ h0 hagree]
  | _, _, _, _, _, .roll _ v, j, σ, τ, h0, hagree => by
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
  | _, _, _, _, _, .absurd _ v, j, σ, τ, h0, hagree => by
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

private theorem mem_mods6 (m : Modality) : m ∈ mods6 := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> simp [mods6]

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
/-- The `tCase`-family join, checked as **one** closed `decide` over the 6-element lattice.
    A per-branch `cases … <;> decide` allocates a proof state for each of the 7776 combinations
    (≈1.6 GB of elaborator memory); a single `List.all` goal evaluates the same check with one
    proof term (≈0.6 GB, no per-branch states). -/
private theorem outInvLe_join_all :
    mods6.all (fun m₁ => mods6.all (fun mIn => mods6.all (fun mOut =>
      mods6.all (fun a => mods6.all (fun b =>
        !(modWk m₁ mIn && outInvLe m₁ mIn mOut a && outInvLe m₁ mIn mOut b
            && modWk a mOut && modWk b mOut)
          || (outInvLe m₁ mIn mOut (joinPick m₁ mIn mOut a b)
              && Modality.le a (joinPick m₁ mIn mOut a b)
              && Modality.le b (joinPick m₁ mIn mOut a b)
              && modWk (joinPick m₁ mIn mOut a b) mOut)))))) = true := by decide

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
  have h0 := List.all_eq_true.mp outInvLe_join_all m₁ (mem_mods6 m₁)
  have h1 := List.all_eq_true.mp h0 mIn (mem_mods6 mIn)
  have h2 := List.all_eq_true.mp h1 mOut (mem_mods6 mOut)
  have h3 := List.all_eq_true.mp h2 a (mem_mods6 a)
  have h' := List.all_eq_true.mp h3 b (mem_mods6 b)
  simp only [Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · exfalso
    have hc : (modWk m₁ mIn && outInvLe m₁ mIn mOut a && outInvLe m₁ mIn mOut b &&
        modWk a mOut && modWk b mOut) = true := by
      rw [h, ha, hb, hwa, hwb]
      rfl
    rw [hc] at h'
    simp at h'
  · simp only [Bool.and_eq_true, and_assoc] at h'
    exact h'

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

/-- Every modality has an index below 6 (`mods6` enumerates the lattice exhaustively). -/
private theorem modIdx_lt (m : Modality) : modIdx m < 6 := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

private theorem pairIdx_lt (a b : Modality) : pairIdx a b < 36 := by
  have h1 := modIdx_lt a
  have h2 := modIdx_lt b
  simp only [pairIdx]
  omega

/-- Transitivity of the precomputed reachability table, checked **edge by edge**: the 36 rows
    contain ≈2300 edge pairs, so this stays one small `decide` goal instead of sweeping the
    46656 modality combinations (which needs ≈4 GB of elaborator memory). -/
private theorem reachRows_trans :
    (List.range 36).all (fun i => (reachRows.getD i []).all (fun j =>
      (reachRows.getD j []).all (fun k => (reachRows.getD i []).contains k))) = true := by decide

/-- Transitivity of `reachNoRaise` (the `d = false` channel of `invD_comp`). -/
theorem reachNoRaise_trans {m1 mIn mMid mA mOut m2 : Modality}
    (h1 : reachNoRaise m1 mIn mMid mA = true)
    (h2 : reachNoRaise mA mMid mOut m2 = true) :
    reachNoRaise m1 mIn mOut m2 = true := by
  simp only [reachNoRaise] at h1 h2 ⊢
  have hall : ∀ i < 36, ∀ j ∈ reachRows.getD i [], ∀ k ∈ reachRows.getD j [],
      k ∈ reachRows.getD i [] := by
    intro i hi j hj k hk
    have h3 := List.all_eq_true.mp reachRows_trans i (List.mem_range.mpr hi)
    have h4 := List.all_eq_true.mp h3 j hj
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h4 k hk)
  exact List.contains_iff_mem.mpr
    (hall _ (pairIdx_lt _ _) _ (List.contains_iff_mem.mp h1) _
      (List.contains_iff_mem.mp h2))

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
/-- Chained rules.  The `d = true` channel is the diagonal (`m₁ = mIn`, `m₂ = mOut`); the
    `d = false` channel is exactly transitivity of the reachability table, checked edge-by-edge
    by `reachRows_trans` instead of a 93312-way case sweep. -/
theorem invD_comp {d : Bool} {m1 mIn mMid mA mOut m2 : Modality}
    (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (h1 : invD d m1 mIn mMid mA = true) (h2 : invD d mA mMid mOut m2 = true) :
    invD d m1 mIn mOut m2 = true := by
  cases d with
  | true =>
      simp only [invD, ↓reduceIte, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨h1.1, h2.2⟩
  | false =>
      show (P mIn m1 && reachNoRaise m1 mIn mOut m2) = true
      have h1' : (P mIn m1 && reachNoRaise m1 mIn mMid mA) = true := h1
      have h2' : (P mMid mA && reachNoRaise mA mMid mOut m2) = true := h2
      simp only [Bool.and_eq_true] at h1' h2' ⊢
      exact ⟨h1'.1, reachNoRaise_trans h1'.2 h2'.2⟩

set_option maxHeartbeats 8000000 in
/-- The closure-arm action (`vLam`). -/
theorem invD_arm {d : Bool} {mC mIn m1 : Modality} (hE : d = true → m1 = mIn) (hP : d = false → P mIn m1 = true)
    (hmu : mC.upper ≠ .u0) (h : modWk m1 mIn = true)
    (harm : closureArmIn mC mIn ≠ Modality.zero) :
    invD d m1 mIn (closureArmOut mC mIn) (closureArmOut mC m1) = true := by
  obtain ⟨lM, uM⟩ := mC; obtain ⟨lb, ub⟩ := mIn; obtain ⟨la, ua⟩ := m1
  revert hE hP hmu h harm
  cases d <;> cases lM <;> cases uM <;> cases lb <;> cases ub <;> cases la <;> cases ua <;> decide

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
  obtain ⟨la, ua⟩ := m1; obtain ⟨l2, u2⟩ := mIn
  obtain ⟨l3, u3⟩ := mOut; obtain ⟨l4, u4⟩ := m2
  revert h
  cases la <;> cases ua <;> cases l2 <;> cases u2 <;> cases l3 <;> cases u3 <;>
    cases l4 <;> cases u4 <;> decide

set_option maxHeartbeats 4000000 in
/-- The `P`-channel carries the side condition `P`. -/
theorem invD_false_P {m1 mIn mOut m2 : Modality} (h : invD false m1 mIn mOut m2 = true) :
    P mIn m1 = true := by
  obtain ⟨la, ua⟩ := m1; obtain ⟨l2, u2⟩ := mIn
  obtain ⟨l3, u3⟩ := mOut; obtain ⟨l4, u4⟩ := m2
  revert h
  cases la <;> cases ua <;> cases l2 <;> cases u2 <;> cases l3 <;> cases u3 <;>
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
    obtain ⟨la, ua⟩ := m1; obtain ⟨l2, u2⟩ := mIn
    cases la <;> cases ua <;> cases l2 <;> cases u2 <;> decide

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
      have hf1 : (Γ₁.get z).ty.survivesCut k = false := by rw [h.ty z]; exact hfin
      have hfo : (Γ_out.get z).ty.survivesCut k = false := by rw [hs z]; exact hf1
      have hf2 : (Γ₂.get z).ty.survivesCut k = false := by rw [hsAB]; exact hfin
      obtain ⟨ho, h2⟩ := hk z hf1
      rw [hfin, hf2]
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

/-- Chained rules (`tApp`/`tReplace`/`tResume`): feed one transport into the next.  The middle
    pair is handed over in the order `invD` indexes it: `h1`'s output pair is `(A, B)`, so the
    second stage must start from `(Γ₁, Γ_in) = (B, A)` — `invD_comp`'s `h2 : invD d mA mMid mOut m2`
    is the composable branch; the same-index branch (`invD d mMid mA mOut m2`) is *false* over the
    lattice (checked with `#eval` over all 93312 combinations). -/
theorem CtxInvD.comp {tv d n : Nat} {fl : Fin n → Bool} {Γ₁ Γ_in Γ_out Γ₂ A B : Ctx tv d n}
    (h1 : CtxInvD fl Γ₁ Γ_in A B) (h2 : CtxInvD fl B A Γ_out Γ₂) :
    CtxInvD fl Γ₁ Γ_in Γ_out Γ₂ :=
  ⟨h1.ty, h1.loans, h2.tyOut, h2.loansOut, h1.wk,
   fun z => invD_comp (h1.hE z) (h1.hP z) (h1.inv z) (h2.inv z)⟩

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
