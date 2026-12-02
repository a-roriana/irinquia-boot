import Proofs.FaithfulBridge
import Proofs.TypingMorph

namespace Irinquia.Proofs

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

/-- `Ctx.cut` preserves entry types. -/
theorem ctx_cut_get_ty {tv d n : Nat} (k : Fin d) (Γ : Ctx tv d n) (z : Fin n) :
    ((Ctx.cut k Γ).get z).ty = (Γ.get z).ty := by
  induction Γ with
  | empty => exact Fin.elim0 z
  | extend b Γ ih =>
      cases z using Fin.cases with
      | zero => cases hc : b.ty.survivesCut k <;> simp [Ctx.cut, hc] <;> rfl
      | succ z' => exact ih z'

/-- The unique-result-type property of `Typing` on `SupportedFrag` terms. -/
theorem typing_frag_ty {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ (F : Ctx tv d n) (aF : Ty tv d), SupportedFrag Δ F t aF →
      (∀ z : Fin n, (F.get z).ty = (Γ_in.get z).ty) → aF = a := by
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
        rw [ih1 F _ hf1 hz, ih2 F _ hf2 fun z => (hz z).trans (typing_out_ty h1 z).symm]
  | vInl h hk ih =>
      intro F aF hf hz
      cases hf with | inl hf1 _ => rw [ih F _ hf1 hz]
  | vInr h hk ih =>
      intro F aF hf hz
      cases hf with | inr hf1 _ => rw [ih F _ hf1 hz]
  | vLam hK hC h hdis hwa hwb ih =>
      intro F aF hf hz
      cases hf with | lam _ _ _ _ _ hf1 =>
        rw [ih _ _ hf1 (by
          intro z
          cases z using Fin.cases with
          | zero => rfl
          | succ z' => exact (hz z').trans (closureCtx_ty hC z').symm)]
  | tVal h ih =>
      intro F aF hf hz
      cases hf with | val hf1 => exact ih F aF hf1 hz
  | tApp h1 h2 hle ih1 ih2 =>
      intro F aF hf hz
      cases hf with | app hf1 _ =>
        have h := ih1 F _ hf1 hz
        simp only [Ty.arrow.injEq] at h
        exact h.2.2.2
  | tLet h1 hK h2 hdis hls hstr ih1 ih2 =>
      intro F aF hf hz
      cases hf with | letIn hf1 _ _ hf2 hstr2 =>
        have hA := ih1 F _ hf1 hz
        have hb := ih2 _ _ hf2 (by
          intro z
          rw [hA]
          cases z using Fin.cases with
          | zero => rfl
          | succ z' =>
              simp only [extend_get_succ, ctx_shiftR_get_ty]
              exact congrArg Ty.shiftR ((hz z').trans (typing_out_ty h1 z').symm))
        exact (Option.some.inj (by rw [hb, hstr] at hstr2; exact hstr2)).symm
  | tSplit h1 h2 hd1 hd2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | split hf1 _ _ _ _ hf2 =>
        have hP := ih1 F _ hf1 hz
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact (by
            have h := hP; simp only [Ty.prod.injEq] at h; exact h.2)
          | succ z' => cases z' using Fin.cases with
            | zero => exact (by
              have h := hP; simp only [Ty.prod.injEq] at h; exact h.1)
            | succ z'' => exact (hz z'').trans (typing_out_ty h1 z'').symm)
  | tCase h1 h2 h3 hd1 hd2 ih1 ih2 ih3 =>
      intro F aF hf hz
      cases hf with | case hf1 _ _ _ _ hf2 hf3 _ _ =>
        have hS := ih1 F _ hf1 hz
        have hE1 := ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => exact (by
            have h := hS; simp only [Ty.sum.injEq] at h; exact h.1)
          | succ z' => exact (hz z').trans (typing_out_ty h1 z').symm)
        have hE2 := ih3 _ _ hf3 (by
          intro z
          cases z using Fin.cases with
          | zero => exact (by
            have h := hS; simp only [Ty.sum.injEq] at h; exact h.2)
          | succ z' => exact (hz z').trans (typing_out_ty h1 z').symm)
        exact hE1
  | tFix h ih =>
      intro F aF hf hz
      cases hf with | fix hf1 _ _ _ _ =>
        have h := ih F _ hf1 hz
        simp only [Ty.arrow.injEq] at h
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
  | tEndReg hsc h ih =>
      intro F aF hf hz
      cases hf with | endReg hf1 =>
        exact ih _ _ hf1 (by
          intro z
          simp [ctx_cut_get_ty]
          exact hz z)
  | tNew hl hK hwf h ih =>
      intro F aF hf hz
      cases hf with | new _ _ _ hf1 => rw [ih F _ hf1 hz]
  | tGet h1 h2 hK h ih =>
      intro F aF hf hz
      cases hf with | get _ _ hf1 =>
        have h := ih F _ hf1 hz
        simp only [Ty.ref.injEq] at h
        exact h.2.2
  | tReplace hK h1 h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | replace hf1 hf2 =>
        have h := ih1 F _ hf1 hz
        simp only [Ty.ref.injEq] at h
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
        have hA := ih1 F _ hf1 hz
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => rw [hA]; rfl
          | succ z' => exact (hz z').trans (typing_out_ty h1 z').symm)
  | tWithAlgAct hp h1 hl hle h2 hd hls hstr ih1 ih2 =>
      intro F aF hf hz
      cases hf with | withAlgAct _ hf1 hf2 _ =>
        have h := ih1 F _ hf1 hz
        simp only [Ty.algAct.injEq] at h
        exact h.2.2.2.1
  | vRoll h ih =>
      intro F aF hf hz
      cases hf with | roll _ _ _ => rfl
  | tUnroll h1 hm h2 ih1 ih2 =>
      intro F aF hf hz
      cases hf with | unroll hf1 _ _ _ hf2 =>
        have hM := ih1 F _ hf1 hz
        exact ih2 _ _ hf2 (by
          intro z
          cases z using Fin.cases with
          | zero => simp only [Ty.mu.injEq] at hM; rw [hM]; rfl
          | succ z' => exact (hz z').trans (typing_out_ty h1 z').symm)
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
        simp only [Ty.contD.injEq] at h
        exact h.2.2.2.2
  | tSub h hle ih =>
      intro F aF hf hz
      exact ih F aF hf hz

end Irinquia.Proofs
