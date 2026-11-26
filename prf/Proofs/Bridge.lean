import Typing
import Semantics
import Runtime
import Proofs.Soundness

/-!
# Layer 2 → Layer 1 erasure bridge

`Typing` (source) ⟹ `RTyping` (runtime) for the erased term, plus the end-to-end
"well-typed closed program never traps" corollary.

## Translation

Regions are erased to a single runtime region `0` (`Reg.toNat := 0`): the runtime store
discipline of the *current* `RTyping` (no allocation, no locations) only supports the
reference-free fragment, and every type of that fragment is well-formed at runtime bound
`0`.  References and the protocol/dynamic forms are erased to `.unit` (they never occur in
the bridged fragment); `algPass`/`algAct` keep their shapes, `μ` keeps its `mu` shape.

## Fragment

The fragment excludes the forms whose erasure loses information the current `RTyping`
needs: `fix`, `refNew`, `loc`, `get`, `replace`, `reborrow(±nested)`, `toDyn`, `projRef`,
`splitRef`, `caseRef`, `borrowLocal`, `borrowOuter`, `withAlgAct`, `resume`
(see `noRef`).  Everything else — variables, `unit`, products, sums, `μ`, lambdas,
application, `let`, `split`, `case`, `absurd`, `end-reg`, `algPass` — is bridged.
-/

namespace Irinquia

/-! ## 1. Runtime type translation -/

/-- Erase a source type to a runtime type: all regions collapse to `0`, references and
    dynamic/protocol types to `.unit`, `μ` and function arrows keep their shape. -/
def rtOf : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (rtOf a) (rtOf b)
  | .sum a b            => .sum (rtOf a) (rtOf b)
  | .mu body            => .mu (rtOf body)
  | .arrow _ _ a b      => .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOf body
  | .forallReg _ _ _ a  => rtOf a
  | .forallMod _ _ a    => rtOf a
  | .forallSig _ a      => rtOf a
  | .algPass _ _ _ _    => .algPass .unit
  | .algAct _ _ _ ret _ => .algAct (rtOf ret)
  | .dyn _ _            => .unit
  | .ref _ _ _          => .unit
  | .contP _ _ _ _      => .unit
  | .contD _ _ _ _ _    => .unit

/-- Erase a source context to a runtime context (every binding becomes `some`). -/
def rtCtx : {tv d n : Nat} → Ctx tv d n → RCtx n
  | _, _, _, .empty => RCtx.empty
  | _, _, _, .extend b Γ => RCtx.extend (rtOf b.ty) (rtCtx Γ)

namespace Proofs

/-! ## 2. Translation invariants -/

set_option linter.unusedSimpArgs false in
/-- Every erased type is well-formed at runtime bound `0`. -/
theorem rtOf_wfB_zero {tv d : Nat} (a : Ty tv d) : (rtOf a).wfB 0 = true := by
  induction a with
  | var i => simp [rtOf, RTy.wfB]
  | unit => simp [rtOf, RTy.wfB]
  | bot => simp [rtOf, RTy.wfB]
  | prod a b iha ihb => simp [rtOf, RTy.wfB, iha, ihb]
  | sum a b iha ihb => simp [rtOf, RTy.wfB, iha, ihb]
  | mu body ih => simp [rtOf, RTy.wfB, ih]
  | arrow r m a b iha ihb => simp [rtOf, RTy.wfB, iha, ihb]
  | forallTy k body ih => simp [rtOf, RTy.wfB, ih]
  | forallReg r m bd body ih => simp [rtOf, RTy.wfB, ih]
  | forallMod m1 m2 body ih => simp [rtOf, RTy.wfB, ih]
  | forallSig s body ih => simp [rtOf, RTy.wfB, ih]
  | algPass r m s aid => simp [rtOf, RTy.wfB]
  | algAct r m g ret aid ih => simp [rtOf, RTy.wfB, ih]
  | dyn s ret ih => simp [rtOf, RTy.wfB]
  | ref r m a ih => simp [rtOf, RTy.wfB]
  | contP r m g q => simp [rtOf, RTy.wfB]
  | contD r m g q ret ih => simp [rtOf, RTy.wfB]

/-- Every erased type is well-formed (`Prop` form) at runtime bound `0`. -/
theorem rtOf_wf_zero {tv d : Nat} (a : Ty tv d) : (rtOf a).wf 0 := rtOf_wfB_zero a

/-- Region lifting is invisible to the runtime translation. -/
theorem rtOf_shiftR : {tv d : Nat} → (a : Ty tv d) → rtOf a.shiftR = rtOf a
  | _, _, .var i => rfl
  | _, _, .unit => rfl
  | _, _, .bot => rfl
  | _, _, .prod a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .sum a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .mu body => by simp [Ty.shiftR, rtOf, rtOf_shiftR body]
  | _, _, .arrow r m a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .forallTy k body => by simp [Ty.shiftR, rtOf, rtOf_shiftR body]
  | _, _, .forallReg r m bd b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .forallMod m1 m2 b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .forallSig s b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .algPass r m s aid => rfl
  | _, _, .algAct r m g b aid => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .dyn s b => by simp [Ty.shiftR, rtOf]
  | _, _, .ref r m b => by simp [Ty.shiftR, rtOf]
  | _, _, .contP r m g q => rfl
  | _, _, .contD r m g q b => by simp [Ty.shiftR, rtOf]

/-- Type strengthening (`end-reg` / `let` region-0 exit) is invisible at runtime. -/
theorem rtOf_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → rtOf b = rtOf a
  | _, _, .var i, _, h => by simp [Ty.strengthen] at h; subst h; rfl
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
              simp [rtOf, rtOf_strengthen h1, rtOf_strengthen h2]
  | _, _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [rtOf, rtOf_strengthen h1, rtOf_strengthen h2]
  | _, _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf, rtOf_strengthen h1]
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
                  simp [rtOf, rtOf_strengthen h1, rtOf_strengthen h2]
  | _, _, .forallTy k body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf, rtOf_strengthen h1]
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
                  simp [rtOf, rtOf_strengthen h1]
  | _, _, .forallMod m1 m2 a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf, rtOf_strengthen h1]
  | _, _, .forallSig s a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf, rtOf_strengthen h1]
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
              simp [rtOf, rtOf_strengthen h1]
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

theorem RCtx.filterWf_extend {r : Nat} {a : RTy} {Δ : RCtx n} (ha : a.wfB r = true) :
    RCtx.filterWf r (RCtx.extend a Δ) = RCtx.extend a (RCtx.filterWf r Δ) := by
  funext x
  refine Fin.cases ?_ ?_ x
  · simp [RCtx.filterWf, RCtx.extend, ha]
  · intro k
    simp [RCtx.filterWf, RCtx.extend]

/-- The runtime context of a source context is already filtered (every entry is wf at `0`). -/
theorem rtCtx_filterWf : {tv d n : Nat} → (Γ : Ctx tv d n) → RCtx.filterWf 0 (rtCtx Γ) = rtCtx Γ
  | _, _, _, .empty => by funext x; exact Fin.elim0 x
  | _, _, _, .extend b Γ => by
      simp only [rtCtx, RCtx.filterWf_extend (rtOf_wfB_zero b.ty), rtCtx_filterWf Γ]

/-- Context translation commutes with pushing a binding. -/
theorem rtCtx_extend {tv d n : Nat} (b : Binding tv d) (Γ : Ctx tv d n) :
    rtCtx (Ctx.extend b Γ) = RCtx.extend (rtOf b.ty) (rtCtx Γ) := rfl

/-- Context translation commutes with lexical region lifting. -/
theorem rtCtx_shiftR : {tv d n : Nat} → (Γ : Ctx tv d n) → rtCtx (Γ.shiftR) = rtCtx Γ
  | _, _, _, .empty => rfl
  | _, _, _, .extend b Γ => by
      simp only [Ctx.shiftR, rtCtx, rtOf_shiftR, rtCtx_shiftR Γ]

/-- Context translation ignores recorded loans. -/
theorem rtCtx_addLoan : {tv d n : Nat} → (Γ : Ctx tv d n) → (x : Fin n) → (l : Loan d) →
    rtCtx (Ctx.addLoan Γ x l) = rtCtx Γ
  | _, _, _, .empty, x, _ => Fin.elim0 x
  | _, _, _, .extend b Γ, x, l => by
      cases x using Fin.cases with
      | zero => rfl
      | succ k => simp [Ctx.addLoan, rtCtx, rtCtx_addLoan Γ k l]

/-- Context translation commutes with `end-reg` cutting. -/
theorem rtCtx_cut : {tv d n : Nat} → (k : Fin d) → (Γ : Ctx tv d n) → rtCtx (Ctx.cut k Γ) = rtCtx Γ
  | _, _, _, _, .empty => rfl
  | _, _, _, k, .extend b Γ => by
      simp only [Ctx.cut, rtCtx]
      rw [rtCtx_cut k Γ]
      split <;> rfl

/-- Pointwise description of the context translation. -/
theorem rtCtx_get : {tv d n : Nat} → (Γ : Ctx tv d n) → (x : Fin n) →
    rtCtx Γ x = some (rtOf (Γ.get x).ty)
  | _, _, _, .empty, x => Fin.elim0 x
  | _, _, _, .extend b Γ, x => by
      cases x using Fin.cases with
      | zero => rfl
      | succ k => simp only [rtCtx, RCtx.extend]; exact rtCtx_get Γ k

theorem rtCtx_empty : rtCtx (Ctx.empty (tv := 0) (d := 0)) = RCtx.empty := by
  funext x
  exact Fin.elim0 x

end Proofs

/-! ## 3. Fragment: no references / allocation / protocols / `fix` -/

/-- Fragment predicate over source terms: `false` on the forms whose erasure needs the
    layer-1.5 (region tracking / continuation cells). -/
def noRef {s : TermSort} {tv d n : Nat} : Term s tv d n → Bool
  | .var _                 => true
  | .unit                  => true
  | .loc _ _               => false
  | .lam _ _ _ body        => noRef body
  | .pair v1 v2            => noRef v1 && noRef v2
  | .inl v                 => noRef v
  | .inr v                 => noRef v
  | .roll v                => noRef v
  | .algPass _ _ _ _       => true
  | .algAct _ _ _ _ _      => true
  | .val v                 => noRef v
  | .app v1 v2             => noRef v1 && noRef v2
  | .letIn e1 e2           => noRef e1 && noRef e2
  | .split v body          => noRef v && noRef body
  | .case v e1 e2          => noRef v && noRef e1 && noRef e2
  | .unroll v body         => noRef v && noRef body
  | .fix _                 => false
  | .absurd v              => noRef v
  | .borrowLocal _ _ _     => false
  | .borrowOuter _ _ _ _   => false
  | .endReg _ body         => noRef body
  | .refNew _ _            => false
  | .get _                 => false
  | .replace _ _           => false
  | .reborrow _ _ _        => false
  | .reborrowNested _ _ _  => false
  | .toDyn _ _             => false
  | .projRef _ _           => false
  | .splitRef _ _          => false
  | .caseRef _ _ _         => false
  | .withAlgPass _ vAlg b  => noRef vAlg && noRef b
  | .withAlgAct _ _ _      => false
  | .resume _ _ _          => false

namespace Proofs

/-! ## 4. The bridge: `Typing` ⟹ `RTyping` on the erased term -/

theorem typing_erase_rtping {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Ω : Usage d n}
    (h : Typing Δ Γ t a Ω) (hno : noRef t = true) :
    RTyping [] 0 (rtCtx Γ) (erase t) (rtOf a) := by
  revert hno
  induction h with
  | vVar _ => intro _; exact .rVar (rtCtx_get _ _) (rtOf_wf_zero _)
  | vUnit => intro _; exact .rUnit
  | vPair _ _ _ ih1 ih2 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      exact .rPair (ih1 hno.1) (ih2 hno.2)
  | vInl _ _ ih =>
      intro hno; exact .rInl (ih hno) (rtOf_wf_zero _)
  | vInr _ _ ih =>
      intro hno; exact .rInr (ih hno) (rtOf_wf_zero _)
  | vLam _ _ _ _ _ _ _ ih =>
      intro hno
      refine .rLam (Nat.le_refl 0) (rtOf_wf_zero _) (rtOf_wf_zero _) ?_
      rw [rtCtx_extend] at ih
      rw [rtCtx_filterWf]
      exact ih hno
  | tVal _ ih => intro hno; exact .rVal (ih hno)
  | tApp _ _ _ _ ih1 ih2 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      exact .rApp (ih1 hno.1) (ih2 hno.2)
  | tLet _ _ _ _ hstr _ ih1 ih2 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtOf_strengthen hstr]
      rw [rtCtx_extend, rtCtx_shiftR, rtOf_shiftR] at ih2
      exact .rLetReg (ih1 hno.1) (rtOf_wf_zero _) (rtOf_wf_zero _) (ih2 hno.2)
  | tSplit _ _ _ _ _ ih1 ih2 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend, rtCtx_extend] at ih2
      exact .rSplit (ih1 hno.1) (ih2 hno.2)
  | tCase _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend] at ih2
      rw [rtCtx_extend] at ih3
      exact .rCase (ih1 hno.1.1) (ih2 hno.1.2) (ih3 hno.2)
  | tAbsurd _ ih => intro hno; exact .rAbsurd (ih hno) (rtOf_wf_zero _)
  | tEndReg _ _ ih =>
      intro hno
      rw [rtCtx_cut] at ih
      exact ih hno
  | tWithAlgPass _ _ _ _ _ ih1 ih2 =>
      intro hno
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend] at ih2
      exact .rWithAlgPass (ih1 hno.1) (ih2 hno.2)
  | _ => intro hno; simp [noRef] at hno

/-! ## 5. End-to-end: a well-typed closed program never traps -/

theorem erase_no_trap {e : Expr 0 0 0} {a : Ty 0 0} {Ω : Usage 0 0}
    (h : Typing TyEnv.empty Ctx.empty e a Ω) (hno : noRef e = true) :
    ¬ ∃ st', StepStar (.running (erase e) [] [] []) st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  have hrt : RTyping [] 0 RCtx.empty (erase e) (rtOf a) := by
    have hb := typing_erase_rtping h hno
    rwa [rtCtx_empty] at hb
  haveI : FreshK ([] : List ContCell) := ⟨fun k cell hk => by simp at hk⟩
  haveI : LinFresh ([] : Store) :=
    ⟨fun j c cells cell hj _ _ => by simp at hj⟩
  have hconf : ConfigTyping (.running (erase e) [] [] []) (rtOf a) :=
    ConfigTyping.mk (Nat.zero_le _)
      (fun j cells hj => by simp at hj)
      ⟨rfl, fun j => by simp⟩
      hrt .sNil
  exact Proofs.type_safety_no_trap hconf hstar htrap

end Proofs

end Irinquia
