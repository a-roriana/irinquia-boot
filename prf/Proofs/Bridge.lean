import Typing
import Semantics
import Runtime
import Proofs.Soundness
import Proofs.MainSoundness

/-!
# Layer 2 → Layer 1: the single unified erasure bridge

This module is the *only* bridge from the source calculus (`Syntax`/`Typing`) to the runtime
calculus (`Semantics`/`Runtime`).  It replaces the three earlier, largely duplicated bridges
(reference-free, mutable-reference and prompt-parameterized) by one translation and one
fragment.

## The translation

* `rtOf : Ty tv d → RTy` is the bound-`0` erasure used for closures: every region collapses to
  `0`, references/dynamic/protocol types to `.unit`, and an arrow keeps its shape.
* `rtOf1` is the bound-`1` variant used only for reference *payloads* (`.ref 0 (rtOf1 a)`),
  which must be well formed at the interior bound `1`.
* `rtOfP σ` is the main translation: it is prompt-parameterized, rendering
  `.contP (.local i) …` at the runtime prompt `σ i`, `.contP .topReg …` at the root prompt `0`,
  references at `.ref 0 (rtOf1 a)`, closures at `.arrow 0 (rtOf a) (rtOf b)`, and everything
  else componentwise.  `σ` is the environment that maps every source region to the runtime
  prompt it denotes (`EnvBound` keeps it below the bound); `rtOfP_shiftR`/`rtOfP_strengthen`
  record how a prompt scope extends it.  Because reference payloads are prompt-free
  (`noPromptB`), `rtOfP_wfB` needs no invariant beyond `EnvBound`.
* `rtCtx`, `rtCtx1` and `rtCtxP σ` are the corresponding context translations.

## The fragment

`BridgeFrag` is a usage-free *typing* fragment: one constructor per bridged source rule,
twenty-four in all — `var`, `unit`, `prod`, `sum`, `algPass`, `algAct`, `lam`, `app`, `case`,
`let`, `split`, `absurd`, `endReg`, `refNew`, `get`, `replace`, `reborrow`, `toDyn`,
`withAlgPass`, `withAlgAct`, `roll`, `unroll`, plus the `val`/`rec` value plumbing.  The only
non-structural side conditions are the ones the translation genuinely needs:

* `noPromptB` on the payload of `refNew`/`get`/`replace` (references must stay prompt-free);
* `CtxPlain` + `noRef` + `CoverAll` + `contOcc = 0` on a closure body (`lam`), whose erasure is
  typed at bound `0`;
* `TyPlain` on the domain and codomain of an arrow (`app`), because the argument is retyped at
  the arrow's erased domain;
* `Ty.muFlat` for the iso-recursive `roll`/`unroll`;
* the two obligation-flow clauses of `CoverAll` for `case`.

## What is proved

`bridge_erase_rtping` re-types the erasure of every fragment term at *every* store typing,
every bound `≥ 1` and every prompt environment.  `bridge_coverAll`/`bridge_contOcc` show that
such an erasure is branch-covered and mentions no continuation handle, so the configuration
invariant `ConfigTypingLinCov` of `Proofs.MainSoundness` is satisfied at the single-root
initial configuration (`bridge_init_typed`).  The end-to-end statements are
`source_type_safety_no_trap` and its refinements `source_no_dangled`, `source_no_reentered`,
`source_no_leaked`.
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

/-- Every `rtOf` type is droppable (`l0`): the bridge fragment contains no linear
    capability or continuation-handle type, so all `BinderOK` premises are discharged by
    `Or.inl`. -/
theorem rtOf_l0 {tv d : Nat} (a : Ty tv d) : (rtOf a).modality.lower = .l0 := by
  induction a with
  | var _ => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb =>
      simp [rtOf, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | sum a b iha ihb =>
      simp [rtOf, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | mu body ih => simpa [rtOf, RTy.modality] using ih
  | arrow _ _ _ _ => rfl
  | forallTy _ a ih => simpa [rtOf] using ih
  | forallReg _ _ _ a ih => simpa [rtOf] using ih
  | forallMod _ _ a ih => simpa [rtOf] using ih
  | forallSig _ a ih => simpa [rtOf] using ih
  | algPass _ _ _ _ => rfl
  | algAct _ _ _ _ _ => rfl
  | dyn _ _ => rfl
  | ref _ _ _ => rfl
  | contP _ _ _ _ => rfl
  | contD _ _ _ _ _ => rfl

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

/-! ## 3. Fragment: no allocation / protocols / `fix`

The predicate is *sound only in the positive direction*: `noRef t = true` certifies that the
erasure of `t` is typeable at runtime bound `0`, not that `t` avoids every reference.  The
pure view operations `reborrow`, `reborrowNested` and `toDyn` are admitted: their erasure is
`.val (erase v)`, and both the operand and the result type erase to `.unit`, so the erased
`rVal` step is immediate.  `fix`, `refNew` and the store-access forms are rejected for the
reasons documented in the module header. -/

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
  | .roll _                => false
  /- The algebra value tokens are typed by `vAlgPass`/`vAlgAct`; the pure closure-body fragment
     leaves them out (they are bridged by the unified fragment of `Proofs.Bridge`). -/
  | .algPass _ _ _ _       => false
  | .algAct _ _ _ _ _      => false
  | .val v                 => noRef v
  | .app v1 v2             => noRef v1 && noRef v2
  | .letIn e1 e2           => noRef e1 && noRef e2
  | .split v body          => noRef v && noRef body
  | .case v e1 e2          => noRef v && noRef e1 && noRef e2
  | .unroll _ _            => false
  | .fix _                 => false
  | .absurd v              => noRef v
  | .borrowLocal _ _ _     => false
  | .borrowOuter _ _ _ _   => false
  | .endReg _ body         => noRef body
  | .refNew _ _            => false
  | .get _                 => false
  | .replace _ _           => false
  | .reborrow _ _ v        => noRef v
  | .reborrowNested _ _ v  => noRef v
  | .toDyn _ v             => noRef v
  | .projRef _ _           => false
  | .splitRef _ _          => false
  | .caseRef _ _ _         => false
  | .withAlgPass _ vAlg b  => noRef vAlg && noRef b
  | .withAlgAct _ _ _      => false
  | .resume _ _ _          => false

def rtOf1 : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (rtOf1 a) (rtOf1 b)
  | .sum a b            => .sum (rtOf1 a) (rtOf1 b)
  | .mu body            => .mu (rtOf1 body)
  | .arrow _ _ a b      => .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOf1 body
  | .forallReg _ _ _ a  => rtOf1 a
  | .forallMod _ _ a    => rtOf1 a
  | .forallSig _ a      => rtOf1 a
  | .algPass _ _ _ _    => .algPass .unit
  | .algAct _ _ _ ret _ => .algAct (rtOf1 ret)
  | .dyn _ _            => .algPass .unit
  | .ref _ _ a          => .ref 0 (rtOf1 a)
  | .contP _ _ _ _      => .unit
  | .contD _ _ _ _ _    => .unit

/-- Every `rtOf1` type is droppable (`l0`): references are droppable, `.arrow 0 · ·` is
    droppable, and products/sums/`μ` inherit droppability from their parts. -/
theorem rtOf1_l0 {tv d : Nat} (a : Ty tv d) : (rtOf1 a).modality.lower = .l0 := by
  induction a with
  | var _ => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb =>
      simp [rtOf1, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | sum a b iha ihb =>
      simp [rtOf1, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | mu body ih => simpa [rtOf1, RTy.modality] using ih
  | arrow _ _ _ _ => rfl
  | forallTy _ a ih => simpa [rtOf1] using ih
  | forallReg _ _ _ a ih => simpa [rtOf1] using ih
  | forallMod _ _ a ih => simpa [rtOf1] using ih
  | forallSig _ a ih => simpa [rtOf1] using ih
  | algPass _ _ _ _ => rfl
  | algAct _ _ _ _ _ => rfl
  | dyn _ _ => rfl
  | ref _ _ _ => rfl
  | contP _ _ _ _ => rfl
  | contD _ _ _ _ _ => rfl

/-- Erase a source context to a runtime context at bound `1` (every binding becomes `some`). -/
def rtCtx1 : {tv d n : Nat} → Ctx tv d n → RCtx n
  | _, _, _, .empty => RCtx.empty
  | _, _, _, .extend b Γ => RCtx.extend (rtOf1 b.ty) (rtCtx1 Γ)

namespace Proofs

/-! ## 2. Translation invariants -/

set_option linter.unusedSimpArgs false in
/-- Every `rtOf1` type is well-formed at runtime bound `1`.  This is the key invariant that
    lets `.ref 0 ·` be a legal runtime type: `RTy.wfB` requires the payload of a reference in
    region `r` to be well-formed at `r + 1`. -/
theorem rtOf1_wfB_one {tv d : Nat} (a : Ty tv d) : (rtOf1 a).wfB 1 = true := by
  induction a with
  | var _ => simp [rtOf1, RTy.wfB]
  | unit => simp [rtOf1, RTy.wfB]
  | bot => simp [rtOf1, RTy.wfB]
  | prod a b iha ihb => simp [rtOf1, RTy.wfB, iha, ihb]
  | sum a b iha ihb => simp [rtOf1, RTy.wfB, iha, ihb]
  | mu body ih => simp [rtOf1, RTy.wfB, ih]
  | arrow r m a b _ _ =>
      simp [rtOf1, RTy.wfB, rtOf_wfB_zero a, rtOf_wfB_zero b]
  | forallTy _ a ih => simp [rtOf1, RTy.wfB, ih]
  | forallReg _ _ _ a ih => simp [rtOf1, RTy.wfB, ih]
  | forallMod _ _ a ih => simp [rtOf1, RTy.wfB, ih]
  | forallSig _ a ih => simp [rtOf1, RTy.wfB, ih]
  | algPass _ _ _ _ => simp [rtOf1, RTy.wfB]
  | algAct _ _ _ _ _ ih => simp [rtOf1, RTy.wfB, ih]
  | dyn _ _ => simp [rtOf1, RTy.wfB]
  | ref _ _ a ih => simp [rtOf1, RTy.wfB, ih]
  | contP _ _ _ _ => simp [rtOf1, RTy.wfB]
  | contD _ _ _ _ _ => simp [rtOf1, RTy.wfB]

/-- Every `rtOf1` type is well-formed (`Prop` form) at runtime bound `1`. -/
theorem rtOf1_wf_one {tv d : Nat} (a : Ty tv d) : (rtOf1 a).wf 1 := rtOf1_wfB_one a

/-- Region lifting is invisible to the positive-bound translation. -/
theorem rtOf1_shiftR : {tv d : Nat} → (a : Ty tv d) → rtOf1 a.shiftR = rtOf1 a
  | _, _, .var _ => rfl
  | _, _, .unit => rfl
  | _, _, .bot => rfl
  | _, _, .prod a b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR a, rtOf1_shiftR b]
  | _, _, .sum a b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR a, rtOf1_shiftR b]
  | _, _, .mu body => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR body]
  | _, _, .arrow r m a b => by
      simp [Ty.shiftR, rtOf1, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .forallTy _ body => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR body]
  | _, _, .forallReg r m bd b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR b]
  | _, _, .forallMod m1 m2 b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR b]
  | _, _, .forallSig s b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR b]
  | _, _, .algPass r m s aid => rfl
  | _, _, .algAct r m g b aid => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR b]
  | _, _, .dyn s b => by simp [Ty.shiftR, rtOf1]
  | _, _, .ref r m b => by simp [Ty.shiftR, rtOf1, rtOf1_shiftR b]
  | _, _, .contP r m g q => rfl
  | _, _, .contD r m g q b => by simp [Ty.shiftR, rtOf1]

/-- Type strengthening (`end-reg` / `let` region-0 exit) is invisible at runtime. -/
theorem rtOf1_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → rtOf1 b = rtOf1 a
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
              simp [rtOf1, rtOf1_strengthen h1, rtOf1_strengthen h2]
  | _, _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [rtOf1, rtOf1_strengthen h1, rtOf1_strengthen h2]
  | _, _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf1, rtOf1_strengthen h1]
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
                  simp [rtOf1, rtOf_strengthen h1, rtOf_strengthen h2]
  | _, _, .forallTy k body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf1, rtOf1_strengthen h1]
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
                  simp [rtOf1, rtOf1_strengthen h1]
  | _, _, .forallMod m1 m2 a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf1, rtOf1_strengthen h1]
  | _, _, .forallSig s a1, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOf1, rtOf1_strengthen h1]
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
              simp [rtOf1, rtOf1_strengthen h1]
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
              simp [rtOf1, rtOf1_strengthen h1]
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

/-- Context translation commutes with pushing a binding. -/
theorem rtCtx1_extend {tv d n : Nat} (b : Binding tv d) (Γ : Ctx tv d n) :
    rtCtx1 (Ctx.extend b Γ) = RCtx.extend (rtOf1 b.ty) (rtCtx1 Γ) := rfl

/-- Context translation commutes with lexical region lifting. -/
theorem rtCtx1_shiftR : {tv d n : Nat} → (Γ : Ctx tv d n) → rtCtx1 (Γ.shiftR) = rtCtx1 Γ
  | _, _, _, .empty => rfl
  | _, _, _, .extend b Γ => by
      simp only [Ctx.shiftR, rtCtx1, rtOf1_shiftR, rtCtx1_shiftR Γ]

/-- Context translation commutes with `end-reg` cutting (cutting never rewrites the type). -/
theorem rtCtx1_cut : {tv d n : Nat} → (k : Fin d) → (Γ : Ctx tv d n) →
    rtCtx1 (Ctx.cut k Γ) = rtCtx1 Γ
  | _, _, _, _, .empty => rfl
  | _, _, _, k, .extend b Γ => by
      simp only [Ctx.cut, rtCtx1]
      rw [rtCtx1_cut k Γ]
      split <;> rfl

/-- Pointwise description of the positive-bound context translation. -/
theorem rtCtx1_get : {tv d n : Nat} → (Γ : Ctx tv d n) → (x : Fin n) →
    rtCtx1 Γ x = some (rtOf1 (Γ.get x).ty)
  | _, _, _, .empty, x => Fin.elim0 x
  | _, _, _, .extend b Γ, x => by
      cases x using Fin.cases with
      | zero => rfl
      | succ k => simp only [rtCtx1, RCtx.extend]; exact rtCtx1_get Γ k

theorem rtCtx1_empty : rtCtx1 (Ctx.empty (tv := 0) (d := 0)) = RCtx.empty := by
  funext x
  exact Fin.elim0 x

end Proofs

namespace Proofs

/-! ## 5. The bridged fragment runs in the empty store

The erased program of a reference-free source term lives in the empty store, where every
obligation list is empty: there is no region, hence no linear cell to own, and the top-level
obligation assignment is the empty one.  These two facts are what make the dynamic
accounting configuration typing `ConfigTypingLinCov` of `Proofs/MainSoundness.lean`
inhabited on the bridge's initial state.
-/

/-- The `liftOblig` shift of a store-free assignment is store-free. -/
theorem liftOblig_nil {n : Nat} (σ : Fin n → List Loc) (h : ∀ x, σ x = ([] : List Loc)) :
    ∀ y : Fin (n + 1), liftOblig σ y = [] := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact h k

/-- In the empty store every obligation list is empty. -/
theorem termObligsσ_store_nil :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      (∀ x, σ x = ([] : List Loc)) → termObligsσ ([] : Store) σ t = []
  | _, _, .var x, _, h => h x
  | _, _, .unit, _, _ => rfl
  | _, _, .loc _, _, _ => rfl
  | _, _, .lam e, σ, h => termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil σ h)
  | _, _, .pair v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v1 σ h, termObligsσ_store_nil v2 σ h,
        List.nil_append]
  | _, _, .inl v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .inr v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .roll v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .algPass, _, _ => rfl
  | _, _, .algAct, _, _ => rfl
  | _, _, .contP _, _, _ => rfl
  | _, _, .contD _, _, _ => rfl
  | _, _, .val v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .app v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v1 σ h, termObligsσ_store_nil v2 σ h,
        List.nil_append]
  | _, _, .letReg e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil e1 σ h,
        termObligsσ_store_nil e2 (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .split v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig (liftOblig σ))
          (liftOblig_nil (liftOblig σ) (liftOblig_nil σ h)), List.nil_append]
  | _, _, .case v e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e1 (liftOblig σ) (liftOblig_nil σ h),
        termObligsσ_store_nil e2 (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .unroll v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .fix v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .absurd v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .borReg x e, σ, h => by
      simp only [termObligsσ, h x,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .refNew v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .get v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .replace v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v1 σ h, termObligsσ_store_nil v2 σ h,
        List.nil_append]
  | _, _, .projRef _ v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .withAlgPass v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .withAlgAct v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil σ h), List.nil_append]
  | _, _, .resume vK _ v, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil vK σ h, termObligsσ_store_nil v σ h,
        List.nil_append]
  | _, _, .allocLin _, _, _ => rfl
  | _, _, .recLam _, _, _ => rfl
  | _, _, .capture, _, _ => rfl
  | _, _, .consumeLin v, σ, h => termObligsσ_store_nil v σ h

/-- The control expression of a closed program has no obligation in the empty store. -/
theorem exprObligs_store_nil {n : Nat} (e : EExpr n) : exprObligs ([] : Store) e = [] :=
  termObligsσ_store_nil e (fun _ => []) (fun _ => rfl)

/-- The stack of a closed program has no obligation in the empty store. -/
theorem stackObligs_store_nil : ∀ (F : List Frame), stackObligs ([] : Store) F = []
  | [] => rfl
  | .letCont e2 :: F => by
      simp only [stackObligs, exprObligs_store_nil, stackObligs_store_nil F, List.nil_append]
  | .letMark _ :: F => stackObligs_store_nil F
  | .prompt _ :: F => stackObligs_store_nil F

end Proofs

namespace Proofs

/-! ## 6. Linear obligations in a cell-free store

The initial store of the bridge is `[.active []]`: region `0` is live and holds no cell.  Such a
store owns no linear obligation at all — every location lookup fails — so `LinAccounting` is
inhabited at the empty obligation list.  The same fact makes `StoreCoverAll` vacuous.
-/

theorem locOblig_nil_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = [])
    (l : Loc) : locOblig S l = [] := by
  unfold locOblig locLin
  cases hr : S[l.regId]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          have hc : cells = [] := hS _ _ hr
          subst hc
          rfl

/-- In a cell-free store every obligation list of every erased term is empty. -/
theorem termObligsσ_nil_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = []) :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      (∀ x, σ x = ([] : List Loc)) → termObligsσ S σ t = []
  | _, _, .var x, _, h => h x
  | _, _, .unit, _, _ => rfl
  | _, _, .loc l, _, _ => locOblig_nil_of_emptyCells hS l
  | _, _, .lam e, σ, h =>
      termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil σ h)
  | _, _, .pair v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v1 σ h,
        termObligsσ_nil_of_emptyCells hS v2 σ h, List.nil_append]
  | _, _, .inl v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .inr v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .roll v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .algPass, _, _ => rfl
  | _, _, .algAct, _, _ => rfl
  | _, _, .contP _, _, _ => rfl
  | _, _, .contD _, _, _ => rfl
  | _, _, .val v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .app v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v1 σ h,
        termObligsσ_nil_of_emptyCells hS v2 σ h, List.nil_append]
  | _, _, .letReg e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS e1 σ h,
        termObligsσ_nil_of_emptyCells hS e2 (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .split v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig (liftOblig σ))
          (liftOblig_nil (liftOblig σ) (liftOblig_nil σ h)), List.nil_append]
  | _, _, .case v e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e1 (liftOblig σ) (liftOblig_nil σ h),
        termObligsσ_nil_of_emptyCells hS e2 (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .unroll v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .fix v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .absurd v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .borReg x e, σ, h => by
      simp only [termObligsσ, h x,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .refNew v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .get v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .replace v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v1 σ h,
        termObligsσ_nil_of_emptyCells hS v2 σ h, List.nil_append]
  | _, _, .projRef _ v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .withAlgPass v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .withAlgAct v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil σ h),
        List.nil_append]
  | _, _, .resume vK _ v, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS vK σ h,
        termObligsσ_nil_of_emptyCells hS v σ h, List.nil_append]
  | _, _, .allocLin _, _, _ => rfl
  | _, _, .recLam _, _, _ => rfl
  | _, _, .capture, _, _ => rfl
  | _, _, .consumeLin v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h

theorem exprObligs_nil_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = [])
    {n : Nat} (e : EExpr n) : exprObligs S e = [] :=
  termObligsσ_nil_of_emptyCells hS e (fun _ => []) (fun _ => rfl)

theorem stackObligs_nil_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = []) :
    ∀ F : List Frame, stackObligs S F = []
  | [] => rfl
  | .letCont e2 :: F => by
      simp only [stackObligs, exprObligs_nil_of_emptyCells hS e2,
        stackObligs_nil_of_emptyCells hS F, List.nil_append]
  | .letMark _ :: F => stackObligs_nil_of_emptyCells hS F
  | .prompt _ :: F => stackObligs_nil_of_emptyCells hS F

/-- In a cell-free store the exact linear accounting is inhabited at the empty obligation
    list: no cell can be an unconsumed linear cell, because there is no cell at all. -/
theorem linAccounting_nil_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = []) :
    LinAccounting S ([] : List Loc) := by
  refine ⟨List.nodup_nil, fun l => ⟨fun h => ?_, fun h => by simp at h⟩⟩
  obtain ⟨cells, cell, hs, hc, -, -⟩ := h
  rw [hS _ _ hs] at hc
  simp at hc

/-- In a cell-free store every stored payload is covered, vacuously. -/
theorem storeCoverAll_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = []) :
    StoreCoverAll S := by
  intro j c cells cell hj hc
  rw [hS _ _ hj] at hc
  simp at hc

/-! ## 7. The single-root initial configuration

The bridge's initial state: store typing `[.active []]`, store `[.active []]`, region bound `1`.
Its single live region is the machine's one address space — exactly the region every source
region is erased to — and it starts empty, so `refNew` can allocate into it (`rRefNew` and
`Step.refNewOk` both fix region `0`).
-/

/-- Store typing of the single-root initial configuration: one active, empty region `0`. -/
def srcST : StoreTy := [RegTy.active []]

/-- Store of the single-root initial configuration: region `0` with no cells. -/
def srcS : Store := [RegionState.active []]

theorem srcST_zero : srcST[0]? = some (.active []) := rfl

theorem srcS_zero : srcS[0]? = some (.active []) := rfl

theorem src_activeBelow : ActiveBelow 1 srcST :=
  activeBelow_append_active (b := 0) (ST := []) linActiveBelow_nil (by omega)

theorem src_storeOk : StoreOk srcST srcS :=
  storeOk_append_active (ST := []) (S := []) linStoreOk_nil

theorem src_storeLin : StoreLin srcST srcS :=
  storeLin_append_region (ST := []) (S := []) linStoreLin_nil

theorem src_storeUnlocked : StoreUnlocked srcS :=
  storeUnlocked_append_region linStoreUnlocked_nil

/-- The single-root store holds no cell: region `0` is empty and there is no other region. -/
theorem srcS_emptyCells : ∀ (j : Nat) (cells : List RCell),
    srcS[j]? = some (.active cells) → cells = [] := by
  intro j cells hj
  cases j with
  | zero =>
      rw [srcS_zero] at hj
      simp only [Option.some.injEq, RegionState.active.injEq] at hj
      exact hj.symm
  | succ j => simp [srcS] at hj

theorem src_accounting : LinAccounting srcS ([] : List Loc) :=
  linAccounting_nil_of_emptyCells srcS_emptyCells

theorem src_storeCover : StoreCoverAll srcS :=
  storeCoverAll_of_emptyCells srcS_emptyCells

end Proofs

namespace Proofs

/-! ## 10. Plainness: closures and applications at bound `0`

A source closure erases to a *bound-`0`* closure (`rtOf`), so its typing context must be
well-formed at bound `0`, where neither a reference nor a prompt type is well-formed.  The same
holds for the argument of an application, which `rApp` retypes at the arrow's erased domain.
This section supplies the *plainness* machinery that makes both side conditions expressible:
`BridgeFrag.lam` carries `CtxPlain` and `BridgeFrag.app` carries `TyPlain`.

A source type is *plain* when it mentions no `.ref`, `.contP` or `.contD`.  On plain types the
positive-bound erasure `rtOf1` and the bound-`0` erasure `rtOf` coincide
(`rtOf1_eq_rtOf_of_plain`), which is what makes an arrow's domain and codomain translatable at
either bound.
-/

/-- A source type is *plain* when it mentions no reference, no prompt and no continuation
    handle: exactly the types that are well-formed at runtime bound `0`. -/
def TyPlain : {tv d : Nat} → Ty tv d → Bool
  | _, _, .var _              => true
  | _, _, .unit               => true
  | _, _, .bot                => true
  | _, _, .prod a b           => TyPlain a && TyPlain b
  | _, _, .sum a b            => TyPlain a && TyPlain b
  | _, _, .mu body            => TyPlain body
  | _, _, .arrow _ _ a b      => TyPlain a && TyPlain b
  | _, _, .forallTy _ body    => TyPlain body
  | _, _, .forallReg _ _ _ a  => TyPlain a
  | _, _, .forallMod _ _ a    => TyPlain a
  | _, _, .forallSig _ a      => TyPlain a
  | _, _, .algPass _ _ _ _    => true
  | _, _, .algAct _ _ _ ret _ => TyPlain ret
  | _, _, .dyn _ _            => false
  | _, _, .ref _ _ _          => false
  | _, _, .contP _ _ _ _      => false
  | _, _, .contD _ _ _ _ _    => false

/-- A context is *plain* when every binding type is plain. -/
def CtxPlain {tv d n : Nat} (Γ : Ctx tv d n) : Prop := ∀ x : Fin n, TyPlain (Γ.get x).ty = true


theorem tyPlain_prod {tv d : Nat} {a b : Ty tv d}
    (h : TyPlain (.prod a b : Ty tv d) = true) : TyPlain a = true ∧ TyPlain b = true := by
  simpa only [TyPlain, Bool.and_eq_true] using h

theorem tyPlain_sum {tv d : Nat} {a b : Ty tv d}
    (h : TyPlain (.sum a b : Ty tv d) = true) : TyPlain a = true ∧ TyPlain b = true := by
  simpa only [TyPlain, Bool.and_eq_true] using h

theorem tyPlain_arrow {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyPlain (.arrow r m a b : Ty tv d) = true) :
    TyPlain a = true ∧ TyPlain b = true := by
  simpa only [TyPlain, Bool.and_eq_true] using h

/-- On plain types the positive-bound erasure agrees with the bound-`0` erasure. -/
theorem rtOf1_eq_rtOf_of_plain : {tv d : Nat} → (a : Ty tv d) → TyPlain a = true →
    rtOf1 a = rtOf a
  | _, _, .var _ => fun _ => rfl
  | _, _, .unit => fun _ => rfl
  | _, _, .bot => fun _ => rfl
  | _, _, .prod a b => fun h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain a h1, rtOf1_eq_rtOf_of_plain b h2]
  | _, _, .sum a b => fun h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain a h1, rtOf1_eq_rtOf_of_plain b h2]
  | _, _, .mu body => fun h => by rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain body h]
  | _, _, .arrow _ _ _ _ => fun _ => rfl
  | _, _, .forallTy _ body => fun h => by rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain body h]
  | _, _, .forallReg _ _ _ a => fun h => by rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain a h]
  | _, _, .forallMod _ _ a => fun h => by rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain a h]
  | _, _, .forallSig _ a => fun h => by rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain a h]
  | _, _, .algPass _ _ _ _ => fun _ => rfl
  | _, _, .algAct _ _ _ ret _ => fun h => by
      rw [rtOf1, rtOf, rtOf1_eq_rtOf_of_plain ret h]
  | _, _, .dyn _ _ => fun h => by cases h
  | _, _, .ref _ _ _ => fun h => by cases h
  | _, _, .contP _ _ _ _ => fun h => by cases h
  | _, _, .contD _ _ _ _ _ => fun h => by cases h

/-- A plain type erases to a type well-formed at runtime bound `0`. -/
theorem rtOf1_wfB_zero_of_plain {tv d : Nat} (a : Ty tv d) (h : TyPlain a = true) :
    (rtOf1 a).wfB 0 = true := by
  rw [rtOf1_eq_rtOf_of_plain a h]
  exact rtOf_wfB_zero a

theorem ctxPlain_extend {tv d n : Nat} {Γ : Ctx tv d n} {b : Binding tv d}
    (hb : TyPlain b.ty = true) (h : CtxPlain Γ) : CtxPlain (Ctx.extend b Γ) := by
  intro x
  cases x using Fin.cases with
  | zero => exact hb
  | succ k => exact h k

theorem ctxPlain_get {tv d n : Nat} {Γ : Ctx tv d n} (h : CtxPlain Γ) (x : Fin n) :
    TyPlain (Γ.get x).ty = true := h x

/-- Plainness is invisible to region lifting. -/
theorem tyPlain_shiftR : {tv d : Nat} → (a : Ty tv d) → TyPlain a = true → TyPlain a.shiftR = true
  | _, _, .var _ => fun _ => rfl
  | _, _, .unit => fun _ => rfl
  | _, _, .bot => fun _ => rfl
  | _, _, .prod a b => fun h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      show (TyPlain a.shiftR && TyPlain b.shiftR) = true
      rw [tyPlain_shiftR a h1, tyPlain_shiftR b h2]
      rfl
  | _, _, .sum a b => fun h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      show (TyPlain a.shiftR && TyPlain b.shiftR) = true
      rw [tyPlain_shiftR a h1, tyPlain_shiftR b h2]
      rfl
  | _, _, .mu body => fun h => tyPlain_shiftR body h
  | _, _, .arrow _ _ a b => fun h => by
      obtain ⟨h1, h2⟩ := tyPlain_arrow h
      show (TyPlain a.shiftR && TyPlain b.shiftR) = true
      rw [tyPlain_shiftR a h1, tyPlain_shiftR b h2]
      rfl
  | _, _, .forallTy _ body => fun h => tyPlain_shiftR body h
  | _, _, .forallReg _ _ _ a => fun h => tyPlain_shiftR a h
  | _, _, .forallMod _ _ a => fun h => tyPlain_shiftR a h
  | _, _, .forallSig _ a => fun h => tyPlain_shiftR a h
  | _, _, .algPass _ _ _ _ => fun _ => rfl
  | _, _, .algAct _ _ _ ret _ => fun h => tyPlain_shiftR ret h
  | _, _, .dyn _ _ => fun h => by cases h
  | _, _, .ref _ _ _ => fun h => by cases h
  | _, _, .contP _ _ _ _ => fun h => by cases h
  | _, _, .contD _ _ _ _ _ => fun h => by cases h

theorem ctxPlain_shiftR : {tv d n : Nat} → (Γ : Ctx tv d n) → CtxPlain Γ → CtxPlain (Γ.shiftR)
  | _, _, _, .empty, _ => fun x => Fin.elim0 x
  | _, _, _, .extend b Γ, h => by
      refine ctxPlain_extend ?_ (ctxPlain_shiftR Γ (fun x => h x.succ))
      exact tyPlain_shiftR b.ty (h 0)

/-- Context translation agrees with the bound-`0` translation on plain contexts. -/
theorem rtCtx1_eq_rtCtx_of_plain : {tv d n : Nat} → (Γ : Ctx tv d n) → CtxPlain Γ →
    rtCtx1 Γ = rtCtx Γ
  | _, _, _, .empty, _ => rfl
  | _, _, _, .extend b Γ, h => by
      have hb : TyPlain b.ty = true := h 0
      have hΓ : CtxPlain Γ := fun x => h x.succ
      simp only [rtCtx1, rtCtx, rtOf1_eq_rtOf_of_plain b.ty hb, rtCtx1_eq_rtCtx_of_plain Γ hΓ]

/-- On a plain context the filtered positive-bound context is the bound-`0` context. -/
theorem rtCtx1_filterWf_eq {tv d n : Nat} {Γ : Ctx tv d n} (h : CtxPlain Γ) :
    RCtx.filterWf 0 (rtCtx1 Γ) = rtCtx Γ := by
  rw [rtCtx1_eq_rtCtx_of_plain Γ h, rtCtx_filterWf]

/-- Plainness is preserved by type strengthening (`let` / `end-reg` region exit). -/
theorem tyPlain_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → TyPlain a = true → TyPlain b = true
  | _, _, .var _, _, h, _ => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .unit, _, h, _ => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .bot, _, h, _ => by simp [Ty.strengthen] at h; subst h; rfl
  | _, _, .prod a1 a2, _, h, hp => by
      obtain ⟨hp1, hp2⟩ := tyPlain_prod hp
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp only [TyPlain, tyPlain_strengthen (a := a1) (b := a1') h1 hp1,
                tyPlain_strengthen (a := a2) (b := a2') h2 hp2]
              rfl
  | _, _, .sum a1 a2, _, h, hp => by
      obtain ⟨hp1, hp2⟩ := tyPlain_sum hp
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp only [TyPlain, tyPlain_strengthen (a := a1) (b := a1') h1 hp1,
                tyPlain_strengthen (a := a2) (b := a2') h2 hp2]
              rfl
  | _, _, .mu body, _, h, hp => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          exact tyPlain_strengthen (a := body) (b := body') h1 hp
  | _, _, .arrow r m a1 a2, _, h, hp => by
      obtain ⟨hp1, hp2⟩ := tyPlain_arrow hp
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
                  simp only [TyPlain, tyPlain_strengthen (a := a1) (b := a1') h1 hp1,
                    tyPlain_strengthen (a := a2) (b := a2') h2 hp2]
                  rfl
  | _, _, .forallTy _ body, _, h, hp => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          exact tyPlain_strengthen (a := body) (b := body') h1 hp
  | _, _, .forallReg r m bd a1, _, h, hp => by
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
                  exact tyPlain_strengthen (a := a1) (b := a1') h1 hp
  | _, _, .forallMod m1 m2 a1, _, h, hp => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          exact tyPlain_strengthen (a := a1) (b := a1') h1 hp
  | _, _, .forallSig sg a1, _, h, hp => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          simp [Ty.strengthen, h1] at h
          subst h
          exact tyPlain_strengthen (a := a1) (b := a1') h1 hp
  | _, _, .algPass r m sg aid, _, h, _ => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' => simp [Ty.strengthen, hr] at h; subst h; rfl
  | _, _, .algAct r m g b0 aid, _, h, hp => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : b0.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some b0' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              exact tyPlain_strengthen (a := b0) (b := b0') h1 hp
  | _, _, .dyn _ _, _, _, hp => by simp only [TyPlain] at hp; cases hp
  | _, _, .ref _ _ _, _, _, hp => by simp only [TyPlain] at hp; cases hp
  | _, _, .contP _ _ _ _, _, _, hp => by simp only [TyPlain] at hp; cases hp
  | _, _, .contD _ _ _ _ _, _, _, hp => by simp only [TyPlain] at hp; cases hp

theorem ctxPlain_cut : {tv d n : Nat} → (k : Fin d) → (Γ : Ctx tv d n) → CtxPlain Γ →
    CtxPlain (Ctx.cut k Γ)
  | _, _, _, _, .empty, _ => fun x => Fin.elim0 x
  | _, _, _, k, .extend b Γ, h => by
      refine ctxPlain_extend ?_ (ctxPlain_cut k Γ (fun x => h x.succ))
      split <;> exact h 0

end Proofs

namespace Proofs

/-! ## 12. Erasure facts shared by every fragment

The erased term never mentions a continuation handle, so the single-shot budget `ContAccounting`
is discharged once and for all; and §4's bridge is insensitive to the store typing, so a closure
body can be typed in the ambient store.
-/


/-- No source term erases to a term mentioning a continuation handle. -/
theorem contOcc_erase_zero : {s : TermSort} → {tv d n : Nat} → (t : Term s tv d n) →
    ∀ k : ContId, contOcc k (erase t) = 0
  | _, _, _, _, .var _ => fun _ => rfl
  | _, _, _, _, .unit => fun _ => rfl
  | _, _, _, _, .loc _ _ => fun _ => rfl
  | _, _, _, _, .lam _ _ _ body => fun k => contOcc_erase_zero body k
  | _, _, _, _, .pair v1 v2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v1 k, contOcc_erase_zero v2 k, Nat.add_zero]
  | _, _, _, _, .inl v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .inr v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .roll v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .algPass _ _ _ _ => fun _ => rfl
  | _, _, _, _, .algAct _ _ _ _ _ => fun _ => rfl
  | _, _, _, _, .val v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .app v1 v2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v1 k, contOcc_erase_zero v2 k, Nat.add_zero]
  | _, _, _, _, .letIn e1 e2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero e1 k, contOcc_erase_zero e2 k, Nat.add_zero]
  | _, _, _, _, .split v e => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e k, Nat.add_zero]
  | _, _, _, _, .case v e1 e2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e1 k,
        contOcc_erase_zero e2 k, Nat.add_zero]
  | _, _, _, _, .unroll v e => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e k, Nat.add_zero]
  | _, _, _, _, .fix v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .absurd v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .borrowLocal _ _ e => fun k => contOcc_erase_zero e k
  | _, _, _, _, .borrowOuter _ _ _ e => fun k => contOcc_erase_zero e k
  | _, _, _, _, .endReg _ e => fun k => contOcc_erase_zero e k
  | _, _, _, _, .refNew _ v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .get v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .replace v1 v2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v1 k, contOcc_erase_zero v2 k, Nat.add_zero]
  | _, _, _, _, .reborrow _ _ v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .reborrowNested _ _ v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .toDyn _ v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .projRef _ v => fun k => contOcc_erase_zero v k
  | _, _, _, _, .splitRef v e => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e k, Nat.add_zero]
  | _, _, _, _, .caseRef v e1 e2 => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e1 k,
        contOcc_erase_zero e2 k, Nat.add_zero]
  | _, _, _, _, .withAlgPass _ v e => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e k, Nat.add_zero]
  | _, _, _, _, .withAlgAct _ v e => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero v k, contOcc_erase_zero e k, Nat.add_zero]
  | _, _, _, _, .resume vK _ v => fun k => by
      simp only [erase, contOcc, contOcc_erase_zero vK k, contOcc_erase_zero v k, Nat.add_zero]

set_option linter.unusedSimpArgs false in
/-- The §4 bridge is insensitive to the store typing. -/
theorem typing_erase_rtping_any {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} {Ω : Usage d n}
    (h : Typing Δ Γ t a Ω) (hno : noRef t = true) :
    ∀ ST : StoreTy, RTyping ST 0 (rtCtx Γ) (erase t) (rtOf a) := by
  revert hno
  induction h with
  | vVar _ => intro _ ST; exact .rVar (rtCtx_get _ _) (rtOf_wf_zero _)
  | vUnit => intro _ ST; exact .rUnit
  | vPair _ _ _ ih1 ih2 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      exact .rPair (ih1 hno.1 ST) (ih2 hno.2 ST)
  | vInl _ _ ih => intro hno ST; exact .rInl (ih hno ST) (rtOf_wf_zero _)
  | vInr _ _ ih => intro hno ST; exact .rInr (ih hno ST) (rtOf_wf_zero _)
  | vLam _ _ _ _ _ _ _ ih =>
      intro hno ST
      refine .rLam (Nat.le_refl 0) (rtOf_wf_zero _) (rtOf_wf_zero _) ?_ (Or.inl (rtOf_l0 _))
      rw [rtCtx_extend] at ih
      rw [rtCtx_filterWf]
      exact ih hno ST
  | tVal _ ih => intro hno ST; exact .rVal (ih hno ST)
  | tApp _ _ _ _ ih1 ih2 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      exact .rApp (ih1 hno.1 ST) (ih2 hno.2 ST)
  | tLet _ _ _ _ hstr _ ih1 ih2 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtOf_strengthen hstr]
      rw [rtCtx_extend, rtCtx_shiftR, rtOf_shiftR] at ih2
      exact .rLetReg (ih1 hno.1 ST) (rtOf_wf_zero _) (rtOf_wf_zero _) (ih2 hno.2 ST)
        (Or.inl (rtOf_l0 _))
  | tSplit _ _ _ _ _ ih1 ih2 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend, rtCtx_extend] at ih2
      exact .rSplit (ih1 hno.1 ST) (ih2 hno.2 ST) ⟨Or.inl (rtOf_l0 _), Or.inl (rtOf_l0 _)⟩
  | tCase _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend] at ih2
      rw [rtCtx_extend] at ih3
      exact .rCase (ih1 hno.1.1 ST) (ih2 hno.1.2 ST) (ih3 hno.2 ST)
        (Or.inl (rtOf_l0 _)) (Or.inl (rtOf_l0 _))
  | tAbsurd _ ih => intro hno ST; exact .rAbsurd (ih hno ST) (rtOf_wf_zero _)
  | tEndReg _ _ ih =>
      intro hno ST
      rw [rtCtx_cut] at ih
      exact ih hno ST
  | tWithAlgPass _ _ _ _ _ ih1 ih2 =>
      intro hno ST
      simp only [noRef, Bool.and_eq_true] at hno
      rw [rtCtx_extend] at ih2
      exact .rWithAlgPass (ih1 hno.1 ST) (ih2 hno.2 ST) (Or.inl rfl)
  | tReborrow _ _ _ _ _ ih => intro hno ST; exact .rVal (ih hno ST)
  | tReborrowNested _ _ _ _ _ _ _ ih => intro hno ST; exact .rVal (ih hno ST)
  | tToDyn _ ih => intro hno ST; exact .rVal (ih hno ST)
  | _ => intro hno; simp [noRef] at hno

end Proofs

def promptOf {d : Nat} (σ : Fin d → Nat) : Reg d → Nat
  | .local i => σ i
  | .topReg  => 0

theorem promptOf_local {d : Nat} (σ : Fin d → Nat) (i : Fin d) :
    promptOf σ (.local i) = σ i := rfl

theorem promptOf_topReg {d : Nat} (σ : Fin d → Nat) : promptOf σ (.topReg : Reg d) = 0 := rfl

/-- Prompt-parameterized erasure of a source type: prompt types are rendered at the runtime
    prompt `promptOf σ r`, references point into the single runtime region `0` with the
    prompt-erasing payload `rtOf1 a`, and everything else keeps the shape of `rtOf1`. -/
def rtOfP {tv d : Nat} (σ : Fin d → Nat) : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (rtOfP σ a) (rtOfP σ b)
  | .sum a b            => .sum (rtOfP σ a) (rtOfP σ b)
  | .mu body            => .mu (rtOfP σ body)
  | .arrow _ _ a b      => .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOfP σ body
  | .forallReg _ _ _ a  => rtOfP σ a
  | .forallMod _ _ a    => rtOfP σ a
  | .forallSig _ a      => rtOfP σ a
  | .algPass _ _ _ _    => .algPass .unit
  | .algAct _ _ _ ret _ => .algAct (rtOfP σ ret)
  | .dyn _ _            => .algPass .unit
  | .ref _ _ a          => .ref 0 (rtOf1 a)
  | .contP r _ _ _      => .contP (promptOf σ r)
  | .contD _ _ _ _ _    => .unit

/-- `σ` maps every source region strictly below the runtime bound.  This is the only side
    condition the well-formedness lemma `rtOfP_wfB` needs. -/
def EnvBound {d : Nat} (σ : Fin d → Nat) (bound : Nat) : Prop := ∀ i, σ i < bound

/-- Decidable "the type mentions no prompt at all".  This is the side condition attached to the
    reference payloads: `RTy.wfB` requires the payload of `.ref 0 a` to be well formed at the
    interior bound `1`, which no rendered prompt satisfies. -/
def noPromptB {tv d : Nat} : Ty tv d → Bool
  | .var _              => true
  | .unit               => true
  | .bot                => true
  | .prod a b           => noPromptB a && noPromptB b
  | .sum a b            => noPromptB a && noPromptB b
  | .mu body            => noPromptB body
  | .arrow _ _ a b      => noPromptB a && noPromptB b
  | .forallTy _ body    => noPromptB body
  | .forallReg _ _ _ a  => noPromptB a
  | .forallMod _ _ a    => noPromptB a
  | .forallSig _ a      => noPromptB a
  | .algPass _ _ _ _    => true
  | .algAct _ _ _ ret _ => noPromptB ret
  | .dyn _ a            => noPromptB a
  | .ref _ _ a          => noPromptB a
  | .contP _ _ _ _      => false
  | .contD _ _ _ _ a    => noPromptB a


namespace Proofs

/-! ## 1. Translation invariants -/

/-- The rendered prompt of any source region stays below the bound. -/
theorem promptOf_lt {d : Nat} (σ : Fin d → Nat) {bound : Nat} (hb : 1 ≤ bound)
    (henv : EnvBound σ bound) : (r : Reg d) → promptOf σ r < bound
  | .local i => henv i
  | .topReg => by show (0 : Nat) < bound; omega

set_option linter.unusedSimpArgs false in
/-- Every `rtOfP` type is droppable (`l0`), so all `BinderOK` premises are discharged by the
    `l0` branch. -/
theorem rtOfP_l0 {tv d : Nat} (σ : Fin d → Nat) (a : Ty tv d) :
    (rtOfP σ a).modality.lower = .l0 := by
  induction a with
  | var _ => rfl
  | unit => rfl
  | bot => rfl
  | prod a b iha ihb =>
      simp [rtOfP, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | sum a b iha ihb =>
      simp [rtOfP, RTy.modality, Modality.meet, Lower.add, iha, ihb]
  | mu body ih => simpa [rtOfP, RTy.modality] using ih σ
  | arrow _ _ _ _ => rfl
  | forallTy _ a ih => simpa [rtOfP] using ih σ
  | forallReg _ _ _ a ih => simpa [rtOfP] using ih σ
  | forallMod _ _ a ih => simpa [rtOfP] using ih σ
  | forallSig _ a ih => simpa [rtOfP] using ih σ
  | algPass _ _ _ _ => rfl
  | algAct _ _ _ _ _ => rfl
  | dyn _ _ => rfl
  | ref _ _ _ => rfl
  | contP r _ _ _ => cases r <;> rfl
  | contD _ _ _ _ _ => rfl

set_option linter.unusedSimpArgs false in
/-- **Every translated type is well formed at every positive bound.**  References use the
    prompt-erasing payload `rtOf1 a`, so no prompt ever reaches an interior bound; the rendered
    prompts themselves stay below `bound` by `EnvBound`. -/
theorem rtOfP_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} (hb : 1 ≤ bound)
    (henv : EnvBound σ bound) (a : Ty tv d) : (rtOfP σ a).wfB bound = true := by
  induction a with
  | var _ => simp [rtOfP, RTy.wfB]
  | unit => simp [rtOfP, RTy.wfB]
  | bot => simp [rtOfP, RTy.wfB]
  | prod a b iha ihb => simp [rtOfP, RTy.wfB, iha henv, ihb henv]
  | sum a b iha ihb => simp [rtOfP, RTy.wfB, iha henv, ihb henv]
  | mu body ih => simp [rtOfP, RTy.wfB, ih henv]
  | arrow _ _ a b =>
      simp [rtOfP, RTy.wfB, rtOf_wfB_zero a, rtOf_wfB_zero b]
  | forallTy _ a ih => simp [rtOfP, RTy.wfB, ih henv]
  | forallReg _ _ _ a ih => simp [rtOfP, RTy.wfB, ih henv]
  | forallMod _ _ a ih => simp [rtOfP, RTy.wfB, ih henv]
  | forallSig _ a ih => simp [rtOfP, RTy.wfB, ih henv]
  | algPass _ _ _ _ => simp [rtOfP, RTy.wfB]
  | algAct _ _ _ _ _ ih => simp [rtOfP, RTy.wfB, ih henv]
  | dyn _ _ => simp [rtOfP, RTy.wfB]
  | ref _ _ a =>
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hb, rtOf1_wfB_one a⟩
  | contP r _ _ _ =>
      simp only [rtOfP, RTy.wfB]
      exact decide_eq_true (promptOf_lt σ hb henv r)
  | contD _ _ _ _ _ => simp [rtOfP, RTy.wfB]

/-- Every `rtOfP` type is well formed (`Prop` form) at every positive bound. -/
theorem rtOfP_wf {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} (hb : 1 ≤ bound)
    (henv : EnvBound σ bound) (a : Ty tv d) : (rtOfP σ a).wf bound :=
  rtOfP_wfB hb henv a

set_option linter.unusedSimpArgs false in
/-- Region lifting is invisible to the prompt-parameterized translation: the shifted type is the
    type translated under `σ ∘ succ`, since `a.shiftR` never mentions region `0`. -/
theorem rtOfP_shiftR {tv d : Nat} (σ : Fin (d + 1) → Nat) :
    (a : Ty tv d) → rtOfP σ a.shiftR = rtOfP (fun i => σ i.succ) a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ a, rtOfP_shiftR σ b]
  | .sum a b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ a, rtOfP_shiftR σ b]
  | .mu body => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ body]
  | .arrow _ _ a b => by simp [Ty.shiftR, rtOfP, rtOf_shiftR a, rtOf_shiftR b]
  | .forallTy _ body => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ body]
  | .forallReg _ _ _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .forallMod _ _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .forallSig _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .algPass _ _ _ _ => by simp [Ty.shiftR, rtOfP]
  | .algAct _ _ _ b _ => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .dyn _ b => by simp [Ty.shiftR, rtOfP]
  | .ref _ _ b => by simp [Ty.shiftR, rtOfP, rtOf1_shiftR b]
  | .contP r _ _ _ => by
      simp only [Ty.shiftR, rtOfP]
      cases r <;> rfl
  | .contD _ _ _ _ _ => by simp [Ty.shiftR, rtOfP]

/-- Successor-indexed extension of an environment is the environment itself. -/
theorem finCases_succ_fun {d : Nat} (k : Nat) (σ : Fin d → Nat) :
    (fun i : Fin d => Fin.cases k σ i.succ) = σ := by
  funext i
  simp

/-- The form of `rtOfP_shiftR` used when a prompt scope is entered: extending the environment
    with the machine-allocated prompt `p` (`σ' = Fin.cases p σ`) leaves the translation of every
    region-lifted type unchanged. -/
theorem rtOfP_shiftR_cases {tv d : Nat} (σ : Fin d → Nat) (p : Nat) :
    (a : Ty tv d) → rtOfP (Fin.cases p σ) a.shiftR = rtOfP σ a
  | a => by rw [rtOfP_shiftR, finCases_succ_fun]

/-- The prompt rendered for a surviving region is unchanged by `end-reg` strengthening. -/
theorem promptOf_strengthen {d : Nat} (σ : Fin d → Nat) (k : Nat) :
    (r : Reg (d + 1)) → (r' : Reg d) → r.strengthen = some r' →
      promptOf σ r' = promptOf (Fin.cases k σ) r
  | .local i, r', h => by
      cases i using Fin.cases with
      | zero => simp [Reg.strengthen] at h
      | succ j =>
          simp only [Reg.strengthen, Fin.cases_succ, Option.some.injEq] at h
          subst h
          rfl
  | .topReg, r', h => by
      simp only [Reg.strengthen, Option.some.injEq] at h
      subst h
      rfl

set_option linter.unusedSimpArgs false in
/-- Region strengthening (`end-reg` / `let`-region exit) commutes with the prompt-parameterized
    translation: the strengthened type is the original translated under an environment that
    agrees on every surviving region. -/
theorem rtOfP_strengthen (σ : Fin d → Nat) (k : Nat) : {tv : Nat} →
    {a : Ty tv (d + 1)} → {b : Ty tv d} → a.strengthen = some b →
      rtOfP σ b = rtOfP (Fin.cases k σ) a
  | _, .var _, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, .unit, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, .bot, _, h => by simp [Ty.strengthen] at h; subst h; rfl
  | _, .prod a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [rtOfP, rtOfP_strengthen σ k h1, rtOfP_strengthen σ k h2]
  | _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [rtOfP, rtOfP_strengthen σ k h1, rtOfP_strengthen σ k h2]
  | _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .arrow r m a1 a2, _, h => by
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
                  simp [rtOfP, rtOf_strengthen h1, rtOf_strengthen h2]
  | _, .forallTy _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .forallReg r m bd body, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases hb : bd.strengthen with
          | none => simp [Ty.strengthen, hr, hb] at h
          | some bd' =>
              cases h1 : body.strengthen with
              | none => simp [Ty.strengthen, hr, hb, h1] at h
              | some body' =>
                  simp [Ty.strengthen, hr, hb, h1] at h
                  subst h
                  simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .forallMod _ _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .forallSig _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .algPass r m s aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          rfl
  | _, .algAct r m g ret aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [rtOfP, rtOfP_strengthen σ k h1]
  | _, .dyn _ ret, _, h => by
      cases h1 : ret.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some ret' =>
          simp [Ty.strengthen, h1] at h
          subst h
          rfl
  | _, .ref r m a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [rtOfP, rtOf1_strengthen h1]
  | _, .contP r m g q, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          simp only [rtOfP]
          rw [promptOf_strengthen σ k r r' hr]
  | _, .contD r m g q ret, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              rfl

set_option linter.unusedSimpArgs false in
/-- Type-variable lifting is invisible to the bound-`0` translation. -/
theorem rtOf_shiftTV {tv d : Nat} : (a : Ty tv d) → rtOf a.shiftTV = rtOf a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a, rtOf_shiftTV b]
  | .sum a b => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a, rtOf_shiftTV b]
  | .mu body => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV body]
  | .arrow _ _ a b => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a, rtOf_shiftTV b]
  | .forallTy _ body => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV body]
  | .forallReg _ _ _ a => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a]
  | .forallMod _ _ a => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a]
  | .forallSig _ a => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV a]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV ret]
  | .dyn _ _ => rfl
  | .ref _ _ _ => rfl
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

/-- Type-variable lifting is invisible to the bound-`1` translation. -/
theorem rtOf1_shiftTV {tv d : Nat} : (a : Ty tv d) → rtOf1 a.shiftTV = rtOf1 a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a, rtOf1_shiftTV b]
  | .sum a b => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a, rtOf1_shiftTV b]
  | .mu body => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV body]
  | .arrow _ _ a b => by simp [Ty.shiftTV, rtOf1, rtOf_shiftTV a, rtOf_shiftTV b]
  | .forallTy _ body => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV body]
  | .forallReg _ _ _ a => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a]
  | .forallMod _ _ a => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a]
  | .forallSig _ a => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV ret]
  | .dyn _ _ => rfl
  | .ref _ _ a => by simp [Ty.shiftTV, rtOf1, rtOf1_shiftTV a]
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

/-- Type-variable lifting is invisible to the prompt translation (type variables erase to
    `.unit` in every position). -/
theorem rtOfP_shiftTV {tv d : Nat} (σ : Fin d → Nat) :
    (a : Ty tv d) → rtOfP σ a.shiftTV = rtOfP σ a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a, rtOfP_shiftTV σ b]
  | .sum a b => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a, rtOfP_shiftTV σ b]
  | .mu body => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ body]
  | .arrow _ _ a b => by simp [Ty.shiftTV, rtOfP, rtOf_shiftTV a, rtOf_shiftTV b]
  | .forallTy _ body => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ body]
  | .forallReg _ _ _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .forallMod _ _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .forallSig _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ ret]
  | .dyn _ _ => rfl
  | .ref _ _ a => by simp [Ty.shiftTV, rtOfP, rtOf1_shiftTV a]
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ _ => rfl

set_option linter.unusedSimpArgs false in
/-- **Type-variable substitution is invisible to all three erasures** at every variable whose
    substitute erases to `.unit` in all three: since `.var` erases to `.unit` everywhere, this
    covers every renaming substitution (and hence every `instTV` applied to a body that does not
    mention its own type variable). -/
theorem erases_substTV_of_occ {tv d : Nat} (σ : Fin d → Nat) :
    {tv' : Nat} → (A : Ty tv' d) → (ρ : Fin tv' → Ty tv d) →
      (∀ i : Fin tv', Ty.occTV i.val A = true →
        rtOf (ρ i) = .unit ∧ rtOf1 (ρ i) = .unit ∧ rtOfP σ (ρ i) = .unit) →
      rtOf (A.substTV ρ) = rtOf A ∧ rtOf1 (A.substTV ρ) = rtOf1 A ∧
        rtOfP σ (A.substTV ρ) = rtOfP σ A
  | _, .var i, ρ, h => by
      exact h i (by simp only [Ty.occTV, decide_eq_true_eq])
  | _, .unit, _, _ => ⟨rfl, rfl, rfl⟩
  | _, .bot, _, _ => ⟨rfl, rfl, rfl⟩
  | _, .prod a b, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2, hb3⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1], by simp [Ty.substTV, rtOf1, ha2, hb2],
        by simp [Ty.substTV, rtOfP, ha3, hb3]⟩
  | _, .sum a b, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2, hb3⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1], by simp [Ty.substTV, rtOf1, ha2, hb2],
        by simp [Ty.substTV, rtOfP, ha3, hb3]⟩
  | _, .mu body, ρ, h => by
      have hl : ∀ i : Fin _, Ty.occTV i.val body = true →
          rtOf (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOf1 (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOfP σ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit := by
        intro i hi
        cases i using Fin.cases with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ j =>
            obtain ⟨h1, h2, h3⟩ := h j (by simpa [Ty.occTV] using hi)
            refine ⟨?_, ?_, ?_⟩
            · rw [Fin.cases_succ, rtOf_shiftTV]; exact h1
            · rw [Fin.cases_succ, rtOf1_shiftTV]; exact h2
            · rw [Fin.cases_succ, rtOfP_shiftTV]; exact h3
      obtain ⟨hb1, hb2, hb3⟩ := erases_substTV_of_occ σ body _ hl
      exact ⟨by simp [Ty.substTV, rtOf, hb1], by simp [Ty.substTV, rtOf1, hb2],
        by simp [Ty.substTV, rtOfP, hb3]⟩
  | _, .arrow _ _ a b, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2, hb3⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1], by simp [Ty.substTV, rtOf1, ha1, hb1],
        by simp [Ty.substTV, rtOfP, ha1, hb1]⟩
  | _, .forallTy _ body, ρ, h => by
      have hl : ∀ i : Fin _, Ty.occTV i.val body = true →
          rtOf (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOf1 (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOfP σ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit := by
        intro i hi
        cases i using Fin.cases with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ j =>
            obtain ⟨h1, h2, h3⟩ := h j (by simpa [Ty.occTV] using hi)
            refine ⟨?_, ?_, ?_⟩
            · rw [Fin.cases_succ, rtOf_shiftTV]; exact h1
            · rw [Fin.cases_succ, rtOf1_shiftTV]; exact h2
            · rw [Fin.cases_succ, rtOfP_shiftTV]; exact h3
      obtain ⟨hb1, hb2, hb3⟩ := erases_substTV_of_occ σ body _ hl
      exact ⟨by simp [Ty.substTV, rtOf, hb1], by simp [Ty.substTV, rtOf1, hb2],
        by simp [Ty.substTV, rtOfP, hb3]⟩
  | _, .forallReg _ _ _ a, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOf1, ha2],
        by simp [Ty.substTV, rtOfP, ha3]⟩
  | _, .forallMod _ _ a, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOf1, ha2],
        by simp [Ty.substTV, rtOfP, ha3]⟩
  | _, .forallSig _ a, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOf1, ha2],
        by simp [Ty.substTV, rtOfP, ha3]⟩
  | _, .algPass _ _ _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, .algAct _ _ _ ret _, ρ, h => by
      obtain ⟨hr1, hr2, hr3⟩ := erases_substTV_of_occ σ ret ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, hr1], by simp [Ty.substTV, rtOf1, hr2],
        by simp [Ty.substTV, rtOfP, hr3]⟩
  | _, .dyn _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, .ref _ _ a, ρ, h => by
      obtain ⟨ha1, ha2, ha3⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨rfl, by simp [Ty.substTV, rtOf1, ha2], by simp [Ty.substTV, rtOfP, ha2]⟩
  | _, .contP _ _ _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, .contD _ _ _ _ _, _, _ => ⟨rfl, rfl, rfl⟩

/-- **The one-step unfolding of a `μ`-body that does not use its own type variable erases to the
    body itself.**  This is the side condition that makes the iso-recursive `roll`/`unroll` pair
    bridgeable into the machine's equi-recursive `.mu` runtime type. -/
theorem rtOfP_instTV_eq {tv d : Nat} (σ : Fin d → Nat) {A : Ty (tv + 1) d}
    (h : Ty.occTV 0 A = false) (X : Ty tv d) : rtOfP σ (A.instTV X) = rtOfP σ A := by
  have := (erases_substTV_of_occ σ A (Fin.cases X (fun j => Ty.var j)) ?_).2.2
  · exact this
  intro i hi
  cases i using Fin.cases with
  | zero =>
      simp only [Fin.val_zero] at hi
      rw [h] at hi
      exact absurd hi (by simp)
  | succ j => exact ⟨rfl, rfl, rfl⟩

/-- On a plain type the prompt translation coincides with the prompt-erasing `rtOf1`. -/
theorem rtOfP_eq_rtOf1_of_plain {tv d : Nat} (σ : Fin d → Nat) :
    (a : Ty tv d) → TyPlain a = true → rtOfP σ a = rtOf1 a
  | .var _, _ => rfl
  | .unit, _ => rfl
  | .bot, _ => rfl
  | .prod a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ a h1, rtOfP_eq_rtOf1_of_plain σ b h2]
  | .sum a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ a h1, rtOfP_eq_rtOf1_of_plain σ b h2]
  | .mu body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ body h]
  | .arrow _ _ a b, _ => rfl
  | .forallTy _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ body h]
  | .forallReg _ _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ body h]
  | .forallMod _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ body h]
  | .forallSig _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ body h]
  | .algPass _ _ _ _, _ => rfl
  | .algAct _ _ _ ret _, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_plain σ ret h]
  | .dyn _ _, h => by simp [TyPlain] at h
  | .ref _ _ _, h => by simp [TyPlain] at h
  | .contP _ _ _ _, h => by simp [TyPlain] at h
  | .contD _ _ _ _ _, h => by simp [TyPlain] at h

/-- A prompt-free type translates exactly as under the prompt-erasing translation `rtOf1`.  This
    is the fact that makes `get`/`replace` and `refNew` go through: their runtime rules expose
    (or require) the payload type of a reference. -/
theorem rtOfP_eq_rtOf1_of_noPrompt {tv d : Nat} (σ : Fin d → Nat) :
    (a : Ty tv d) → noPromptB a = true → rtOfP σ a = rtOf1 a
  | .var _, _ => rfl
  | .unit, _ => rfl
  | .bot, _ => rfl
  | .prod a b, h => by
      simp only [noPromptB, Bool.and_eq_true] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ a h.1,
        rtOfP_eq_rtOf1_of_noPrompt σ b h.2]
  | .sum a b, h => by
      simp only [noPromptB, Bool.and_eq_true] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ a h.1,
        rtOfP_eq_rtOf1_of_noPrompt σ b h.2]
  | .mu body, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ body h]
  | .arrow _ _ a b, _ => rfl
  | .forallTy _ body, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ body h]
  | .forallReg _ _ _ body, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ body h]
  | .forallMod _ _ body, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ body h]
  | .forallSig _ body, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ body h]
  | .algPass _ _ _ _, _ => rfl
  | .algAct _ _ _ ret _, h => by
      simp only [noPromptB] at h
      simp [rtOfP, rtOf1, rtOfP_eq_rtOf1_of_noPrompt σ ret h]
  | .dyn _ _, _ => rfl
  | .ref _ _ _, _ => rfl
  | .contP _ _ _ _, h => by simp [noPromptB] at h
  | .contD _ _ _ _ _, _ => rfl

/-- Prompt-freeness is preserved by region lifting. -/
theorem noPromptB_shiftR {tv d : Nat} :
    (a : Ty tv d) → noPromptB a.shiftR = noPromptB a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR a, noPromptB_shiftR b]
  | .sum a b => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR a, noPromptB_shiftR b]
  | .mu body => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR body]
  | .arrow _ _ a b => by
      simp [Ty.shiftR, noPromptB, noPromptB_shiftR a, noPromptB_shiftR b]
  | .forallTy _ body => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR body]
  | .forallReg _ _ _ body => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR body]
  | .forallMod _ _ body => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR body]
  | .forallSig _ body => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR body]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR ret]
  | .dyn _ ret => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR ret]
  | .ref _ _ a => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR a]
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ ret => by simp [Ty.shiftR, noPromptB, noPromptB_shiftR ret]

set_option linter.unusedSimpArgs false in
/-- Prompt-freeness is preserved by region strengthening. -/
theorem noPromptB_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → noPromptB b = noPromptB a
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
              simp [noPromptB, noPromptB_strengthen h1, noPromptB_strengthen h2]
  | _, _, .sum a1 a2, _, h => by
      cases h1 : a1.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some a1' =>
          cases h2 : a2.strengthen with
          | none => simp [Ty.strengthen, h1, h2] at h
          | some a2' =>
              simp [Ty.strengthen, h1, h2] at h
              subst h
              simp [noPromptB, noPromptB_strengthen h1, noPromptB_strengthen h2]
  | _, _, .mu body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [noPromptB, noPromptB_strengthen h1]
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
                  simp [noPromptB, noPromptB_strengthen h1, noPromptB_strengthen h2]
  | _, _, .forallTy _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .forallReg r m bd body, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases hb : bd.strengthen with
          | none => simp [Ty.strengthen, hr, hb] at h
          | some bd' =>
              cases h1 : body.strengthen with
              | none => simp [Ty.strengthen, hr, hb, h1] at h
              | some body' =>
                  simp [Ty.strengthen, hr, hb, h1] at h
                  subst h
                  simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .forallMod _ _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .forallSig _ body, _, h => by
      cases h1 : body.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some body' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .algPass r m s aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          rfl
  | _, _, .algAct r m g ret aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .dyn _ ret, _, h => by
      cases h1 : ret.strengthen with
      | none => simp [Ty.strengthen, h1] at h
      | some ret' =>
          simp [Ty.strengthen, h1] at h
          subst h
          simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .ref r m a1, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : a1.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some a1' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [noPromptB, noPromptB_strengthen h1]
  | _, _, .contP r m g q, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          rfl
  | _, _, .contD r m g q ret, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [noPromptB, noPromptB_strengthen h1]

/-! ## 2. The prompt-parameterized context translation -/

end Proofs

/-- The side condition attached to reference payloads: a `.ref _ _ a` whose payload `a` mentions
    no prompt (so that `.ref 0 (rtOf1 a)` is well formed at the interior bound `1`). -/
abbrev NoPromptRef {tv d : Nat} (a : Ty tv d) : Prop := noPromptB a = true

theorem noPromptRef_iff {tv d : Nat} (a : Ty tv d) : NoPromptRef a ↔ noPromptB a = true :=
  Iff.rfl

/-- Translate a source context at the prompt environment `σ`. -/
def rtCtxP {tv d n : Nat} (σ : Fin d → Nat) : Ctx tv d n → RCtx n
  | .empty => RCtx.empty
  | .extend b Γ => RCtx.extend (rtOfP σ b.ty) (rtCtxP σ Γ)

namespace Proofs

/-- Context translation commutes with pushing a binding. -/
theorem rtCtxP_extend {tv d n : Nat} (σ : Fin d → Nat) (b : Binding tv d) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend b Γ) = RCtx.extend (rtOfP σ b.ty) (rtCtxP σ Γ) := rfl

/-- Pointwise description of the prompt-parameterized context translation. -/
theorem rtCtxP_get {tv d n : Nat} : (σ : Fin d → Nat) → (Γ : Ctx tv d n) → (x : Fin n) →
    rtCtxP σ Γ x = some (rtOfP σ (Γ.get x).ty)
  | _, .empty, x => Fin.elim0 x
  | σ, .extend b Γ, x => by
      cases x using Fin.cases with
      | zero => rfl
      | succ k => simp only [rtCtxP, RCtx.extend]; exact rtCtxP_get σ Γ k

/-- Context translation commutes with lexical region lifting. -/
theorem rtCtxP_shiftR {tv d n : Nat} (σ : Fin (d + 1) → Nat) :
    (Γ : Ctx tv d n) → rtCtxP σ (Γ.shiftR) = rtCtxP (fun i => σ i.succ) Γ
  | .empty => rfl
  | .extend b Γ => by
      simp only [Ctx.shiftR, rtCtxP, rtOfP_shiftR σ b.ty, rtCtxP_shiftR σ Γ]

/-- Context translation commutes with `end-reg` cutting (cutting never rewrites the type). -/
theorem rtCtxP_cut {tv d n : Nat} (σ : Fin d → Nat) : (k : Fin d) → (Γ : Ctx tv d n) →
    rtCtxP σ (Ctx.cut k Γ) = rtCtxP σ Γ
  | _, .empty => rfl
  | k, .extend b Γ => by
      simp only [Ctx.cut, rtCtxP]
      rw [rtCtxP_cut σ k Γ]
      split <;> rfl

/-- On a plain type the prompt translation coincides with the bound-`0` translation. -/
theorem rtOfP_eq_rtOf_of_plain {tv d : Nat} (σ : Fin d → Nat) (a : Ty tv d)
    (h : TyPlain a = true) : rtOfP σ a = rtOf a := by
  rw [rtOfP_eq_rtOf1_of_plain σ a h, rtOf1_eq_rtOf_of_plain a h]

/-- On a plain context the prompt-parameterized translation is the bound-`1` translation. -/
theorem rtCtxP_eq_rtCtx1_of_plain {tv d n : Nat} (σ : Fin d → Nat) :
    (Γ : Ctx tv d n) → CtxPlain Γ → rtCtxP σ Γ = rtCtx1 Γ
  | .empty, _ => rfl
  | .extend b Γ, h => by
      have hb : TyPlain b.ty = true := h 0
      have hΓ : CtxPlain Γ := fun x => h x.succ
      simp only [rtCtxP, rtCtx1, rtOfP_eq_rtOf1_of_plain σ b.ty hb,
        rtCtxP_eq_rtCtx1_of_plain σ Γ hΓ]

theorem rtCtxP_empty {tv : Nat} :
    rtCtxP (σ := fun i => Fin.elim0 i) (Ctx.empty (tv := tv) (d := 0)) = RCtx.empty := by
  funext x
  exact Fin.elim0 x

end Proofs

/-! ## 3. The unified fragment

`BridgeFrag` is a usage-free typing fragment for the unified bridge: one constructor per source
rule the bridge accepts, plus exactly the side conditions the translation needs.  Being
usage-free (and independent of the `Typing` derivation) keeps the fragment a *structural*
object: the witness of `Proofs.Witnesses` §4 is built bottom-up, while its Layer 2 `Typing`
derivation — including every usage side condition — is constructed separately.

The genuinely type-dependent side conditions are

* the prompt-freeness requirements `noPromptB a` on the payload of a reference (`tNew`, `tGet`,
  `tReplace`): `RTy.wfB` requires the payload of `.ref 0 ·` to be well formed at the interior
  bound `1`, which no rendered prompt satisfies;
* `CtxPlain`/`noRef` on a closure body and `TyPlain` on an arrow's domain and codomain
  (`lam`/`app`), whose erasure is re-typed at bound `0`;
* `Ty.muFlat` for the iso-recursive `roll`/`unroll`;
* the two obligation-flow clauses of `CoverAll` for `case`.
-/

inductive BridgeFrag : {tv : Nat} → {d n : Nat} → Ctx tv d n → {s : TermSort} →
    Term s tv d n → Ty tv d → Prop where
  | var {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} (x : Fin n) :
      BridgeFrag Γ (.var x) (Γ.get x).ty
  | unit {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} :
      BridgeFrag Γ (.unit : Term .val tv d n) .unit
  | pair {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {a b : Ty tv d} :
      BridgeFrag Γ v1 a → BridgeFrag Γ v2 b → BridgeFrag Γ (.pair v1 v2) (.prod a b)
  | inl {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d} :
      BridgeFrag Γ v a → BridgeFrag Γ (.inl v) (.sum a b)
  | inr {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d} :
      BridgeFrag Γ v b → BridgeFrag Γ (.inr v) (.sum a b)
  /-- The passive algebra token. -/
  | algPass {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId}
      {aid : AlgId} : BridgeFrag Γ (.algPass r m sig aid) (.algPass r m sig aid)
  /-- The active algebra token. -/
  | algAct {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality}
      {g : ProtoId} {ret : Ty tv d} {aid : AlgId} :
      BridgeFrag Γ (.algAct r m g ret aid) (.algAct r m g ret aid)
  | val {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d} :
      BridgeFrag Γ v a → BridgeFrag Γ (.val v) a
  | letIn {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {e1 : Expr tv d n}
      {e2 : Expr tv (d + 1) (n + 1)} {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {m : Modality} :
      BridgeFrag Γ e1 a → BridgeFrag (Ctx.extend ⟨a.shiftR, m, []⟩ Γ.shiftR) e2 bBody →
      bBody.strengthen = some b → BridgeFrag Γ (.letIn e1 e2) b
  | split {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {e : Expr tv d (n + 2)}
      {a1 a2 b : Ty tv d} {m1 m2 : Modality} :
      BridgeFrag Γ v (.prod a1 a2) →
      BridgeFrag (Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ)) e b →
      BridgeFrag Γ (.split v e) b
  | absurd {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d} :
      BridgeFrag Γ v .bot → BridgeFrag Γ (.absurd v) a
  | endReg {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {k : Fin d} {e : Expr tv d n}
      {b : Ty tv d} : BridgeFrag (Ctx.cut k Γ) e b → BridgeFrag Γ (.endReg k e) b
  /-- Mutable-reference allocation.  The payload is stored behind `.ref 0 ·`, which requires it
      to be prompt-free (`hno`). -/
  | new {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v : Val tv d n} {a : Ty tv d} :
      BridgeFrag Γ v a → noPromptB a = true → BridgeFrag Γ (.refNew r v) (.ref r Modality.aff a)
  /-- Reading through a reference exposes the payload type, so it must be prompt-free. -/
  | get {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {mRef : Modality}
      {v : Val tv d n} {a : Ty tv d} :
      BridgeFrag Γ v (.ref r mRef a) → noPromptB a = true → BridgeFrag Γ (.get v) a
  /-- Writing through a reference exposes the payload type on both sides. -/
  | replace {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v1 v2 : Val tv d n}
      {a : Ty tv d} :
      BridgeFrag Γ v1 (.ref r Modality.aff a) → BridgeFrag Γ v2 a → noPromptB a = true →
      BridgeFrag Γ (.replace v1 v2) a
  | reborrow {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r r' : Reg d} {m m' : Modality}
      {v : Val tv d n} {a : Ty tv d} :
      BridgeFrag Γ v (.ref r m a) → BridgeFrag Γ (.reborrow r' m' v) (.ref r' m' a)
  | toDyn {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId}
      {aid : AlgId} {v : Val tv d n} {bRet : Ty tv d} :
      BridgeFrag Γ v (.ref r m (.algPass r m sig aid)) →
      BridgeFrag Γ (.toDyn sig v) (.ref r m (.dyn sig bRet))
  | withAlgPass {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {sig : SigId} {aid : AlgId} {vAlg : Val tv d n} {e : Expr tv d (n + 1)}
      {bRet : Ty tv d} :
      BridgeFrag Γ vAlg (.algPass rAlg m0 sig aid) →
      BridgeFrag (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ) e bRet →
      BridgeFrag Γ (.withAlgPass r vAlg e) bRet
  /-- **Active algebra scoping.**  The body is typed under the prompt binder
      `.contP (.local 0) …`, which the translation renders as the runtime prompt the machine
      allocates; `rtOfP_shiftR`/`rtCtxP_promptBinder` transport the body's typing to the
      extended environment `Fin.cases p σ`. -/
  | withAlgAct {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {g : ProtoId} {q : StateId} {aid : AlgId} {vAlg : Val tv d n}
      {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d} :
      BridgeFrag Γ vAlg (.algAct rAlg m0 g bRet aid) →
      BridgeFrag (Ctx.extend ⟨.contP (.local 0) m0 g q, m0, []⟩ Γ.shiftR) e bBody →
      bBody.strengthen = some bRet → BridgeFrag Γ (.withAlgAct r vAlg e) bRet
  /-- **Closures.**  A source closure erases to a *bound-`0`* closure, so its body must live in
      the reference- and prompt-free fragment (`noRef`), which is typed at bound `0` with the
      prompt-erasing context translation; `CtxPlain` makes the two translations of the ambient
      context agree (`rtCtxP_eq_rtCtx1_of_plain`). -/
  | lam {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality}
      {a b : Ty tv d} {e : Expr tv d (n + 1)} {Ω : Usage d (n + 1)}
      {hbody : Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ) e b Ω}
      (hplain : Proofs.CtxPlain Γ) (hnoref : noRef e = true)
      (hcov : ∀ S : Store, Proofs.CoverAll S (erase e))
      (hcont : ∀ k : ContId, Proofs.contOcc k (erase e) = 0) :
      BridgeFrag Γ (.lam r m a e) (.arrow r m a b)
  /-- **Application.**  `rApp` types the argument at the arrow's erased domain, so the domain and
      codomain must be *plain* for the prompt translation to coincide with the arrow's erasure. -/
  | app {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {r : Reg d}
      {m : Modality} {a b : Ty tv d} :
      BridgeFrag Γ v1 (.arrow r m a b) → BridgeFrag Γ v2 a →
      Proofs.TyPlain a = true → Proofs.TyPlain b = true → BridgeFrag Γ (.app v1 v2) b
  /-- **Branching.**  `rCase` needs only `l0` binder checks, which every translated type
      satisfies.  The assignment-free branch cover is *not* generated structurally, so the two
      obligation-flow conditions of `CoverAll`'s `case` clause are carried by the rule (exactly
      the conditions `Proofs.MainSoundness.CoverAll` asks for). -/
  | case {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {e1 e2 : Expr tv d (n + 1)}
      {a1 a2 b : Ty tv d} {m1 m2 : Modality} :
      BridgeFrag Γ v (.sum a1 a2) → BridgeFrag (Ctx.extend ⟨a1, m1, []⟩ Γ) e1 b →
      BridgeFrag (Ctx.extend ⟨a2, m2, []⟩ Γ) e2 b →
      (∀ (S' : Store) (σ' : Fin n → List Loc) (l : Loc),
        l ∈ Proofs.termObligsσ S' (Proofs.liftOblig σ') (erase e1) →
          l ∈ Proofs.termObligsσ S' σ' (erase v) ++ Proofs.termObligsσ S' (Proofs.liftOblig σ') (erase e2)) →
      (∀ (S' : Store) (σ' : Fin n → List Loc) (l : Loc),
        l ∈ Proofs.termObligsσ S' (Proofs.liftOblig σ') (erase e2) →
          l ∈ Proofs.termObligsσ S' σ' (erase v) ++ Proofs.termObligsσ S' (Proofs.liftOblig σ') (erase e1)) →
      BridgeFrag Γ (.case v e1 e2) b
  /-- **Isomorphic recursion introduction** (`vRoll`).  Bridgeable only for a `μ`-body that does
      not mention its own type variable (`Ty.muFlat`), so that the one-step unfolding erases to
      the body itself (`rtOfP_instTV_eq`) and `rRoll` applies. -/
  | roll {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v : Val tv d n}
      {body : Ty (tv + 1) d} :
      BridgeFrag Γ v (body.instTV (.mu body)) → Ty.muFlat body = true →
      BridgeFrag Γ (.roll v) (.mu body)
  /-- **Isomorphic recursion elimination** (`tUnroll`), under the same non-recursiveness
      side condition. -/
  | unroll {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {body : Ty (tv + 1) d}
      {e : Expr tv d (n + 1)} {b : Ty tv d} {m : Modality} :
      BridgeFrag Γ v (.mu body) → BridgeFrag (Ctx.extend ⟨body.instTV (.mu body), m, []⟩ Γ) e b →
      Ty.muFlat body = true → BridgeFrag Γ (.unroll v e) b

namespace Proofs

/-! ## 4. Environment and context transport lemmas for the bridge -/

/-- Extending the prompt environment with a fresh entry respects the bound. -/
theorem envBound_cases {d : Nat} {σ : Fin d → Nat} {bound k : Nat} (hk : k < bound)
    (henv : EnvBound σ bound) : EnvBound (Fin.cases k σ) bound := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hk
  | succ j => simpa using henv j

/-- The `let`-extended source context translates at the extended environment. -/
theorem rtCtxP_let {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (k : Nat) (m : Modality)
    (a : Ty tv d) (Γ : Ctx tv d n) :
    rtCtxP (Fin.cases k σ) (Ctx.extend ⟨a.shiftR, m, []⟩ Γ.shiftR)
      = RCtx.extend (rtOfP σ a) (rtCtxP σ Γ) := by
  simp only [rtCtxP_extend, rtCtxP_shiftR, rtOfP_shiftR, finCases_succ_fun]

/-- The prompt binder of an active algebra scope translates to `.contP p`. -/
theorem rtCtxP_promptBinder {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (p : Nat)
    (m0 : Modality) (g : ProtoId) (q : StateId) (Γ : Ctx tv d n) :
    rtCtxP (Fin.cases p σ) (Ctx.extend ⟨.contP (.local 0) m0 g q, m0, []⟩ Γ.shiftR)
      = RCtx.extend (.contP p) (rtCtxP σ Γ) := by
  simp only [rtCtxP_extend, rtCtxP_shiftR, rtOfP, promptOf, finCases_succ_fun, Fin.cases_zero]

/-- The `split`-extended source context translates componentwise. -/
theorem rtCtxP_split {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (a1 a2 : Ty tv d)
    (m1 m2 : Modality) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ))
      = RCtx.extend (rtOfP σ a2) (RCtx.extend (rtOfP σ a1) (rtCtxP σ Γ)) := by
  simp only [rtCtxP_extend]

/-- The `withAlgPass`-extended source context translates componentwise. -/
theorem rtCtxP_algPass {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (rAlg : Reg d)
    (m0 : Modality) (sig : SigId) (aid : AlgId) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ)
      = RCtx.extend (.algPass .unit) (rtCtxP σ Γ) := by
  simp only [rtCtxP_extend, rtOfP]

/-- The `unroll`-extended source context translates componentwise. -/
theorem rtCtxP_unroll {tv : Nat} {d n : Nat} {Δ : TyEnv tv} (σ : Fin d → Nat)
    (a : Ty tv d) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend ⟨a, tyMod Δ a, []⟩ Γ)
      = RCtx.extend (rtOfP σ a) (rtCtxP σ Γ) := by
  simp only [rtCtxP_extend]

/-- The initial store typing of a prompt scope: the appended empty region keeps region `0`
    active. -/
theorem storeTy_append_active_zero {ST' : StoreTy} {tys : List RTy}
    (h : ST'[0]? = some (.active tys)) :
    (ST' ++ [RegTy.active ([] : List RTy)])[0]? = some (.active tys) := by
  cases ST' with
  | nil => simp at h
  | cons x xs => simpa using h

/-- Cell-level agreement below the bound preserves an active region `0`. -/
theorem exists_active_zero_of_cellsLe {ST ST' : StoreTy} {bound : Nat}
    (hb : 0 < bound) (hle : STCellsLeBelow bound ST ST') {tys : List RTy}
    (h0 : ST[0]? = some (.active tys)) : ∃ tys', ST'[0]? = some (.active tys') := by
  have h := hle 0 hb
  rw [h0] at h
  cases h' : ST'[0]? with
  | none => simp [CellListLe, h'] at h
  | some e =>
      cases e with
      | active tys' => exact ⟨tys', rfl⟩
      | freed => simp [CellListLe, h'] at h

end Proofs

namespace Proofs

/-! ## 5. The bridge: the fragment erases to runtime typings at any prompt environment -/

/-- **The prompt-parameterized erasure bridge.**  A term typed in `BridgeFrag` erases to
    a runtime typing at type `rtOfP σ a`, in the runtime context `rtCtxP σ Γ`, at *every* bound
    `≥ 1` and every environment `σ` mapping below the bound.

    The prompt scope is the only non-structural case: for the machine-allocated prompt `p` the
    environment is extended to `Fin.cases p σ`, the binder type `.contP (.local 0)` becomes
    `.contP p`, and the stack-discipline premise `STCellsLeBelow bound ST ST'` of `rWithAlgAct`
    keeps region `0` — the single address space every source reference erases to — active. -/
theorem bridge_erase_rtping {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat),
      1 ≤ bound → EnvBound σ bound →
      (∃ tys, ST[0]? = some (.active tys)) →
      RTyping ST bound (rtCtxP σ Γ) (erase t) (rtOfP σ a) := by
  induction hp with
  | var x =>
      intro ST bound σ hb henv _
      exact .rVar (rtCtxP_get σ _ x) (rtOfP_wf hb henv _)
  | unit =>
      intro ST bound σ _ _ _
      exact .rUnit
  | pair _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      exact .rPair (ih1 ST bound σ hb henv hST) (ih2 ST bound σ hb henv hST)
  | inl _ ih =>
      intro ST bound σ hb henv hST
      exact .rInl (ih ST bound σ hb henv hST) (rtOfP_wf hb henv _)
  | inr _ ih =>
      intro ST bound σ hb henv hST
      exact .rInr (ih ST bound σ hb henv hST) (rtOfP_wf hb henv _)
  | algPass =>
      intro ST bound σ _ _ _
      exact .rAlgPass (by rfl)
  | algAct =>
      intro ST bound σ hb henv _
      exact .rAlgAct (rtOfP_wf hb henv _)
  | val _ ih =>
      intro ST bound σ hb henv hST
      exact .rVal (ih ST bound σ hb henv hST)
  | letIn _ _ hs ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound (Fin.cases 0 σ) hb (envBound_cases (by omega) henv) hST
      rw [rtCtxP_let σ 0 _ _ _] at h2
      rw [← rtOfP_strengthen (σ := σ) (k := 0) hs] at h2
      exact .rLetReg (ih1 ST bound σ hb henv hST) (rtOfP_wf hb henv _) (rtOfP_wf hb henv _)
        h2 (Or.inl (rtOfP_l0 σ _))
  | split _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_split σ _ _ _ _ _] at h2
      exact .rSplit (ih1 ST bound σ hb henv hST) h2
        ⟨Or.inl (rtOfP_l0 σ _), Or.inl (rtOfP_l0 σ _)⟩
  | absurd _ ih =>
      intro ST bound σ hb henv hST
      exact .rAbsurd (ih ST bound σ hb henv hST) (rtOfP_wf hb henv _)
  | endReg _ ih =>
      intro ST bound σ hb henv hST
      have h' := ih ST bound σ hb henv hST
      rw [rtCtxP_cut σ _ _] at h'
      exact h'
  | new _ hno ih =>
      intro ST bound σ hb henv hST
      obtain ⟨tys, hty⟩ := hST
      refine .rRefNew (by omega) hty (rtOf1_l0 _) (rtOf1_wfB_one _) ?_
      rw [← rtOfP_eq_rtOf1_of_noPrompt σ _ hno]
      exact ih ST bound σ hb henv ⟨tys, hty⟩
  | get _ hno ih =>
      intro ST bound σ hb henv hST
      have hv := ih ST bound σ hb henv hST
      have hg := RTyping.rGet hv
      rwa [rtOfP_eq_rtOf1_of_noPrompt σ _ hno]
  | replace _ _ hno ih1 ih2 =>
      intro ST bound σ hb henv hST
      refine .rReplace (r := 0) ?_ (ih2 ST bound σ hb henv hST)
      rw [rtOfP_eq_rtOf1_of_noPrompt σ _ hno]
      exact ih1 ST bound σ hb henv hST
  | reborrow _ ih =>
      intro ST bound σ hb henv hST
      exact .rVal (ih ST bound σ hb henv hST)
  | toDyn _ ih =>
      intro ST bound σ hb henv hST
      exact .rVal (ih ST bound σ hb henv hST)
  | withAlgPass _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_algPass σ _ _ _ _ _] at h2
      exact .rWithAlgPass (ih1 ST bound σ hb henv hST) h2 (Or.inl rfl)
  | withAlgAct _ _ hs ih1 ih2 =>
      intro ST bound σ hb henv hST
      have hv := ih1 ST bound σ hb henv hST
      refine .rWithAlgAct (by omega) hv (rtOfP_wf hb henv _) ?_ (Or.inl rfl)
      intro ST' p hp_le _ hagree
      obtain ⟨tys, hty⟩ := hST
      obtain ⟨tys', hty'⟩ := exists_active_zero_of_cellsLe (by omega) hagree hty
      have happ : (ST' ++ [RegTy.active ([] : List RTy)])[0]? = some (.active tys') :=
        storeTy_append_active_zero hty'
      have hbody := ih2 (ST' ++ [RegTy.active []]) (p + 1) (Fin.cases p σ) (by omega)
        (envBound_cases (by omega) (fun i => by have hi := henv i; omega)) ⟨tys', happ⟩
      rw [rtCtxP_promptBinder σ p _ _ _ _] at hbody
      rw [← rtOfP_strengthen (σ := σ) (k := p) hs] at hbody
      exact hbody
  | lam hplain hnoref _ _ =>
      intro ST bound σ hb henv hST
      refine .rLam (Nat.zero_le bound) (rtOf_wf_zero _) (rtOf_wf_zero _) ?_ (Or.inl (rtOf_l0 _))
      have hty := typing_erase_rtping_any (by assumption) hnoref ST
      rw [rtCtx_extend, ← rtCtx1_filterWf_eq hplain, ← rtCtxP_eq_rtCtx1_of_plain σ _ hplain]
        at hty
      exact hty
  | app _ _ hplainA hplainB ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h1 := ih1 ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtOfP_eq_rtOf_of_plain σ _ hplainA] at h2
      rw [rtOfP_eq_rtOf_of_plain σ _ hplainB]
      exact .rApp h1 h2
  | case _ _ _ _ _ ih1 ih2 ih3 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_extend] at h2
      have h3 := ih3 ST bound σ hb henv hST
      rw [rtCtxP_extend] at h3
      exact .rCase (ih1 ST bound σ hb henv hST) h2 h3 (Or.inl (rtOfP_l0 σ _))
        (Or.inl (rtOfP_l0 σ _))
  | roll _ hflat ih =>
      intro ST bound σ hb henv hST
      have hocc := by simpa [Ty.muFlat] using hflat
      have hv := ih ST bound σ hb henv hST
      rw [rtOfP_instTV_eq σ hocc _] at hv
      exact .rRoll hv
  | unroll _ _ hflat ih1 ih2 =>
      intro ST bound σ hb henv hST
      have hocc := by simpa [Ty.muFlat] using hflat
      have hv := ih1 ST bound σ hb henv hST
      have he := ih2 ST bound σ hb henv hST
      rw [rtCtxP_extend, rtOfP_instTV_eq σ hocc _] at he
      exact .rUnroll hv (rtOfP_wf hb henv _) he (Or.inl (rtOfP_l0 σ _))

/-! ## 6. The fragment's erasure is cover-complete and handle-free

`ConfigTypingLinCov` asks for the assignment-free branch cover `CoverAll` and the exact
continuation accounting.  `BridgeFrag` has no `case`, so `CoverAll` is structural, and the source
calculus has no continuation-handle value, so no handle ever occurs in the erasure. -/

/-- Every term of the fragment erases to a term satisfying the assignment-free branch
    cover, in *every* store. -/
theorem bridge_coverAll {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ S : Store, CoverAll S (erase t) := by
  induction hp with
  | var x => intro S; exact trivial
  | unit => intro S; exact trivial
  | pair _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | inl _ ih => intro S; exact ih S
  | inr _ ih => intro S; exact ih S
  | algPass => intro S; exact trivial
  | algAct => intro S; exact trivial
  | val _ ih => intro S; exact ih S
  | letIn _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | split _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | absurd _ ih => intro S; exact ih S
  | endReg _ ih => intro S; exact ih S
  | new _ _ ih => intro S; exact ih S
  | get _ _ ih => intro S; exact ih S
  | replace _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | reborrow _ ih => intro S; exact ih S
  | toDyn _ ih => intro S; exact ih S
  | withAlgPass _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | withAlgAct _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | lam _ _ hcov _ => intro S; exact hcov S
  | app _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | case _ _ _ hcov1 hcov2 ih1 ih2 ih3 =>
      intro S; exact ⟨ih1 S, ih2 S, ih3 S, hcov1, hcov2⟩
  | roll _ _ ih => intro S; exact ih S
  | unroll _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩

/-- Every term of the fragment erases to a term that mentions no continuation handle. -/
theorem bridge_contOcc {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ k : ContId, contOcc k (erase t) = 0 := by
  induction hp with
  | var x => intro k; rfl
  | unit => intro k; rfl
  | pair _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | inl _ ih => intro k; exact ih k
  | inr _ ih => intro k; exact ih k
  | algPass => intro k; rfl
  | algAct => intro k; rfl
  | val _ ih => intro k; exact ih k
  | letIn _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | split _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | absurd _ ih => intro k; exact ih k
  | endReg _ ih => intro k; exact ih k
  | new _ _ ih => intro k; exact ih k
  | get _ _ ih => intro k; exact ih k
  | replace _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | reborrow _ ih => intro k; exact ih k
  | toDyn _ ih => intro k; exact ih k
  | withAlgPass _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | withAlgAct _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | lam _ _ _ hcont => intro k; exact hcont k
  | app _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | case _ _ _ _ _ ih1 ih2 ih3 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, ih3 k, Nat.add_zero]
  | roll _ _ ih => intro k; exact ih k
  | unroll _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]

/-! ## 7. End-to-end type safety at the single-root configuration -/

/-- **The initial configuration of a fragment program is covered-typable**, at `bound = 1`,
    `ST = [.active []]`, `S = [.active []]` and the empty prompt environment. -/
theorem bridge_init_typed {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ConfigTypingLinCov (.running (erase e) [] srcS [])
      (rtOfP (fun i => Fin.elim0 i) a) := by
  have hrt : RTyping srcST 1 RCtx.empty (erase e) (rtOfP (fun i => Fin.elim0 i) a) := by
    have hb := bridge_erase_rtping hp srcST 1 (fun i => Fin.elim0 i)
      (by omega) (fun i => Fin.elim0 i) ⟨[], rfl⟩
    rwa [rtCtxP_empty] at hb
  have hobl : LinAccounting srcS
      (exprObligs srcS (erase e) ++ stackObligs srcS ([] : List Frame)) := by
    rw [exprObligs_nil_of_emptyCells srcS_emptyCells,
      stackObligs_nil_of_emptyCells srcS_emptyCells, List.nil_append]
    exact src_accounting
  refine ConfigTypingLinCov.mk (ST := srcST) (bound := 1) (a := rtOfP (fun i => Fin.elim0 i) a)
    (b := rtOfP (fun i => Fin.elim0 i) a) (by simp [srcST]) src_activeBelow src_storeOk
    src_storeLin src_storeUnlocked hrt .sNil hobl ?_ trivial src_storeCover ?_
  · exact bridge_coverAll hp srcS
  · refine ContAccounting.mk (fun k => ?_)
    have hz : contOcc k (erase e) = 0 := bridge_contOcc hp k
    simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, hz]

/-- **End-to-end type safety for the unified fragment.**  A closed program typed in `BridgeFrag` —
    active algebra scoping (`withAlgAct`), mutable references and the rest of the fragment —
    never reaches a trapped state from the single-root initial configuration. -/
theorem source_type_safety_no_trap {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧ st'.isTrapped := by
  rintro ⟨st', hstar, htrap⟩
  exact type_safety_no_trap_lin_cov (bridge_init_typed hp) hstar htrap

theorem source_no_dangled {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧ st' = .trapped .dangled := by
  rintro ⟨st', hstar, hEq⟩
  exact source_type_safety_no_trap hp ⟨st', hstar, by rw [hEq]; trivial⟩

theorem source_no_reentered {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧ st' = .trapped .reentered := by
  rintro ⟨st', hstar, hEq⟩
  exact source_type_safety_no_trap hp ⟨st', hstar, by rw [hEq]; trivial⟩

theorem source_no_leaked {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧ st' = .trapped .leaked := by
  rintro ⟨st', hstar, hEq⟩
  exact source_type_safety_no_trap hp ⟨st', hstar, by rw [hEq]; trivial⟩

end Proofs

end Irinquia
