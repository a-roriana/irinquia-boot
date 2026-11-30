import BridgeSpec
import Typing
import Semantics
import Runtime
import Proofs.Soundness
import Proofs.MainSoundness

/-!
# Layer 2 → Layer 1: the single unified erasure bridge (metatheory)

This module is the *only* bridge from the source calculus (`Syntax`/`Typing`) to the runtime
calculus (`Semantics`/`Runtime`).  It replaces the three earlier, largely duplicated bridges
(reference-free, mutable-reference and prompt-parameterized) by one translation and one
fragment.

**The specification lives in `BridgeSpec.lean`** — `rtOf`/`rtCtx`, `rtOf1`/`rtCtx1`,
`rtOfP`/`rtCtxP`/`promptOf`, their side conditions `EnvBound`/`noPromptB`/`NoPromptRef`/
`noRef`/`TyPlain`/`CtxPlain`/`TyGood`/`TyDroppable`/`EraseEq`, the source initial store
`srcST`/`srcS`, and the fragment `BridgeFrag` itself.  This file defines nothing of its own:
only theorems about that specification.

## The translation

`rtOfP σ` is the bridge translation, and it is *faithful to the 2 × 3 modality*: a linear
(`l1`) closure erases to `.arrow (promptOf σ r + 1)`, a linear resource/algorithm handle to
`.linRes (promptOf σ r)`, a linear continuation handle to `.contD`, an affine reference to
`.ref (promptOf σ r) ·`, and an affine closure to `.arrow 0 (rtOf a) (rtOf b)` (its body is
typed by the machine at bound `0`, so its sides are translated by the bound-`0` erasure
`rtOf`).  `rtCtxP σ` translates contexts pointwise.

Because the translation loses nothing about linearity, it also loses nothing about *why* a
type is untypeable at run time: the fragment must certify that its types live in the single
runtime region and that affine closures have plain sides.  That certificate is `TyGood`
(`tyGood_wfB`), the binder side conditions are `TyDroppable` (`BinderOK` by `Or.inl`), the
view rules carry `EraseEq`, and a closure body carries its own bound-`0` runtime typing.
Everything else is structural.

## What is proved

`bridge_erase_rtping` re-types the erasure of every fragment term at *every* store typing,
every bound `≥ 1` and every prompt environment.  `bridge_coverAll`/`bridge_contOcc` show that
such an erasure is branch-covered and mentions no continuation handle, so the configuration
invariant `ConfigTypingLinCov` of `LinearSpec` is satisfied at the single-root initial
configuration (`bridge_init_typed`).  The end-to-end statements are
`source_type_safety_no_trap` and its refinements `source_no_dangled`, `source_no_reentered`,
`source_no_leaked`.
-/

namespace Irinquia.Proofs

/-! ## 1. The bound-`0` erasure

`rtOf` renders every region at `0` (references become `.unit`/`.linRes 0`, prompts `.unit`) but
faithfully keeps linear arrows and handles, so it is *not* region blind in general — only on
the shapes a bound-`0` body can mention.
-/

/-- Region lifting is invisible to the bound-`0` erasure of a *plain* type. -/
theorem rtOf_shiftR : {tv d : Nat} → (a : Ty tv d) → rtOf a.shiftR = rtOf a
  | _, _, .var _ => rfl
  | _, _, .unit => rfl
  | _, _, .bot => rfl
  | _, _, .prod a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .sum a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .mu body => by simp [Ty.shiftR, rtOf, rtOf_shiftR body]
  | _, _, .arrow _ _ a b => by simp [Ty.shiftR, rtOf, rtOf_shiftR a, rtOf_shiftR b]
  | _, _, .forallTy _ body => by simp [Ty.shiftR, rtOf, rtOf_shiftR body]
  | _, _, .forallReg _ _ _ b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .forallMod _ _ b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .forallSig _ b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .algPass _ _ _ _ => rfl
  | _, _, .algAct _ _ _ b _ => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]
  | _, _, .dyn _ _ => rfl
  | _, _, .ref _ _ _ => rfl
  | _, _, .contP _ _ _ _ => rfl
  | _, _, .contD _ _ _ _ b => by simp [Ty.shiftR, rtOf, rtOf_shiftR b]

/-- Type strengthening (`end-reg` / `let` region-`0` exit) is invisible to the bound-`0`
    erasure. -/
theorem rtOf_strengthen : {tv d : Nat} → {a : Ty tv (d + 1)} → {b : Ty tv d} →
    a.strengthen = some b → rtOf b = rtOf a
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
              simp [rtOf, rtOf_strengthen h1]

/-- Type-variable lifting is invisible to the bound-`0` erasure. -/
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
  | .contD _ _ _ _ b => by simp [Ty.shiftTV, rtOf, rtOf_shiftTV b]

/-- Runtime well-formedness is monotone in the bound. -/
theorem wfB_mono : (a : RTy) → {m n : Nat} → a.wfB m = true → m ≤ n → a.wfB n = true
  | .unit, _, _, _, _ => rfl
  | .bot, _, _, _, _ => rfl
  | .prod a b, _, _, h, hle => by
      simp only [RTy.wfB, Bool.and_eq_true] at h ⊢
      exact ⟨wfB_mono a h.1 hle, wfB_mono b h.2 hle⟩
  | .sum a b, _, _, h, hle => by
      simp only [RTy.wfB, Bool.and_eq_true] at h ⊢
      exact ⟨wfB_mono a h.1 hle, wfB_mono b h.2 hle⟩
  | .mu a, _, _, h, hle => by
      simp only [RTy.wfB] at h ⊢
      exact wfB_mono a h hle
  | .arrow r a b, _, _, h, hle => by
      simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨Nat.le_trans h.1.1 hle, h.1.2⟩, h.2⟩
  | .ref r a, _, _, h, hle => by
      simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩
  | .algPass a, _, _, h, hle => by
      simp only [RTy.wfB] at h ⊢
      exact wfB_mono a h hle
  | .algAct bRet, _, _, h, hle => by
      simp only [RTy.wfB] at h ⊢
      exact wfB_mono bRet h hle
  | .contP p, _, _, h, hle => by
      simp only [RTy.wfB, decide_eq_true_eq] at h ⊢
      exact Nat.lt_of_lt_of_le h hle
  | .contD k a, _, _, h, hle => by
      simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨Nat.lt_of_lt_of_le h.1 hle, wfB_mono a h.2 hle⟩
  | .linRes r, _, _, h, hle => by
      simp only [RTy.wfB, decide_eq_true_eq] at h ⊢
      exact Nat.lt_of_lt_of_le h hle

/-! ## 2. Plain types

A *plain* type is one whose bound-`0` erasure is well formed at bound `0` and droppable: no
reference, no prompt, no handle, and no linear closure (whose erasure would be `.arrow 1`).
-/

theorem tyPlain_prod {tv d : Nat} {a b : Ty tv d}
    (h : TyPlain (.prod a b : Ty tv d) = true) : TyPlain a = true ∧ TyPlain b = true := by
  simpa only [TyPlain, Bool.and_eq_true] using h

theorem tyPlain_sum {tv d : Nat} {a b : Ty tv d}
    (h : TyPlain (.sum a b : Ty tv d) = true) : TyPlain a = true ∧ TyPlain b = true := by
  simpa only [TyPlain, Bool.and_eq_true] using h

theorem tyPlain_arrow {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyPlain (.arrow r m a b : Ty tv d) = true) :
    TyPlain a = true ∧ TyPlain b = true := by
  simp only [TyPlain, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Decoding a `Bool` comparison of lower modalities. -/
theorem lower_eq_of_beq {l : Lower} (h : (l == .l0) = true) : l = .l0 := by
  cases l
  · rfl
  · exact (Bool.false_ne_true h).elim

/-- Decoding "at or inside the root region", which forces the root region. -/
theorem reg_top_of_le {d : Nat} {r : Reg d} (h : Reg.le .topReg r = true) : r = .topReg := by
  cases r <;> first | exact (Bool.false_ne_true h).elim | rfl

theorem promptOf_local {d : Nat} (σ : Fin d → Nat) (i : Fin d) :
    promptOf σ (.local i) = σ i := rfl

theorem promptOf_topReg {d : Nat} (σ : Fin d → Nat) : promptOf σ (.topReg : Reg d) = 0 := rfl

/-- A plain arrow is affine (`l0`). -/
theorem tyPlain_arrow_lower {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyPlain (.arrow r m a b) = true) : m.lower = .l0 := by
  simp only [TyPlain, Bool.and_eq_true] at h
  exact lower_eq_of_beq h.1.1

/-- A plain algebra token is affine (`l0`). -/
theorem tyPlain_algPass_lower {tv d : Nat} {r : Reg d} {m : Modality} {sig : SigId}
    {aid : AlgId} (h : TyPlain (.algPass (tv := tv) (d := d) r m sig aid) = true) :
    m.lower = .l0 := by
  simp only [TyPlain] at h
  exact lower_eq_of_beq h

/-- A plain active algebra token is affine (`l0`). -/
theorem tyPlain_algAct_lower {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {ret : Ty tv d} {aid : AlgId} (h : TyPlain (.algAct r m g ret aid) = true) :
    m.lower = .l0 := by
  simp only [TyPlain, Bool.and_eq_true] at h
  exact lower_eq_of_beq h.1

/-- The payload of a plain active algebra token is plain. -/
theorem tyPlain_algAct_ret {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {ret : Ty tv d} {aid : AlgId} (h : TyPlain (.algAct r m g ret aid) = true) :
    TyPlain ret = true := by
  simp only [TyPlain, Bool.and_eq_true] at h
  exact h.2

theorem rtOf_arrow_l0 {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (hm : m.lower = .l0) : rtOf (.arrow r m a b) = .arrow 0 (rtOf a) (rtOf b) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOf_algPass_l0 {tv d : Nat} {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId}
    (hm : m.lower = .l0) :
    rtOf (.algPass (tv := tv) (d := d) r m sig aid) = .algPass (.unit : RTy) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOf_algAct_l0 {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {ret : Ty tv d} {aid : AlgId} (hm : m.lower = .l0) :
    rtOf (.algAct r m g ret aid) = .algAct (rtOf ret) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_algPass_l0 {tv d : Nat} {σ : Fin d → Nat} {r : Reg d} {m : Modality}
    {sig : SigId} {aid : AlgId} (hm : m.lower = .l0) :
    rtOfP σ (.algPass (tv := tv) (d := d) r m sig aid) = .algPass (.unit : RTy) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_algAct_l0 {tv d : Nat} {σ : Fin d → Nat} {r : Reg d} {m : Modality}
    {g : ProtoId} {ret : Ty tv d} {aid : AlgId} (hm : m.lower = .l0) :
    rtOfP σ (.algAct r m g ret aid) = .algAct (rtOfP σ ret) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_arrow_l0 {tv d : Nat} {σ : Fin d → Nat} {r : Reg d} {m : Modality}
    {a b : Ty tv d} (hm : m.lower = .l0) :
    rtOfP σ (.arrow r m a b) = .arrow 0 (rtOf a) (rtOf b) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_contP_l0 {tv d : Nat} {σ : Fin d → Nat} {r : Reg d} {m : Modality}
    {g : ProtoId} {q : StateId} (hm : m.lower = .l0) :
    rtOfP σ (.contP (tv := tv) (d := d) r m g q) = .contP (promptOf σ r) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_ref_l0 {tv d : Nat} {σ : Fin d → Nat} {r : Reg d} {m : Modality}
    {a : Ty tv d} (hm : m.lower = .l0) :
    rtOfP σ (.ref r m a) = .ref (promptOf σ r) (rtOfP σ a) := by
  cases m with
  | mk lo up => subst hm; rfl

theorem rtOfP_ref_top {tv d : Nat} {σ : Fin d → Nat} {m : Modality} {a : Ty tv d}
    (hm : m.lower = .l0) :
    rtOfP σ (.ref (.topReg : Reg d) m a) = .ref 0 (rtOfP σ a) := by
  rw [rtOfP_ref_l0 hm]; rfl

/-- On a plain type the prompt translation coincides with the bound-`0` erasure. -/
theorem tyPlain_rtOfP_eq_rtOf {tv d : Nat} (σ : Fin d → Nat) :
    (a : Ty tv d) → TyPlain a = true → rtOfP σ a = rtOf a
  | .var _, _ => rfl
  | .unit, _ => rfl
  | .bot, _ => rfl
  | .prod a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ a h1, tyPlain_rtOfP_eq_rtOf σ b h2]
  | .sum a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ a h1, tyPlain_rtOfP_eq_rtOf σ b h2]
  | .mu body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ body h]
  | .arrow r m a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_arrow h
      rw [rtOfP_arrow_l0 (tyPlain_arrow_lower h), rtOf_arrow_l0 (tyPlain_arrow_lower h)]
  | .forallTy _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ body h]
  | .forallReg _ _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ body h]
  | .forallMod _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ body h]
  | .forallSig _ body, h => by
      simp only [TyPlain] at h
      simp [rtOfP, rtOf, tyPlain_rtOfP_eq_rtOf σ body h]
  | .algPass _ _ _ _, h => by
      rw [rtOfP_algPass_l0 (tyPlain_algPass_lower h),
        rtOf_algPass_l0 (tyPlain_algPass_lower h)]
  | .algAct _ _ _ ret _, h => by
      rw [rtOfP_algAct_l0 (tyPlain_algAct_lower h),
        rtOf_algAct_l0 (tyPlain_algAct_lower h),
        tyPlain_rtOfP_eq_rtOf σ ret (tyPlain_algAct_ret h)]
  | .dyn _ _, h => by simp [TyPlain] at h
  | .ref _ _ _, h => by simp [TyPlain] at h
  | .contP _ _ _ _, h => by simp [TyPlain] at h
  | .contD _ _ _ _ _, h => by simp [TyPlain] at h

/-- A plain type erases to a runtime type well formed at bound `0`. -/
theorem tyPlain_rtOf_wfB_zero {tv d : Nat} : (a : Ty tv d) → TyPlain a = true →
    (rtOf a).wfB 0 = true
  | .var _, _ => rfl
  | .unit, _ => rfl
  | .bot, _ => rfl
  | .prod a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      simp [rtOf, RTy.wfB, tyPlain_rtOf_wfB_zero a h1, tyPlain_rtOf_wfB_zero b h2]
  | .sum a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      simp [rtOf, RTy.wfB, tyPlain_rtOf_wfB_zero a h1, tyPlain_rtOf_wfB_zero b h2]
  | .mu body, h => by
      simp only [TyPlain] at h
      simp [rtOf, RTy.wfB, tyPlain_rtOf_wfB_zero body h]
  | .arrow _ _ a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_arrow h
      rw [rtOf_arrow_l0 (tyPlain_arrow_lower h)]
      simp [RTy.wfB, tyPlain_rtOf_wfB_zero a h1, tyPlain_rtOf_wfB_zero b h2]
  | .forallTy _ body, h => by
      simp only [TyPlain] at h
      simp [rtOf, tyPlain_rtOf_wfB_zero body h]
  | .forallReg _ _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOf, tyPlain_rtOf_wfB_zero body h]
  | .forallMod _ _ body, h => by
      simp only [TyPlain] at h
      simp [rtOf, tyPlain_rtOf_wfB_zero body h]
  | .forallSig _ body, h => by
      simp only [TyPlain] at h
      simp [rtOf, tyPlain_rtOf_wfB_zero body h]
  | .algPass _ _ _ _, h => by
      rw [rtOf_algPass_l0 (tyPlain_algPass_lower h)]
      rfl
  | .algAct _ _ _ ret _, h => by
      rw [rtOf_algAct_l0 (tyPlain_algAct_lower h)]
      exact tyPlain_rtOf_wfB_zero ret (tyPlain_algAct_ret h)
  | .dyn _ _, h => by simp [TyPlain] at h
  | .ref _ _ _, h => by simp [TyPlain] at h
  | .contP _ _ _ _, h => by simp [TyPlain] at h
  | .contD _ _ _ _ _, h => by simp [TyPlain] at h

/-- A plain type erases to a *droppable* runtime type. -/
theorem tyPlain_rtOf_l0 {tv d : Nat} : (a : Ty tv d) → TyPlain a = true →
    (rtOf a).modality.lower = .l0
  | .var _, _ => rfl
  | .unit, _ => rfl
  | .bot, _ => rfl
  | .prod a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_prod h
      simp [rtOf, RTy.modality, Modality.meet, Lower.add, tyPlain_rtOf_l0 a h1,
        tyPlain_rtOf_l0 b h2]
  | .sum a b, h => by
      obtain ⟨h1, h2⟩ := tyPlain_sum h
      simp [rtOf, RTy.modality, Modality.meet, Lower.add, tyPlain_rtOf_l0 a h1,
        tyPlain_rtOf_l0 b h2]
  | .mu body, h => by
      simp only [TyPlain] at h
      simpa [rtOf, RTy.modality] using tyPlain_rtOf_l0 body h
  | .arrow _ _ _ _, h => by rw [rtOf_arrow_l0 (tyPlain_arrow_lower h)]; rfl
  | .forallTy _ body, h => by
      simp only [TyPlain] at h
      simpa [rtOf] using tyPlain_rtOf_l0 body h
  | .forallReg _ _ _ body, h => by
      simp only [TyPlain] at h
      simpa [rtOf] using tyPlain_rtOf_l0 body h
  | .forallMod _ _ body, h => by
      simp only [TyPlain] at h
      simpa [rtOf] using tyPlain_rtOf_l0 body h
  | .forallSig _ body, h => by
      simp only [TyPlain] at h
      simpa [rtOf] using tyPlain_rtOf_l0 body h
  | .algPass _ _ _ _, h => by
      rw [rtOf_algPass_l0 (tyPlain_algPass_lower h)]
      rfl
  | .algAct _ _ _ _ _, h => by
      rw [rtOf_algAct_l0 (tyPlain_algAct_lower h)]
      rfl
  | .dyn _ _, h => by simp [TyPlain] at h
  | .ref _ _ _, h => by simp [TyPlain] at h
  | .contP _ _ _ _, h => by simp [TyPlain] at h
  | .contD _ _ _ _ _, h => by simp [TyPlain] at h

/-! ## 3. The erasure-well-formedness certificate

`TyGood a` certifies that `rtOfP σ a` is well formed at *every* bound `≥ 1` (and that its
arrow and token sides are plain, hence well formed at bound `0`).  This is the hypothesis the
fragment carries on the types it mentions; `tyGood_wfB` is the only way it is used.
-/

/-- The region of a certified arrow is the root region. -/
theorem tyGood_arrow_top {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyGood (.arrow r m a b) = true) : r = .topReg := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact reg_top_of_le h.1.1.1.1.1

/-- A certified arrow is affine (`l0`). -/
theorem tyGood_arrow_lower {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyGood (.arrow r m a b) = true) : m.lower = .l0 := by
  cases m with
  | mk lo up =>
      cases lo
      · rfl
      · simp only [TyGood, Bool.and_eq_true] at h
        exact (Bool.false_ne_true h.1.1.1.1.2).elim

/-- The sides of a certified arrow are plain. -/
theorem tyGood_arrow_plain {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyGood (.arrow r m a b) = true) : TyPlain a = true ∧ TyPlain b = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- The sides of a certified arrow are certified. -/
theorem tyGood_arrow_good {tv d : Nat} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h : TyGood (.arrow r m a b) = true) : TyGood a = true ∧ TyGood b = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- A certified reference lives in the root region. -/
theorem tyGood_ref_top {tv d : Nat} {r : Reg d} {m : Modality} {a : Ty tv d}
    (h : TyGood (.ref r m a) = true) : r = .topReg := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact reg_top_of_le h.1

/-- The payload of a certified reference is certified. -/
theorem tyGood_ref_payload {tv d : Nat} {r : Reg d} {m : Modality} {a : Ty tv d}
    (h : TyGood (.ref r m a) = true) : TyGood a = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact h.2

/-- A certified algebra token lives in the root region and is affine. -/
theorem tyGood_algPass {tv d : Nat} {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId}
    (h : TyGood (tv := tv) (d := d) (.algPass r m sig aid) = true) :
    r = .topReg ∧ m.lower = .l0 := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact ⟨reg_top_of_le h.1, lower_eq_of_beq h.2⟩

/-- A certified active algebra token lives in the root region, is affine, and its payload is
    certified. -/
theorem tyGood_algAct {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId}
    {ret : Ty tv d} {aid : AlgId} (h : TyGood (.algAct r m g ret aid) = true) :
    r = .topReg ∧ m.lower = .l0 ∧ TyGood ret = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact ⟨reg_top_of_le h.1.1, lower_eq_of_beq h.1.2, h.2⟩

/-- A certified handle lives in the root region and its payload is certified. -/
theorem tyGood_contD {tv d : Nat} {r : Reg d} {m : Modality} {g : ProtoId} {q : StateId}
    {ret : Ty tv d} (h : TyGood (.contD r m g q ret) = true) :
    r = .topReg ∧ TyGood ret = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact ⟨reg_top_of_le h.1, h.2⟩

theorem zero_lt_of_one_le {n : Nat} (h : 1 ≤ n) : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one h

/-- A well-formed affine arrow. -/
theorem rtOfP_arrow_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {a b : Ty tv d} (hm : m.lower = .l0)
    (ha : (rtOf a).wfB 0 = true) (hb : (rtOf b).wfB 0 = true) :
    (rtOfP σ (.arrow r m a b)).wfB bound = true := by
  rw [rtOfP_arrow_l0 hm]
  simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨Nat.zero_le bound, ha⟩, hb⟩

/-- A well-formed certified algebra token. -/
theorem rtOfP_algPass_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {sig : SigId} {aid : AlgId} (hm : m.lower = .l0) :
    (rtOfP σ (.algPass (tv := tv) (d := d) r m sig aid)).wfB bound = true := by
  rw [rtOfP_algPass_l0 hm]
  rfl

/-- A well-formed certified active algebra token. -/
theorem rtOfP_algAct_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {g : ProtoId} {ret : Ty tv d} {aid : AlgId}
    (hm : m.lower = .l0) (hret : (rtOfP σ ret).wfB bound = true) :
    (rtOfP σ (.algAct r m g ret aid)).wfB bound = true := by
  rw [rtOfP_algAct_l0 hm]
  exact hret

/-- A well-formed dynamic reference type. -/
theorem rtOfP_dyn_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {sig : SigId}
    {ret : Ty tv d} (hb : 1 ≤ bound) : (rtOfP σ (.dyn sig ret)).wfB bound = true := by
  simp only [rtOfP, RTy.wfB, decide_eq_true_eq]
  exact zero_lt_of_one_le hb

/-- A well-formed certified reference. -/
theorem rtOfP_ref_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {a : Ty tv d} (hr : promptOf σ r < bound)
    (ha : (rtOfP σ a).wfB (promptOf σ r + 1) = true) :
    (rtOfP σ (.ref r m a)).wfB bound = true := by
  cases m with
  | mk lo up =>
      cases lo
      · show (RTy.ref (promptOf σ r) (rtOfP σ a)).wfB bound = true
        simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hr, ha⟩
      · show (RTy.linRes (promptOf σ r)).wfB bound = true
        simp only [RTy.wfB, decide_eq_true_eq]
        exact hr

/-- A well-formed certified prompt. -/
theorem rtOfP_contP_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {g : ProtoId} {q : StateId} (hr : promptOf σ r < bound) :
    (rtOfP σ (Ty.contP (tv := tv) (d := d) r m g q)).wfB bound = true := by
  cases m with
  | mk lo up =>
      cases lo
      · show (RTy.contP (promptOf σ r)).wfB bound = true
        simp only [RTy.wfB, decide_eq_true_eq]
        exact hr
      · show (RTy.linRes (promptOf σ r)).wfB bound = true
        simp only [RTy.wfB, decide_eq_true_eq]
        exact hr

/-- A well-formed certified handle. -/
theorem rtOfP_contD_wfB {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} {r : Reg d}
    {m : Modality} {g : ProtoId} {q : StateId} {ret : Ty tv d}
    (hb : 1 ≤ bound) (hret : (rtOfP σ ret).wfB bound = true) :
    (rtOfP σ (.contD r m g q ret)).wfB bound = true := by
  show (RTy.contD (promptOf σ r) (rtOfP σ ret)).wfB bound = true
  simp only [RTy.wfB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨zero_lt_of_one_le hb, hret⟩

/-- A certified type erases to a runtime type well formed at every positive bound.  No
    `EnvBound` hypothesis is needed: certification flattens every region to the root `0`. -/
theorem tyGood_wfB {tv d : Nat} (a : Ty tv d) :
    ∀ (σ : Fin d → Nat) (bound : Nat), 1 ≤ bound → TyGood a = true →
      (rtOfP σ a).wfB bound = true := by
  induction a with
  | var i => intro σ bound _ _; rfl
  | unit => intro σ bound _ _; rfl
  | bot => intro σ bound _ _; rfl
  | prod a b iha ihb =>
      intro σ bound hb h
      simp only [TyGood, Bool.and_eq_true] at h
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨iha σ bound hb h.1, ihb σ bound hb h.2⟩
  | sum a b iha ihb =>
      intro σ bound hb h
      simp only [TyGood, Bool.and_eq_true] at h
      simp only [rtOfP, RTy.wfB, Bool.and_eq_true]
      exact ⟨iha σ bound hb h.1, ihb σ bound hb h.2⟩
  | mu body ih =>
      intro σ bound hb h
      simp only [TyGood] at h
      simp only [rtOfP, RTy.wfB]
      exact ih σ bound hb h
  | arrow r m a b _ _ =>
      intro σ bound _ h
      exact rtOfP_arrow_wfB (tyGood_arrow_lower h)
        (tyPlain_rtOf_wfB_zero a (tyGood_arrow_plain h).1)
        (tyPlain_rtOf_wfB_zero b (tyGood_arrow_plain h).2)
  | forallTy _ body ih =>
      intro σ bound hb h
      simp only [TyGood] at h
      simpa only [rtOfP] using ih σ bound hb h
  | forallReg _ _ _ body ih =>
      intro σ bound hb h
      simp only [TyGood] at h
      simpa only [rtOfP] using ih σ bound hb h
  | forallMod _ _ body ih =>
      intro σ bound hb h
      simp only [TyGood] at h
      simpa only [rtOfP] using ih σ bound hb h
  | forallSig _ body ih =>
      intro σ bound hb h
      simp only [TyGood] at h
      simpa only [rtOfP] using ih σ bound hb h
  | algPass r m sig aid =>
      intro σ bound _ h
      exact rtOfP_algPass_wfB (tyGood_algPass h).2
  | algAct r m g ret aid ih =>
      intro σ bound hb h
      exact rtOfP_algAct_wfB (tyGood_algAct h).2.1 (ih σ bound hb (tyGood_algAct h).2.2)
  | dyn sig ret =>
      intro σ bound hb _
      exact rtOfP_dyn_wfB hb
  | ref r m a ih =>
      intro σ bound hb h
      have hr : r = .topReg := tyGood_ref_top h
      subst hr
      exact rtOfP_ref_wfB (by rw [promptOf_topReg]; exact zero_lt_of_one_le hb)
        (ih σ 1 (Nat.le_refl 1) (tyGood_ref_payload h))
  | contP r m g q =>
      intro σ bound hb h
      have hr : r = .topReg := reg_top_of_le h
      subst hr
      exact rtOfP_contP_wfB (by rw [promptOf_topReg]; exact zero_lt_of_one_le hb)
  | contD r m g q ret ih =>
      intro σ bound hb h
      obtain ⟨hr, hret⟩ := tyGood_contD h
      subst hr
      exact rtOfP_contD_wfB hb (ih σ bound hb hret)

/-- Point-free form of `tyGood_wfB`. -/
theorem tyGood_wf {tv d : Nat} {σ : Fin d → Nat} {bound : Nat} (hb : 1 ≤ bound) {a : Ty tv d}
    (h : TyGood a = true) : (rtOfP σ a).wfB bound = true :=
  tyGood_wfB a σ bound hb h

/-! ## 4. The prompt environment and the prompt-parameterized erasure

`promptOf σ` renders a source region at the runtime prompt `σ` assigns it (`0` for the root
region), and `rtOfP_shiftR`/`rtOfP_strengthen` record how entering a prompt scope or leaving a
region extends that assignment.
-/

/-- The rendered prompt of any source region stays below the bound. -/
theorem promptOf_lt {d : Nat} (σ : Fin d → Nat) {bound : Nat} (hb : 1 ≤ bound)
    (henv : EnvBound σ bound) : (r : Reg d) → promptOf σ r < bound
  | .local i => henv i
  | .topReg => by show (0 : Nat) < bound; omega

/-- The rendered prompt commutes with region lifting. -/
theorem promptOf_shift {d : Nat} (σ : Fin (d + 1) → Nat) (r : Reg d) :
    promptOf σ r.shift = promptOf (fun i => σ i.succ) r := by
  cases r <;> rfl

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
  | .arrow r m a b => by
      simp only [Ty.shiftR, rtOfP, rtOf_shiftR a, rtOf_shiftR b,
        rtOfP_shiftR σ a, rtOfP_shiftR σ b]
      cases r <;> rfl
  | .forallTy _ body => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ body]
  | .forallReg _ _ _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .forallMod _ _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .forallSig _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b]
  | .algPass _ _ _ _ => by simp [Ty.shiftR, rtOfP, promptOf_shift]
  | .algAct _ _ _ b _ => by
      simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b, promptOf_shift]
  | .dyn _ b => by simp [Ty.shiftR, rtOfP]
  | .ref _ _ b => by simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b, promptOf_shift]
  | .contP r _ _ _ => by simp [Ty.shiftR, rtOfP, promptOf_shift]
  | .contD _ _ _ _ b => by
      simp [Ty.shiftR, rtOfP, rtOfP_shiftR σ b, promptOf_shift]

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
                  simp [rtOfP, rtOf_strengthen h1, rtOf_strengthen h2,
                    rtOfP_strengthen σ k h1, rtOfP_strengthen σ k h2,
                    promptOf_strengthen σ k r r' hr]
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
          simp [rtOfP, promptOf_strengthen σ k r r' hr]
  | _, .algAct r m g ret aid, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [rtOfP, rtOfP_strengthen σ k h1,
                promptOf_strengthen σ k r r' hr]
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
              simp [rtOfP, rtOfP_strengthen σ k h1,
                promptOf_strengthen σ k r r' hr]
  | _, .contP r m g q, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          simp [Ty.strengthen, hr] at h
          subst h
          simp [rtOfP, promptOf_strengthen σ k r r' hr]
  | _, .contD r m g q ret, _, h => by
      cases hr : r.strengthen with
      | none => simp [Ty.strengthen, hr] at h
      | some r' =>
          cases h1 : ret.strengthen with
          | none => simp [Ty.strengthen, hr, h1] at h
          | some ret' =>
              simp [Ty.strengthen, hr, h1] at h
              subst h
              simp [rtOfP, rtOfP_strengthen σ k h1, promptOf_strengthen σ k r r' hr]

/-- Type-variable lifting is invisible to the prompt translation. -/
theorem rtOfP_shiftTV {tv d : Nat} (σ : Fin d → Nat) :
    (a : Ty tv d) → rtOfP σ a.shiftTV = rtOfP σ a
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod a b => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a, rtOfP_shiftTV σ b]
  | .sum a b => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a, rtOfP_shiftTV σ b]
  | .mu body => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ body]
  | .arrow _ _ a b => by
      simp [Ty.shiftTV, rtOfP, rtOf_shiftTV a, rtOf_shiftTV b,
        rtOfP_shiftTV σ a, rtOfP_shiftTV σ b]
  | .forallTy _ body => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ body]
  | .forallReg _ _ _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .forallMod _ _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .forallSig _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .algPass _ _ _ _ => rfl
  | .algAct _ _ _ ret _ => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ ret]
  | .dyn _ _ => rfl
  | .ref _ _ a => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ a]
  | .contP _ _ _ _ => rfl
  | .contD _ _ _ _ b => by simp [Ty.shiftTV, rtOfP, rtOfP_shiftTV σ b]

set_option linter.unusedSimpArgs false in
/-- **Type-variable substitution is invisible to both erasures** at every variable whose
    substitute erases to `.unit`: since `.var` erases to `.unit` in both translations, this
    covers every renaming substitution (and hence every `instTV` applied to a body that does not
    mention its own type variable). -/
theorem erases_substTV_of_occ {tv d : Nat} (σ : Fin d → Nat) :
    {tv' : Nat} → (A : Ty tv' d) → (ρ : Fin tv' → Ty tv d) →
      (∀ i : Fin tv', Ty.occTV i.val A = true →
        rtOf (ρ i) = .unit ∧ rtOfP σ (ρ i) = .unit) →
      rtOf (A.substTV ρ) = rtOf A ∧ rtOfP σ (A.substTV ρ) = rtOfP σ A
  | _, .var i, ρ, h => by
      exact h i (by simp only [Ty.occTV, decide_eq_true_eq])
  | _, .unit, _, _ => ⟨rfl, rfl⟩
  | _, .bot, _, _ => ⟨rfl, rfl⟩
  | _, .prod a b, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1], by simp [Ty.substTV, rtOfP, ha2, hb2]⟩
  | _, .sum a b, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1], by simp [Ty.substTV, rtOfP, ha2, hb2]⟩
  | _, .mu body, ρ, h => by
      have hl : ∀ i : Fin _, Ty.occTV i.val body = true →
          rtOf (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOfP σ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit := by
        intro i hi
        cases i using Fin.cases with
        | zero => exact ⟨rfl, rfl⟩
        | succ j =>
            obtain ⟨h1, h2⟩ := h j (by simpa [Ty.occTV] using hi)
            refine ⟨?_, ?_⟩
            · rw [Fin.cases_succ, rtOf_shiftTV]; exact h1
            · rw [Fin.cases_succ, rtOfP_shiftTV]; exact h2
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ body _ hl
      exact ⟨by simp [Ty.substTV, rtOf, hb1], by simp [Ty.substTV, rtOfP, hb2]⟩
  | _, .arrow _ _ a b, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inl hi))
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simp only [Ty.occTV, Bool.or_eq_true]; exact Or.inr hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1, hb1],
        by simp [Ty.substTV, rtOfP, ha1, hb1, ha2, hb2]⟩
  | _, .forallTy _ body, ρ, h => by
      have hl : ∀ i : Fin _, Ty.occTV i.val body = true →
          rtOf (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit ∧
          rtOfP σ (Fin.cases (Ty.var 0) (fun j => (ρ j).shiftTV) i) = .unit := by
        intro i hi
        cases i using Fin.cases with
        | zero => exact ⟨rfl, rfl⟩
        | succ j =>
            obtain ⟨h1, h2⟩ := h j (by simpa [Ty.occTV] using hi)
            refine ⟨?_, ?_⟩
            · rw [Fin.cases_succ, rtOf_shiftTV]; exact h1
            · rw [Fin.cases_succ, rtOfP_shiftTV]; exact h2
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ body _ hl
      exact ⟨by simp [Ty.substTV, rtOf, hb1], by simp [Ty.substTV, rtOfP, hb2]⟩
  | _, .forallReg _ _ _ a, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOfP, ha2]⟩
  | _, .forallMod _ _ a, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOfP, ha2]⟩
  | _, .forallSig _ a, ρ, h => by
      obtain ⟨ha1, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, ha1], by simp [Ty.substTV, rtOfP, ha2]⟩
  | _, .algPass _ _ _ _, _, _ => ⟨rfl, rfl⟩
  | _, .algAct _ _ _ ret _, ρ, h => by
      obtain ⟨hr1, hr2⟩ := erases_substTV_of_occ σ ret ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, hr1], by simp [Ty.substTV, rtOfP, hr2]⟩
  | _, .dyn _ _, _, _ => ⟨rfl, rfl⟩
  | _, .ref _ _ a, ρ, h => by
      obtain ⟨-, ha2⟩ := erases_substTV_of_occ σ a ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨rfl, by simp [Ty.substTV, rtOfP, ha2]⟩
  | _, .contP _ _ _ _, _, _ => ⟨rfl, rfl⟩
  | _, .contD _ _ _ _ b, ρ, h => by
      obtain ⟨hb1, hb2⟩ := erases_substTV_of_occ σ b ρ (fun i hi => h i (by
        simpa [Ty.occTV] using hi))
      exact ⟨by simp [Ty.substTV, rtOf, hb1], by simp [Ty.substTV, rtOfP, hb2]⟩

/-- **The one-step unfolding of a `μ`-body that does not use its own type variable erases to the
    body itself.**  This is the side condition that makes the iso-recursive `roll`/`unroll` pair
    bridgeable into the machine's equi-recursive `.mu` runtime type. -/
theorem rtOfP_instTV_eq {tv d : Nat} (σ : Fin d → Nat) {A : Ty (tv + 1) d}
    (h : Ty.occTV 0 A = false) (X : Ty tv d) : rtOfP σ (A.instTV X) = rtOfP σ A := by
  have := (erases_substTV_of_occ σ A (Fin.cases X (fun j => Ty.var j)) ?_).2
  · exact this
  intro i hi
  cases i using Fin.cases with
  | zero =>
      simp only [Fin.val_zero] at hi
      rw [h] at hi
      exact absurd hi (by simp)
  | succ j => exact ⟨rfl, rfl⟩

/-! ## 5. Binder obligations -/

theorem BinderOK_of_l0 {n : Nat} {a : RTy} {e : ETerm .expr (n + 1)}
    (h : a.modality.lower = .l0) : BinderOK a e := Or.inl h

theorem BinderOK2_of_l0 {n : Nat} {a1 a2 : RTy} {e : ETerm .expr (n + 2)}
    (h1 : a1.modality.lower = .l0) (h2 : a2.modality.lower = .l0) : BinderOK2 a1 a2 e :=
  ⟨Or.inl h1, Or.inl h2⟩

/-! ## 6. Context translation -/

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

theorem rtCtxP_empty {tv : Nat} :
    rtCtxP (σ := fun i => Fin.elim0 i) (Ctx.empty (tv := tv) (d := 0)) = RCtx.empty := by
  funext x
  exact Fin.elim0 x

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

/-- The prompt binder of an active algebra scope, at the environment of the scope. -/
theorem rtOfP_contP_local0 {tv d : Nat} {σ : Fin d → Nat} {p : Nat} {m0 : Modality}
    {g : ProtoId} {q : StateId} (hm0 : m0.lower = .l0) :
    rtOfP (Fin.cases p σ) (Ty.contP (tv := tv) (d := d + 1) (.local 0) m0 g q) = .contP p := by
  cases m0 with
  | mk lo up => subst hm0; rfl

theorem rtCtxP_promptBinder {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (p : Nat)
    (m0 : Modality) (g : ProtoId) (q : StateId) (Γ : Ctx tv d n) (hm0 : m0.lower = .l0) :
    rtCtxP (Fin.cases p σ) (Ctx.extend ⟨.contP (.local 0) m0 g q, m0, []⟩ Γ.shiftR)
      = RCtx.extend (.contP p) (rtCtxP σ Γ) := by
  rw [rtCtxP_extend, rtCtxP_shiftR, finCases_succ_fun, rtOfP_contP_local0 (tv := tv) hm0]

/-- The `split`-extended source context translates componentwise. -/
theorem rtCtxP_split {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (a1 a2 : Ty tv d)
    (m1 m2 : Modality) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ))
      = RCtx.extend (rtOfP σ a2) (RCtx.extend (rtOfP σ a1) (rtCtxP σ Γ)) := by
  simp only [rtCtxP_extend]

/-- The `withAlgPass`-extended source context translates componentwise. -/
theorem rtCtxP_algPass {tv : Nat} {d n : Nat} (σ : Fin d → Nat) (rAlg : Reg d)
    (m0 : Modality) (sig : SigId) (aid : AlgId) (Γ : Ctx tv d n) (hm0 : m0.lower = .l0) :
    rtCtxP σ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ)
      = RCtx.extend (.algPass .unit) (rtCtxP σ Γ) := by
  simp only [rtCtxP_extend, rtOfP_algPass_l0 hm0]

/-- The `unroll`-extended source context translates componentwise. -/
theorem rtCtxP_unroll {tv : Nat} {d n : Nat} (σ : Fin d → Nat)
    (a : Ty tv d) (m : Modality) (Γ : Ctx tv d n) :
    rtCtxP σ (Ctx.extend ⟨a, m, []⟩ Γ)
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

/-! ## 7. Obligations in the empty and in the cell-free store

The erased program of a fragment term never mentions a store cell of the *source* store: the
machine's store is `[.active []]`, so every obligation list is empty and the dynamic linear
accounting `ConfigTypingLinCov` is inhabited at the empty assignment.
-/

/-- In the empty store every obligation list is empty. -/
theorem termObligsσ_store_nil :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) (σ : Fin n → List Loc),
      (∀ x, σ x = ([] : List Loc)) → termObligsσ ([] : Store) σ t = []
  | _, _, .var x, _, h => h x
  | _, _, .unit, _, _ => rfl
  | _, _, .loc _, _, _ => rfl
  | _, _, .lam e, σ, h => termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil h)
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
        termObligsσ_store_nil e2 (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .split v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig (liftOblig σ))
          (liftOblig_nil (liftOblig_nil h)), List.nil_append]
  | _, _, .case v e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e1 (liftOblig σ) (liftOblig_nil h),
        termObligsσ_store_nil e2 (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .unroll v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .fix v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .absurd v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .borReg x e, σ, h => by
      simp only [termObligsσ, h x,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .refNew _ v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .get v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .replace v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v1 σ h, termObligsσ_store_nil v2 σ h,
        List.nil_append]
  | _, _, .projRef _ v, σ, h => termObligsσ_store_nil v σ h
  | _, _, .withAlgPass v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .withAlgAct v e, σ, h => by
      simp only [termObligsσ, termObligsσ_store_nil v σ h,
        termObligsσ_store_nil e (liftOblig σ) (liftOblig_nil h), List.nil_append]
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
      termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil h)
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
        termObligsσ_nil_of_emptyCells hS e2 (liftOblig σ) (liftOblig_nil h),
        List.nil_append]
  | _, _, .split v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig (liftOblig σ))
          (liftOblig_nil (liftOblig_nil h)), List.nil_append]
  | _, _, .case v e1 e2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e1 (liftOblig σ) (liftOblig_nil h),
        termObligsσ_nil_of_emptyCells hS e2 (liftOblig σ) (liftOblig_nil h),
        List.nil_append]
  | _, _, .unroll v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil h),
        List.nil_append]
  | _, _, .fix v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .absurd v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .borReg x e, σ, h => by
      simp only [termObligsσ, h x,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil h), List.nil_append]
  | _, _, .refNew _ v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .get v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .replace v1 v2, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v1 σ h,
        termObligsσ_nil_of_emptyCells hS v2 σ h, List.nil_append]
  | _, _, .projRef _ v, σ, h => termObligsσ_nil_of_emptyCells hS v σ h
  | _, _, .withAlgPass v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil h),
        List.nil_append]
  | _, _, .withAlgAct v e, σ, h => by
      simp only [termObligsσ, termObligsσ_nil_of_emptyCells hS v σ h,
        termObligsσ_nil_of_emptyCells hS e (liftOblig σ) (liftOblig_nil h),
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

/-! ## 8. The single-root initial configuration -/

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

/-! ## 9. The bridge: the fragment erases to runtime typings at any prompt environment -/

theorem tyGood_sum_fst {tv d : Nat} {a b : Ty tv d} (h : TyGood (.sum a b) = true) :
    TyGood a = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact h.1

theorem tyGood_sum_snd {tv d : Nat} {a b : Ty tv d} (h : TyGood (.sum a b) = true) :
    TyGood b = true := by
  simp only [TyGood, Bool.and_eq_true] at h
  exact h.2

/-- The `app` step: `rApp` retypes the argument at the arrow's erased domain, so the two
    erasures of an affine arrow must coincide with `rtOf` on its sides. -/
theorem bridge_app_step {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {ST : StoreTy} {bound : Nat}
    {σ : Fin d → Nat} {v1 v2 : Val tv d n} {r : Reg d} {m : Modality} {a b : Ty tv d}
    (h1 : RTyping ST bound (rtCtxP σ Γ) (erase v1) (rtOfP σ (.arrow r m a b)))
    (h2 : RTyping ST bound (rtCtxP σ Γ) (erase v2) (rtOfP σ a))
    (hpa : TyPlain a = true) (hpb : TyPlain b = true) :
    RTyping ST bound (rtCtxP σ Γ) (erase (.app v1 v2)) (rtOfP σ b) := by
  cases m with
  | mk lo up =>
      cases lo
      · rw [rtOfP_arrow_l0 (m := ⟨.l0, up⟩) rfl] at h1
        rw [tyPlain_rtOfP_eq_rtOf σ a hpa] at h2
        rw [tyPlain_rtOfP_eq_rtOf σ b hpb]
        exact .rApp h1 h2
      · exact .rApp h1 h2

/-- The `new` step: the payload is stored behind `.ref 0 ·`, so it must be plain (well formed
    at the machine's interior bound `1`). -/
theorem bridge_new_step {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {ST : StoreTy} {bound : Nat}
    {σ : Fin d → Nat} {v : Val tv d n} {a : Ty tv d} {tys : List RTy}
    (hb : 1 ≤ bound) (hv : RTyping ST bound (rtCtxP σ Γ) (erase v) (rtOfP σ a))
    (hst : ST[0]? = some (.active tys)) (hp : TyPlain a = true) :
    RTyping ST bound (rtCtxP σ Γ) (erase (.refNew (.topReg : Reg d) v))
      (rtOfP σ (.ref (.topReg : Reg d) Modality.aff a)) := by
  have hA : rtOfP σ a = rtOf a := tyPlain_rtOfP_eq_rtOf σ a hp
  have hmod : (rtOf a).modality.lower = .l0 := tyPlain_rtOf_l0 a hp
  have hwf1 : (rtOf a).wfB 1 = true :=
    wfB_mono (rtOf a) (tyPlain_rtOf_wfB_zero a hp) (by omega)
  have htyp : rtOfP σ (.ref (.topReg : Reg d) Modality.aff a) = .ref 0 (rtOf a) := by
    rw [rtOfP_ref_top (m := Modality.aff) rfl, hA]
  rw [htyp]
  exact .rRefNew (r := 0) (zero_lt_of_one_le hb) hst hmod hwf1
    (by rw [← hA]; exact hv)

/-- The `get` step: only an affine reference erases to `.ref p ·`. -/
theorem bridge_get_step {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {ST : StoreTy} {bound : Nat}
    {σ : Fin d → Nat} {v : Val tv d n} {r : Reg d} {mRef : Modality} {a : Ty tv d}
    (hv : RTyping ST bound (rtCtxP σ Γ) (erase v) (rtOfP σ (.ref r mRef a)))
    (hm : mRef.lower = .l0) :
    RTyping ST bound (rtCtxP σ Γ) (erase (.get v)) (rtOfP σ a) := by
  rw [rtOfP_ref_l0 hm] at hv
  exact .rGet hv

/-- The `unroll` step: the one-step unfolding of a flat `μ`-body erases to the body itself. -/
theorem bridge_unroll_step {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {ST : StoreTy}
    {bound : Nat} {σ : Fin d → Nat} {v : Val tv d n} {body : Ty (tv + 1) d}
    {e : Expr tv d (n + 1)} {b : Ty tv d}
    (hb : 1 ≤ bound) (hv : RTyping ST bound (rtCtxP σ Γ) (erase v) (.mu (rtOfP σ body)))
    (he : RTyping ST bound (RCtx.extend (rtOfP σ (body.instTV (.mu body))) (rtCtxP σ Γ))
        (erase e) (rtOfP σ b))
    (hflat : Ty.muFlat body = true) (hdu : TyDroppable (body.instTV (.mu body))) :
    RTyping ST bound (rtCtxP σ Γ) (erase (.unroll v e)) (rtOfP σ b) := by
  have hinst : rtOfP σ (body.instTV (.mu body)) = rtOfP σ body :=
    rtOfP_instTV_eq σ (by simpa [Ty.muFlat] using hflat) _
  rw [← hinst] at hv
  exact .rUnroll hv (tyGood_wf hb hdu.1) he (BinderOK_of_l0 (hdu.2 σ))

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
  | var x hg =>
      intro ST bound σ hb _ _
      exact .rVar (rtCtxP_get σ _ x) (tyGood_wf hb hg)
  | unit _ =>
      intro ST bound σ _ _ _
      exact .rUnit
  | pair _ _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      exact .rPair (ih1 ST bound σ hb henv hST) (ih2 ST bound σ hb henv hST)
  | inl hg _ ih =>
      intro ST bound σ hb henv hST
      exact .rInl (ih ST bound σ hb henv hST) (tyGood_wf hb (tyGood_sum_snd hg))
  | inr hg _ ih =>
      intro ST bound σ hb henv hST
      exact .rInr (ih ST bound σ hb henv hST) (tyGood_wf hb (tyGood_sum_fst hg))
  | algPass hm _ =>
      intro ST bound σ _ _ _
      rw [rtOfP_algPass_l0 hm]
      exact .rAlgPass rfl
  | algAct hm hg =>
      intro ST bound σ hb _ _
      rw [rtOfP_algAct_l0 hm]
      exact .rAlgAct (tyGood_wf hb (tyGood_algAct hg).2.2)
  | val _ _ ih =>
      intro ST bound σ hb henv hST
      exact .rVal (ih ST bound σ hb henv hST)
  | letIn hda hg _ _ hs ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound (Fin.cases 0 σ) hb
        (envBound_cases (bound := bound) (k := 0) (by omega) henv) hST
      rw [rtCtxP_let σ 0 _ _ _] at h2
      rw [← rtOfP_strengthen (σ := σ) (k := 0) hs] at h2
      exact .rLetReg (ih1 ST bound σ hb henv hST) (tyGood_wf hb hda.1) (tyGood_wf hb hg)
        h2 (BinderOK_of_l0 (hda.2 σ))
  | split hd1 hd2 _ _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_split σ _ _ _ _ _] at h2
      exact .rSplit (ih1 ST bound σ hb henv hST) h2
        (BinderOK2_of_l0 (hd1.2 σ) (hd2.2 σ))
  | absurd hg _ ih =>
      intro ST bound σ hb henv hST
      exact .rAbsurd (ih ST bound σ hb henv hST) (tyGood_wf hb hg)
  | endReg _ _ ih =>
      intro ST bound σ hb henv hST
      have h' := ih ST bound σ hb henv hST
      rw [rtCtxP_cut σ _ _] at h'
      exact h'
  | new hg _ hr _ _ hp ih =>
      intro ST bound σ hb henv hST
      obtain ⟨tys, hty⟩ := hST
      subst hr
      exact bridge_new_step hb (ih ST bound σ hb henv ⟨tys, hty⟩) hty hp
  | get _ _ hm _ ih =>
      intro ST bound σ hb henv hST
      exact bridge_get_step (ih ST bound σ hb henv hST) hm
  | replace _ _ _ _ ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h1 := ih1 ST bound σ hb henv hST
      rw [rtOfP_ref_l0 (m := Modality.aff) rfl] at h1
      exact .rReplace h1 (ih2 ST bound σ hb henv hST)
  | reborrow _ _ heq ih =>
      intro ST bound σ hb henv hST
      have hin := ih ST bound σ hb henv hST
      rw [heq σ] at hin
      exact .rVal hin
  | toDyn _ _ heq ih =>
      intro ST bound σ hb henv hST
      have hin := ih ST bound σ hb henv hST
      rw [heq σ] at hin
      exact .rVal hin
  | withAlgPass _ _ _ hm0 ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h1 := ih1 ST bound σ hb henv hST
      rw [rtOfP_algPass_l0 hm0] at h1
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_algPass σ _ _ _ _ _ hm0] at h2
      exact .rWithAlgPass h1 h2 (BinderOK_of_l0 rfl)
  | withAlgAct hg _ _ hs hm0 ih1 ih2 =>
      intro ST bound σ hb henv hST
      have h1 := ih1 ST bound σ hb henv hST
      rw [rtOfP_algAct_l0 hm0] at h1
      refine .rWithAlgAct (by omega) h1 (tyGood_wf hb hg) ?_ (BinderOK_of_l0 rfl)
      intro ST' p hp_le _ hle
      obtain ⟨tys, hty⟩ := hST
      obtain ⟨tys', hty'⟩ := exists_active_zero_of_cellsLe (by omega) hle hty
      have happ : (ST' ++ [RegTy.active ([] : List RTy)])[0]? = some (.active tys') :=
        storeTy_append_active_zero hty'
      have hbody := ih2 (ST' ++ [RegTy.active []]) (p + 1) (Fin.cases p σ) (by omega)
        (envBound_cases (bound := p + 1) (k := p) (by omega)
          (fun i => by have hi := henv i; omega)) ⟨tys', happ⟩
      rw [rtCtxP_promptBinder σ p _ _ _ _ hm0] at hbody
      rw [← rtOfP_strengthen (σ := σ) (k := p) hs] at hbody
      exact hbody
  | lam _ hm hpa hpb _ _ hb0 _ _ =>
      intro ST bound σ hb _ _
      rw [rtOfP_arrow_l0 hm]
      exact .rLam (r := 0) (by omega) (tyPlain_rtOf_wfB_zero _ hpa)
        (tyPlain_rtOf_wfB_zero _ hpb) (hb0 σ ST) (BinderOK_of_l0 (tyPlain_rtOf_l0 _ hpa))
  | app _ _ _ hpa hpb ih1 ih2 =>
      intro ST bound σ hb henv hST
      exact bridge_app_step (ih1 ST bound σ hb henv hST) (ih2 ST bound σ hb henv hST) hpa hpb
  | case hd1 hd2 _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro ST bound σ hb henv hST
      have h2 := ih2 ST bound σ hb henv hST
      rw [rtCtxP_extend] at h2
      have h3 := ih3 ST bound σ hb henv hST
      rw [rtCtxP_extend] at h3
      exact .rCase (ih1 ST bound σ hb henv hST) h2 h3
        (BinderOK_of_l0 (hd1.2 σ)) (BinderOK_of_l0 (hd2.2 σ))
  | roll _ _ hflat ih =>
      intro ST bound σ hb henv hST
      have hv := ih ST bound σ hb henv hST
      rw [rtOfP_instTV_eq σ (by simpa [Ty.muFlat] using hflat) _] at hv
      exact .rRoll hv
  | unroll hdu _ _ _ hflat ih1 ih2 =>
      intro ST bound σ hb henv hST
      have hv := ih1 ST bound σ hb henv hST
      have he := ih2 ST bound σ hb henv hST
      rw [rtCtxP_extend] at he
      exact bridge_unroll_step hb hv he hflat hdu

/-! ## 10. The fragment's erasure is cover-complete and handle-free

`ConfigTypingLinCov` asks for the assignment-free branch cover `CoverAll` and the exact
continuation accounting: the cover is structural except at `case` (which carries it), and a
closure carries the single-use condition `hcont` directly.
-/

/-- Every term of the fragment erases to a term satisfying the assignment-free branch
    cover, in *every* store. -/
theorem bridge_coverAll {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ S : Store, CoverAll S (erase t) := by
  induction hp with
  | var _ _ => intro S; exact trivial
  | unit _ => intro S; exact trivial
  | pair _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | inl _ _ ih => intro S; exact ih S
  | inr _ _ ih => intro S; exact ih S
  | algPass _ _ => intro S; exact trivial
  | algAct _ _ => intro S; exact trivial
  | val _ _ ih => intro S; exact ih S
  | letIn _ _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | split _ _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | absurd _ _ ih => intro S; exact ih S
  | endReg _ _ ih => intro S; exact ih S
  | new _ _ _ _ _ _ ih => intro S; exact ih S
  | get _ _ _ _ ih => intro S; exact ih S
  | replace _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | reborrow _ _ _ ih => intro S; exact ih S
  | toDyn _ _ _ ih => intro S; exact ih S
  | withAlgPass _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | withAlgAct _ _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | lam _ _ _ _ _ _ _ hcov _ => intro S; exact hcov S
  | app _ _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩
  | case _ _ _ _ _ _ hcov1 hcov2 ih1 ih2 ih3 =>
      intro S; exact ⟨ih1 S, ih2 S, ih3 S, hcov1, hcov2⟩
  | roll _ _ _ ih => intro S; exact ih S
  | unroll _ _ _ _ _ ih1 ih2 => intro S; exact ⟨ih1 S, ih2 S⟩

/-- Every term of the fragment erases to a term that mentions no continuation handle. -/
theorem bridge_contOcc {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ k : ContId, contOcc k (erase t) = 0 := by
  induction hp with
  | var _ _ => intro k; rfl
  | unit _ => intro k; rfl
  | pair _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | inl _ _ ih => intro k; exact ih k
  | inr _ _ ih => intro k; exact ih k
  | algPass _ _ => intro k; rfl
  | algAct _ _ => intro k; rfl
  | val _ _ ih => intro k; exact ih k
  | letIn _ _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | split _ _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | absurd _ _ ih => intro k; exact ih k
  | endReg _ _ ih => intro k; exact ih k
  | new _ _ _ _ _ _ ih => intro k; exact ih k
  | get _ _ _ _ ih => intro k; exact ih k
  | replace _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | reborrow _ _ _ ih => intro k; exact ih k
  | toDyn _ _ _ ih => intro k; exact ih k
  | withAlgPass _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | withAlgAct _ _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | lam _ _ _ _ _ _ _ _ hcont => intro k; exact hcont k
  | app _ _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]
  | case _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, ih3 k, Nat.add_zero]
  | roll _ _ _ ih => intro k; exact ih k
  | unroll _ _ _ _ _ ih1 ih2 =>
      intro k
      simp only [erase, contOcc, ih1 k, ih2 k, Nat.add_zero]

/-! ## 11. End-to-end type safety at the single-root configuration -/

/-- In a cell-free store no location literal names a consumed linear cell. -/
theorem noConsumedLoc_of_emptyCells {S : Store}
    (hS : ∀ (j : Nat) (cells : List RCell), S[j]? = some (.active cells) → cells = []) :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n), NoConsumedLoc S t
  | _, _, .var _ => trivial
  | _, _, .unit => trivial
  | _, _, .loc l => by
      intro cells cell hr hc
      rw [hS _ _ hr] at hc
      simp at hc
  | _, _, .lam e => noConsumedLoc_of_emptyCells hS e
  | _, _, .recLam e => noConsumedLoc_of_emptyCells hS e
  | _, _, .pair v1 v2 => ⟨noConsumedLoc_of_emptyCells hS v1, noConsumedLoc_of_emptyCells hS v2⟩
  | _, _, .inl v => noConsumedLoc_of_emptyCells hS v
  | _, _, .inr v => noConsumedLoc_of_emptyCells hS v
  | _, _, .roll v => noConsumedLoc_of_emptyCells hS v
  | _, _, .val v => noConsumedLoc_of_emptyCells hS v
  | _, _, .app v1 v2 => ⟨noConsumedLoc_of_emptyCells hS v1, noConsumedLoc_of_emptyCells hS v2⟩
  | _, _, .letReg e1 e2 =>
      ⟨noConsumedLoc_of_emptyCells hS e1, noConsumedLoc_of_emptyCells hS e2⟩
  | _, _, .split v e => ⟨noConsumedLoc_of_emptyCells hS v, noConsumedLoc_of_emptyCells hS e⟩
  | _, _, .case v e1 e2 =>
      ⟨noConsumedLoc_of_emptyCells hS v, noConsumedLoc_of_emptyCells hS e1,
        noConsumedLoc_of_emptyCells hS e2⟩
  | _, _, .unroll v e => ⟨noConsumedLoc_of_emptyCells hS v, noConsumedLoc_of_emptyCells hS e⟩
  | _, _, .fix v => noConsumedLoc_of_emptyCells hS v
  | _, _, .absurd v => noConsumedLoc_of_emptyCells hS v
  | _, _, .borReg _ e => noConsumedLoc_of_emptyCells hS e
  | _, _, .refNew _ v => noConsumedLoc_of_emptyCells hS v
  | _, _, .get v => noConsumedLoc_of_emptyCells hS v
  | _, _, .replace v1 v2 => ⟨noConsumedLoc_of_emptyCells hS v1, noConsumedLoc_of_emptyCells hS v2⟩
  | _, _, .projRef _ v => noConsumedLoc_of_emptyCells hS v
  | _, _, .withAlgPass v e =>
      ⟨noConsumedLoc_of_emptyCells hS v, noConsumedLoc_of_emptyCells hS e⟩
  | _, _, .withAlgAct v e =>
      ⟨noConsumedLoc_of_emptyCells hS v, noConsumedLoc_of_emptyCells hS e⟩
  | _, _, .resume vK _ v =>
      ⟨noConsumedLoc_of_emptyCells hS vK, noConsumedLoc_of_emptyCells hS v⟩
  | _, _, .consumeLin v => noConsumedLoc_of_emptyCells hS v
  | _, _, .algPass => trivial
  | _, _, .algAct => trivial
  | _, _, .contP _ => trivial
  | _, _, .contD _ => trivial
  | _, _, .allocLin _ => trivial
  | _, _, .capture => trivial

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
  haveI : ContTableOk ([] : List ContCell) := contTableOk_nil
  refine ConfigTypingLinCov.mk (ST := srcST) (bound := 1) (a := rtOfP (fun i => Fin.elim0 i) a)
    (b := rtOfP (fun i => Fin.elim0 i) a) (by simp [srcST]) src_activeBelow src_storeOk
    src_storeLin src_storeUnlocked hrt .sNil hobl ?_ trivial src_storeCover ?_ trivial ?_
  · exact bridge_coverAll hp srcS
  · exact noConsumedLoc_of_emptyCells srcS_emptyCells (erase e)
  · refine ContAccounting.mk (fun k => ?_)
    have hz : contOcc k (erase e) = 0 := bridge_contOcc hp k
    simp [contOccCfg, stackContOcc, cellsContOcc, contUsedFlag, hz]

/-- **End-to-end type safety for the unified fragment.**  A closed program typed in `BridgeFrag`
    — active algebra scoping (`withAlgAct`), mutable references and the rest of the fragment —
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

end Irinquia.Proofs
