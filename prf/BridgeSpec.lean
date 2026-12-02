import Typing
import Semantics
import Runtime
import LinearSpec

/-!
# Layer 2 → Layer 1 — the unified erasure bridge: specification

This module owns the *definitions* of the single unified bridge from the Layer-2 source
language to the Layer-1 runtime machine.  It is part of the trusted computing base and is
audited together with the rest of `prf/*.lean`; `Proofs/Bridge.lean` proves theorems about
these definitions and defines nothing of its own.

* **Runtime translation** — `rtOf`/`rtCtx` (bound-`0` erasure), `rtOf1`/`rtCtx1` (bound-`1`),
  the prompt-environment translation `rtOfP`/`rtCtxP`/`promptOf`, and their side conditions
  `EnvBound`, `noPromptB`, `NoPromptRef`, `noRef`, `TyPlain`, `CtxPlain`.
* **The source initial store** — `srcST`/`srcS`, the single active empty region every source
  program starts from.
* **`BridgeFrag`** — a usage-free typing fragment with one constructor per bridged source
  rule plus exactly the side conditions the translation needs, so the fragment is a
  *structural* object that can be built bottom-up by the witnesses of `Proofs/Witnesses.lean`.
-/

namespace Irinquia


/-! ## 1. Runtime type translation -/

/-- Erase a source type to a runtime type at bound `0` (while faithfully preserving linear
    modalities: linear closures map to `.arrow 1`, linear resources to `.linRes 0`, and
    linear continuation handles to `.contD 0`). -/
def rtOf : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (rtOf a) (rtOf b)
  | .sum a b            => .sum (rtOf a) (rtOf b)
  | .mu body            => .mu (rtOf body)
  | .arrow _ m a b      =>
      if m.lower == .l1 then .arrow 1 (rtOf a) (rtOf b) else .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOf body
  | .forallReg _ _ _ a  => rtOf a
  | .forallMod _ _ a    => rtOf a
  | .forallSig _ a      => rtOf a
  | .algPass _ m _ _    => if m.lower == .l1 then .linRes 0 else .algPass .unit
  | .algAct _ m _ ret _ => if m.lower == .l1 then .linRes 0 else .algAct (rtOf ret)
  | .dyn _ _            => .linRes 0
  | .ref _ m _          => if m.lower == .l1 then .linRes 0 else .unit
  | .contP _ m _ _      => if m.lower == .l1 then .linRes 0 else .unit
  | .contD _ _ _ _ ret  => .contD 0 (rtOf ret)


/-- Erase a source context to a runtime context (every binding becomes `some`). -/
def rtCtx : {tv d n : Nat} → Ctx tv d n → RCtx n
  | _, _, _, .empty => RCtx.empty
  | _, _, _, .extend b Γ => RCtx.extend (rtOf b.ty) (rtCtx Γ)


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
  | .lam _ m _ body       => (m.lower == .l0) && noRef body
  | .pair v1 v2            => noRef v1 && noRef v2
  | .inl v _               => noRef v
  | .inr _ v               => noRef v
  | .roll _ _              => false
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
  | .absurd _ v            => noRef v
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
  | .arrow _ m a b      =>
      if m.lower == .l1 then .arrow 1 (rtOf1 a) (rtOf1 b) else .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOf1 body
  | .forallReg _ _ _ a  => rtOf1 a
  | .forallMod _ _ a    => rtOf1 a
  | .forallSig _ a      => rtOf1 a
  | .algPass _ m _ _    => if m.lower == .l1 then .linRes 0 else .algPass .unit
  | .algAct _ m _ ret _ => if m.lower == .l1 then .linRes 0 else .algAct (rtOf1 ret)
  | .dyn _ _            => .linRes 0
  | .ref _ m a          => if m.lower == .l1 then .linRes 0 else .ref 0 (rtOf1 a)
  | .contP _ m _ _      => if m.lower == .l1 then .linRes 0 else .unit
  | .contD _ _ _ _ ret  => .contD 0 (rtOf1 ret)


/-- Erase a source context to a runtime context at bound `1` (every binding becomes `some`). -/
def rtCtx1 : {tv d n : Nat} → Ctx tv d n → RCtx n
  | _, _, _, .empty => RCtx.empty
  | _, _, _, .extend b Γ => RCtx.extend (rtOf1 b.ty) (rtCtx1 Γ)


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

/-- A source type is *plain* when it mentions no reference, no prompt, no continuation
    handle, and no linear (`l1`) closure/token: the types well-formed at runtime bound `0`
    and droppable (`l0`). -/
def TyPlain : {tv d : Nat} → Ty tv d → Bool
  | _, _, .var _              => true
  | _, _, .unit               => true
  | _, _, .bot                => true
  | _, _, .prod a b           => TyPlain a && TyPlain b
  | _, _, .sum a b            => TyPlain a && TyPlain b
  | _, _, .mu body            => TyPlain body
  | _, _, .arrow _ m a b      => (m.lower == .l0) && TyPlain a && TyPlain b
  | _, _, .forallTy _ body    => TyPlain body
  | _, _, .forallReg _ _ _ a  => TyPlain a
  | _, _, .forallMod _ _ a    => TyPlain a
  | _, _, .forallSig _ a      => TyPlain a
  | _, _, .algPass _ m _ _    => m.lower == .l0
  | _, _, .algAct _ m _ ret _ => (m.lower == .l0) && TyPlain ret
  | _, _, .dyn _ _            => false
  | _, _, .ref _ _ _          => false
  | _, _, .contP _ _ _ _      => false
  | _, _, .contD _ _ _ _ _    => false


/-- A context is *plain* when every binding type is plain. -/
def CtxPlain {tv d n : Nat} (Γ : Ctx tv d n) : Prop := ∀ x : Fin n, TyPlain (Γ.get x).ty = true

/-! ### Erasure-well-formedness of a source type

`rtOfP` is faithful, so a program whose *types* contain runtime-untypable shapes (a linear
closure inside the domain of an affine closure, a reference into a local region, a prompt
handle payload) has no runtime typing at all.  `TyGood` is the (decidable) certificate that this
never happens: every reference, prompt, resource and linear arrow lives in the single runtime
region `0` (so its erasure is closed under the machine's interior bounds), and every *affine*
closure has plain sides (so its `rtOf` erasure is well formed at bound `0`, where the machine
types its body). -/
def TyGood : {tv d : Nat} → Ty tv d → Bool
  | _, _, .var _              => true
  | _, _, .unit               => true
  | _, _, .bot                => true
  | _, _, .prod a b           => TyGood a && TyGood b
  | _, _, .sum a b            => TyGood a && TyGood b
  | _, _, .mu body            => TyGood body
  | _, _, .arrow r m a b      =>
      Reg.le .topReg r && (m.lower == .l0) && TyPlain a && TyPlain b && TyGood a && TyGood b
  | _, _, .forallTy _ body    => TyGood body
  | _, _, .forallReg _ _ _ a  => TyGood a
  | _, _, .forallMod _ _ a    => TyGood a
  | _, _, .forallSig _ a      => TyGood a
  | _, _, .algPass r m _ _    => Reg.le .topReg r && (m.lower == .l0)
  | _, _, .algAct r m _ ret _ => Reg.le .topReg r && (m.lower == .l0) && TyGood ret
  | _, _, .dyn _ _            => true
  | _, _, .ref r _ a          => Reg.le .topReg r && TyGood a
  | _, _, .contP r _ _ _      => Reg.le .topReg r
  | _, _, .contD r _ _ _ ret  => Reg.le .topReg r && TyGood ret


def promptOf {d : Nat} (σ : Fin d → Nat) : Reg d → Nat
  | .local i => σ i
  | .topReg  => 0


/-- Prompt-parameterized erasure of a source type: prompt types render at `promptOf σ r`,
    linear (`l1`) resources/closures map faithfully to `.linRes`/`RTy.arrow (r + 1)`/`.contD`,
    and affine (`l0`) references map to `.ref (promptOf σ r) (rtOfP σ a)`. -/
def rtOfP {tv d : Nat} (σ : Fin d → Nat) : Ty tv d → RTy
  | .var _              => .unit
  | .unit               => .unit
  | .bot                => .bot
  | .prod a b           => .prod (rtOfP σ a) (rtOfP σ b)
  | .sum a b            => .sum (rtOfP σ a) (rtOfP σ b)
  | .mu body            => .mu (rtOfP σ body)
  | .arrow r m a b      =>
      if m.lower == .l1 then .arrow (promptOf σ r + 1) (rtOfP σ a) (rtOfP σ b)
      else .arrow 0 (rtOf a) (rtOf b)
  | .forallTy _ body    => rtOfP σ body
  | .forallReg _ _ _ a  => rtOfP σ a
  | .forallMod _ _ a    => rtOfP σ a
  | .forallSig _ a      => rtOfP σ a
  | .algPass r m _ _    => if m.lower == .l1 then .linRes (promptOf σ r) else .algPass .unit
  | .algAct r m _ ret _ =>
      if m.lower == .l1 then .linRes (promptOf σ r) else .algAct (rtOfP σ ret)
  | .dyn _ _            => .linRes 0
  | .ref r m a          =>
      if m.lower == .l1 then .linRes (promptOf σ r) else .ref (promptOf σ r) (rtOfP σ a)
  | .contP r m _ _      =>
      if m.lower == .l1 then .linRes (promptOf σ r) else .contP (promptOf σ r)
  | .contD r _ _ _ ret  => .contD (promptOf σ r) (rtOfP σ ret)


/-- `σ` maps every source region strictly below the runtime bound.  This is the only side
    condition the well-formedness lemma `rtOfP_wfB` needs. -/
def EnvBound {d : Nat} (σ : Fin d → Nat) (bound : Nat) : Prop := ∀ i, σ i < bound

/-- `σ` respects region nesting: inner lexical regions (`i ≤ j`) map to later/higher runtime
    region indices (`σ j ≤ σ i`). -/
def EnvAntiMono {d : Nat} (σ : Fin d → Nat) : Prop := ∀ i j : Fin d, i.val ≤ j.val → σ j ≤ σ i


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


/-- The side condition attached to reference payloads: a `.ref _ _ a` whose payload `a` mentions
    no prompt (so that `.ref 0 (rtOf1 a)` is well formed at the interior bound `1`). -/
abbrev NoPromptRef {tv d : Nat} (a : Ty tv d) : Prop := noPromptB a = true


/-- Translate a source context at the prompt environment `σ`. -/
def rtCtxP {tv d n : Nat} (σ : Fin d → Nat) : Ctx tv d n → RCtx n
  | .empty => RCtx.empty
  | .extend b Γ => RCtx.extend (rtOfP σ b.ty) (rtCtxP σ Γ)

/-! ## 2. Binder side conditions of the unified fragment

`rtOfP` is *faithful*: a linear (`l1`) closure, resource, handle or reference erases to a
linear runtime type (`.arrow (p + 1)`, `.linRes p`, `.contD`), which is exactly the type the
machine's own linearity accounting expects.  The price is that the machine asks a little more
of every binder, and the usage-free fragment has no usage information to answer with.  The two
predicates below are the side conditions that recover the answer from the *types* alone.
-/

/-- The type is a *binder* type of the fragment: certified (`TyGood`), so the machine's
    well-formedness premises hold, and droppable (`l0`) at every prompt environment, so the
    machine's `BinderOK` premise is discharged by its affine `Or.inl` branch.  The usage-free
    fragment carries no single-use information, so this is exactly the shape it can certify. -/
def TyDroppable {tv d : Nat} (a : Ty tv d) : Prop :=
  TyGood a = true ∧ ∀ σ : Fin d → Nat, (rtOfP σ a).modality.lower = .l0

/-- Two source types with the same erasure at every prompt environment.  This is the side
    condition of the erasure-preserving *view* rules (`reborrow`, `reborrowNested`, `toDyn`):
    the runtime image of the rule is the very same value, so the rule is a bridge step exactly
    when the two types it relates erase identically (the machine has a single reference region,
    so a reborrow that moves to a genuinely different region is *not* bridgeable). -/
def EraseEq {tv d : Nat} (a b : Ty tv d) : Prop := ∀ σ : Fin d → Nat, rtOfP σ a = rtOfP σ b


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
  | var {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} (x : Fin n)
      (hg : TyGood (Γ.get x).ty = true) :
      BridgeFrag Γ (.var x) (Γ.get x).ty
  | unit {tv : Nat} {d n : Nat} {Γ : Ctx tv d n}
      (hg : TyGood (.unit : Ty tv d) = true) :
      BridgeFrag Γ (.unit : Term .val tv d n) .unit
  | pair {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {a b : Ty tv d}
      (hg : TyGood (.prod a b) = true) :
      BridgeFrag Γ v1 a → BridgeFrag Γ v2 b → BridgeFrag Γ (.pair v1 v2) (.prod a b)
  | inl {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d}
      (hg : TyGood (.sum a b) = true) :
      BridgeFrag Γ v a → BridgeFrag Γ (.inl v b) (.sum a b)
  | inr {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d}
      (hg : TyGood (.sum a b) = true) :
      BridgeFrag Γ v b → BridgeFrag Γ (.inr a v) (.sum a b)
  /-- The passive algebra token.  A *linear* token erases to `.linRes p`, which the machine only
      types as a capability cell, never as the token value — so the token must be droppable. -/
  | algPass {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId}
      {aid : AlgId} (hm : m.lower = .l0)
      (hg : TyGood (tv := tv) (d := d) (.algPass r m sig aid) = true) :
      BridgeFrag Γ (.algPass r m sig aid) (.algPass r m sig aid)
  /-- The active algebra token (same droppability side condition as `algPass`). -/
  | algAct {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality}
      {g : ProtoId} {ret : Ty tv d} {aid : AlgId} (hm : m.lower = .l0)
      (hg : TyGood (.algAct r m g ret aid) = true) :
      BridgeFrag Γ (.algAct r m g ret aid) (.algAct r m g ret aid)
  | val {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
      (hg : TyGood a = true) :
      BridgeFrag Γ v a → BridgeFrag Γ (.val v) a
  | letIn {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {e1 : Expr tv d n}
      {e2 : Expr tv (d + 1) (n + 1)} {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {m : Modality} (hda : TyDroppable a) (hg : TyGood b = true) :
      BridgeFrag Γ e1 a → BridgeFrag (Ctx.extend ⟨a.shiftR, m, []⟩ Γ.shiftR) e2 bBody →
      bBody.strengthen = some b → BridgeFrag Γ (.letIn e1 e2) b
  | split {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {e : Expr tv d (n + 2)}
      {a1 a2 b : Ty tv d} {m1 m2 : Modality}
      (hd1 : TyDroppable a1) (hd2 : TyDroppable a2) (hg : TyGood b = true) :
      BridgeFrag Γ v (.prod a1 a2) →
      BridgeFrag (Ctx.extend ⟨a2, m2, []⟩ (Ctx.extend ⟨a1, m1, []⟩ Γ)) e b →
      BridgeFrag Γ (.split v e) b
  | absurd {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
      (hg : TyGood a = true) :
      BridgeFrag Γ v .bot → BridgeFrag Γ (.absurd a v) a
  | endReg {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {k : Fin d} {e : Expr tv d n}
      {b : Ty tv d} (hg : TyGood b = true) :
      BridgeFrag (Ctx.cut k Γ) e b → BridgeFrag Γ (.endReg k e) b
  /-- Mutable-reference allocation.  The payload is stored behind `.ref 0 ·` in the single
      runtime region, which requires `r = .topReg`, `a.wfAt r = true`, `noPromptB a = true`, and
      a *plain* payload: `rRefNew` asks for a payload well formed at the interior bound `1`, and
      plainness (`rtOfP_eq_rtOf_of_plain`/`tyPlain_rtOf_wfB_zero`) is what turns the prompt
      translation of the payload into a bound-`0` type. -/
  | new {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v : Val tv d n} {a : Ty tv d}
      (hg : TyGood (.ref r Modality.aff a) = true) :
      BridgeFrag Γ v a → r = .topReg → a.wfAt r = true → noPromptB a = true →
      TyPlain a = true → BridgeFrag Γ (.refNew r v) (.ref r Modality.aff a)
  /-- Reading through a reference exposes the payload type.  Only an *affine* (`l0`) reference
      erases to `.ref p ·`; a linear one erases to `.linRes p` and is read by the store rules,
      not by `get`. -/
  | get {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {mRef : Modality}
      {v : Val tv d n} {a : Ty tv d} (hg : TyGood a = true) :
      BridgeFrag Γ v (.ref r mRef a) → mRef.lower = .l0 → noPromptB a = true →
      BridgeFrag Γ (.get v) a
  /-- Writing through a reference exposes the payload type on both sides. -/
  | replace {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v1 v2 : Val tv d n}
      {a : Ty tv d} (hg : TyGood a = true) :
      BridgeFrag Γ v1 (.ref r Modality.aff a) → BridgeFrag Γ v2 a → noPromptB a = true →
      BridgeFrag Γ (.replace v1 v2) a
  /-- Reborrowing is a *view* step: the erased value is unchanged, so it bridges exactly when the
      operand and result types erase identically. -/
  | reborrow {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r r' : Reg d} {m m' : Modality}
      {v : Val tv d n} {a : Ty tv d} (hg : TyGood (.ref r' m' a) = true) :
      BridgeFrag Γ v (.ref r m a) → EraseEq (.ref r m a) (.ref r' m' a) →
      BridgeFrag Γ (.reborrow r' m' v) (.ref r' m' a)
  | toDyn {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId}
      {aid : AlgId} {v : Val tv d n} {bRet : Ty tv d}
      (hg : TyGood (.ref r m (.dyn sig bRet)) = true) :
      BridgeFrag Γ v (.ref r m (.algPass r m sig aid)) →
      EraseEq (.ref r m (.algPass r m sig aid)) (.ref r m (.dyn sig bRet)) →
      BridgeFrag Γ (.toDyn sig v) (.ref r m (.dyn sig bRet))
  | withAlgPass {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {sig : SigId} {aid : AlgId} {vAlg : Val tv d n} {e : Expr tv d (n + 1)}
      {bRet : Ty tv d} (hg : TyGood bRet = true) :
      BridgeFrag Γ vAlg (.algPass rAlg m0 sig aid) →
      BridgeFrag (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ) e bRet →
      m0.lower = .l0 → BridgeFrag Γ (.withAlgPass r vAlg e) bRet
  /-- **Active algebra scoping.**  The body is typed under the prompt binder
      `.contP (.local 0) …`, which the translation renders as the runtime prompt the machine
      allocates; `rtOfP_shiftR`/`rtCtxP_promptBinder` transport the body's typing to the
      extended environment `Fin.cases p σ`. -/
  | withAlgAct {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {g : ProtoId} {q : StateId} {aid : AlgId} {vAlg : Val tv d n}
      {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d}
      (hg : TyGood bRet = true) :
      BridgeFrag Γ vAlg (.algAct rAlg m0 g bRet aid) →
      BridgeFrag (Ctx.extend ⟨.contP (.local 0) m0 g q, m0, []⟩ Γ.shiftR) e bBody →
      bBody.strengthen = some bRet → m0.lower = .l0 →
      BridgeFrag Γ (.withAlgAct r vAlg e) bRet
  /-- **Closures.**  A source `l0` closure erases to a *bound-`0`* closure of type
      `.arrow 0 (rtOf a) (rtOf b)`, so its domain and codomain must be *plain* (`TyPlain`:
      bound-`0` well formed and droppable) and its body must already be runtime-typable at bound
      `0` under the machine's filtered context.  That last obligation is the one condition a
      usage-free fragment cannot synthesise structurally (the body may contain linear
      sub-derivations, whose erasures need a positive bound), so — like the existing branch-cover
      `hcov` and single-use `hcont` — it is carried by the rule.  `CtxPlain`/`noRef` keep the
      body inside the reference- and prompt-free fragment. -/
  | lam {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {Γ_out : Ctx tv d (n + 1)}
      {r : Reg d} {m : Modality} {a b : Ty tv d} {e : Expr tv d (n + 1)}
      {hbody : Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ) e b Γ_out}
      (hg : TyGood (.arrow r m a b) = true)
      (hm : m.lower = .l0)
      (hpa : TyPlain a = true) (hpb : TyPlain b = true)
      (hplain : CtxPlain Γ) (hnoref : noRef e = true)
      (hb0 : ∀ (σ : Fin d → Nat) (ST : StoreTy),
        RTyping ST 0 (RCtx.extend (rtOf a) (RCtx.filterWf 0 (rtCtxP σ Γ))) (erase e) (rtOf b))
      (hcov : ∀ S : Store, CoverAll S (erase e))
      (hcont : ∀ k : ContId, contOcc k (erase e) = 0) :
      BridgeFrag Γ (.lam r m a e) (.arrow r m a b)
  /-- **Application.**  `rApp` types the argument at the arrow's erased domain, so the domain and
      codomain must be *plain* for the prompt translation to coincide with the arrow's erasure. -/
  | app {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {r : Reg d}
      {m : Modality} {a b : Ty tv d} (hg : TyGood b = true) :
      BridgeFrag Γ v1 (.arrow r m a b) → BridgeFrag Γ v2 a →
      TyPlain a = true → TyPlain b = true → BridgeFrag Γ (.app v1 v2) b
  /-- **Branching.**  `rCase` needs only `l0` binder checks, which every translated type
      satisfies.  The assignment-free branch cover is *not* generated structurally, so the two
      obligation-flow conditions of `CoverAll`'s `case` clause are carried by the rule (exactly
      the conditions `Proofs.MainSoundness.CoverAll` asks for). -/
  | case {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {e1 e2 : Expr tv d (n + 1)}
      {a1 a2 b : Ty tv d} {m1 m2 : Modality}
      (hd1 : TyDroppable a1) (hd2 : TyDroppable a2) (hg : TyGood b = true) :
      BridgeFrag Γ v (.sum a1 a2) → BridgeFrag (Ctx.extend ⟨a1, m1, []⟩ Γ) e1 b →
      BridgeFrag (Ctx.extend ⟨a2, m2, []⟩ Γ) e2 b →
      (∀ (S' : Store) (σ' : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ') (erase e1) →
          l ∈ termObligsσ S' σ' (erase v) ++ termObligsσ S' (liftOblig σ') (erase e2)) →
      (∀ (S' : Store) (σ' : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ') (erase e2) →
          l ∈ termObligsσ S' σ' (erase v) ++ termObligsσ S' (liftOblig σ') (erase e1)) →
      BridgeFrag Γ (.case v e1 e2) b
  /-- **Isomorphic recursion introduction** (`vRoll`).  Bridgeable only for a `μ`-body that does
      not mention its own type variable (`Ty.muFlat`), so that the one-step unfolding erases to
      the body itself (`rtOfP_instTV_eq`) and `rRoll` applies. -/
  | roll {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v : Val tv d n}
      {body : Ty (tv + 1) d} (hg : TyGood (.mu body) = true) :
      BridgeFrag Γ v (body.instTV (.mu body)) → Ty.muFlat body = true →
      BridgeFrag Γ (.roll body v) (.mu body)
  /-- **Isomorphic recursion elimination** (`tUnroll`), under the same non-recursiveness
      side condition. -/
  | unroll {tv : Nat} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {body : Ty (tv + 1) d}
      {e : Expr tv d (n + 1)} {b : Ty tv d} {m : Modality}
      (hgu : TyDroppable (body.instTV (.mu body))) (hg : TyGood b = true) :
      BridgeFrag Γ v (.mu body) → BridgeFrag (Ctx.extend ⟨body.instTV (.mu body), m, []⟩ Γ) e b →
      Ty.muFlat body = true → BridgeFrag Γ (.unroll v e) b


/-! ## 4. Side-condition fragment for real `Typing` erasure

`SupportedTy`, `SupportedCtx`, and `SupportedFrag` are pure structural side conditions paired
with a real `Typing Δ Γ t a Ω` derivation (unlike `BridgeFrag`, they never replace `Typing`):
they exclude unsupported constructs (polymorphism, full borrows, `reborrow`/`toDyn`/
`splitRef`/`caseRef`/`projRef`/`absurd`), enforce `Ty.muFlat` on `μ`, `recOk` on `fix`,
`noPromptB` on `refNew` payloads, and `CoverAll`/single-use discipline on `case` and `lam`.
-/

/-- Monomorphic, non-polymorphic source types whose modalities and regions erase faithfully. -/
def SupportedTy {tv d : Nat} (Δ : TyEnv tv) : Ty tv d → Bool
  | .var _              => false
  | .unit               => true
  | .bot                => true
  | .prod a b           => SupportedTy Δ a && SupportedTy Δ b
  | .sum a b            => SupportedTy Δ a && SupportedTy Δ b
  | .mu body            => body.muFlat && SupportedTy (Δ.extendTy .type) body
  | .arrow r m a b      =>
      a.wfAt r && b.wfAt r &&
      (if m.lower == .l1 then m.upper == .u1 else Reg.le .topReg r) &&
      (if m.lower == .l0 then TyPlain a && TyPlain b else true) &&
      SupportedTy Δ a && SupportedTy Δ b
  | .forallTy _ _       => false
  | .forallReg _ _ _ _  => false
  | .forallMod _ _ _    => false
  | .forallSig _ _      => false
  | .algPass _ m _ _    => m.lower == .l0 || m.upper == .u1
  | .algAct _ m _ ret _ => (m.lower == .l0 || m.upper == .u1) && SupportedTy Δ ret
  | .dyn _ _            => false
  | .ref r m a          => a.wfAt r && (m.lower == .l0 || m.upper == .u1) && SupportedTy Δ a
  | .contP _ m _ _      => m.lower == .l0 || m.upper == .u1
  | .contD _ m _ _ ret  => m.lower == .l1 && m.upper == .u1 && SupportedTy Δ ret

/-- Every binding in `Γ` has a supported type, is affine-linear (`≤ u1`) whenever its intrinsic
    type modality is `l1`, and carries no active borrow loans. -/
def SupportedCtx {tv d n : Nat} (Δ : TyEnv tv) (Γ : Ctx tv d n) : Prop :=
  ∀ x : Fin n,
    SupportedTy Δ (Γ.get x).ty = true ∧
    ((tyMod Δ (Γ.get x).ty).lower = .l1 → Upper.le (Γ.get x).mod.upper .u1 = true) ∧
    (Γ.get x).loans = []

/-- Structural side-condition predicate paired with `Typing Δ Γ_in t a Γ_out` for the Layer 2 → Layer 1
    erasure bridge (`erase_preserves_typing`, `typing_implies_config_typing_lin_cov`). -/
inductive SupportedFrag : {tv : Nat} → TyEnv tv → {d n : Nat} → Ctx tv d n →
    {s : TermSort} → Term s tv d n → Ty tv d → Prop where
  | var {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} (x : Fin n) :
      SupportedCtx Δ Γ → SupportedFrag Δ Γ (.var x) (Γ.get x).ty
  | unit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} :
      SupportedCtx Δ Γ → SupportedFrag Δ Γ (.unit : Term .val tv d n) .unit
  | pair {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v1 v2 : Val tv d n} {a b : Ty tv d} :
      SupportedFrag Δ Γ v1 a → SupportedFrag Δ Γ v2 b →
      SupportedFrag Δ Γ (.pair v1 v2) (.prod a b)
  | inl {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {a b : Ty tv d} :
      SupportedFrag Δ Γ v a → SupportedTy Δ b = true →
      SupportedFrag Δ Γ (.inl v b) (.sum a b)
  | inr {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {a b : Ty tv d} :
      SupportedFrag Δ Γ v b → SupportedTy Δ a = true →
      SupportedFrag Δ Γ (.inr a v) (.sum a b)
  | algPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId} :
      m.lower = .l0 →
      SupportedCtx Δ Γ → SupportedTy Δ (.algPass r m sig aid) = true →
      SupportedFrag Δ Γ (.algPass r m sig aid) (.algPass r m sig aid)
  | algAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {m : Modality} {g : ProtoId} {ret : Ty tv d} {aid : AlgId} :
      m.lower = .l0 →
      SupportedCtx Δ Γ → SupportedTy Δ (.algAct r m g ret aid) = true →
      SupportedFrag Δ Γ (.algAct r m g ret aid) (.algAct r m g ret aid)
  | val {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {a : Ty tv d} :
      SupportedFrag Δ Γ v a → SupportedFrag Δ Γ (.val v) a
  | letIn {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {e1 : Expr tv d n} {e2 : Expr tv (d + 1) (n + 1)}
      {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d} :
      SupportedFrag Δ Γ e1 a →
      SupportedTy Δ a = true →
      ((tyMod Δ a).lower = .l1 → Upper.le (tyMod Δ a).upper .u1 = true) →
      SupportedFrag Δ (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ.shiftR) e2 bBody →
      bBody.strengthen = some b →
      SupportedFrag Δ Γ (.letIn e1 e2) b
  | split {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {e : Expr tv d (n + 2)} {a1 a2 b : Ty tv d} :
      SupportedFrag Δ Γ v (.prod a1 a2) →
      SupportedTy Δ a1 = true → SupportedTy Δ a2 = true →
      ((tyMod Δ a1).lower = .l1 → Upper.le (tyMod Δ a1).upper .u1 = true) →
      ((tyMod Δ a2).lower = .l1 → Upper.le (tyMod Δ a2).upper .u1 = true) →
      SupportedFrag Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ)) e b →
      SupportedFrag Δ Γ (.split v e) b
  | endReg {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {k : Fin d} {e : Expr tv d n} {b : Ty tv d} :
      SupportedFrag Δ (Ctx.cut k Γ) e b →
      SupportedFrag Δ Γ (.endReg k e) b
  | new {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {v : Val tv d n} {a : Ty tv d} :
      r = .topReg → noPromptB a = true → SupportedTy Δ a = true →
      SupportedFrag Δ Γ v a →
      SupportedFrag Δ Γ (.refNew r v) (.ref r Modality.aff a)
  | get {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {mRef : Modality} {v : Val tv d n} {a : Ty tv d} :
      mRef.lower = .l0 →
      (∀ z : Fin n, (tyMod Δ (Γ.get z).ty).lower = .l1 → oblCount (erase v) z = 0) →
      SupportedFrag Δ Γ v (.ref r mRef a) →
      SupportedFrag Δ Γ (.get v) a
  | replace {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {v1 v2 : Val tv d n} {a : Ty tv d} :
      SupportedFrag Δ Γ v1 (.ref r Modality.aff a) →
      SupportedFrag Δ Γ v2 a →
      SupportedFrag Δ Γ (.replace v1 v2) a
  | withAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r rAlg : Reg d} {m0 : Modality} {sig : SigId} {aid : AlgId}
      {vAlg : Val tv d n} {e : Expr tv d (n + 1)} {bRet : Ty tv d} :
      m0.lower = .l0 →
      SupportedFrag Δ Γ vAlg (.algPass rAlg m0 sig aid) →
      SupportedFrag Δ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ) e bRet →
      SupportedFrag Δ Γ (.withAlgPass r vAlg e) bRet
  | withAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r rAlg : Reg d} {m0 : Modality} {g : ProtoId} {q : StateId} {aid : AlgId}
      {vAlg : Val tv d n} {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d} :
      m0.lower = .l0 →
      SupportedFrag Δ Γ vAlg (.algAct rAlg m0 g bRet aid) →
      SupportedFrag Δ (Ctx.extend ⟨.contP (.local 0) m0 g q, m0, []⟩ Γ.shiftR) e bBody →
      bBody.strengthen = some bRet →
      SupportedFrag Δ Γ (.withAlgAct r vAlg e) bRet
  | lam {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {m : Modality} {a b : Ty tv d} {e : Expr tv d (n + 1)} :
      SupportedCtx Δ Γ →
      SupportedTy Δ (.arrow r m a b) = true →
      (m.lower = .l0 → r = .topReg ∧ CtxPlain Γ ∧ noRef e = true ∧
        (∀ z : Fin n, (tyMod Δ (Γ.get z).ty).lower = .l1 → oblCount (erase e) z.succ = 0)) →
      (m.lower = .l1 → m.upper = .u1 ∧
        (∀ z : Fin n, (Γ.get z).ty.wfAt r = true ∧ noPromptB (Γ.get z).ty = true)) →
      ((Modality.meet (tyMod Δ a) m).lower = .l1 →
        Upper.le (Modality.meet (tyMod Δ a) m).upper .u1 = true) →
      SupportedFrag Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ) e b →
      SupportedFrag Δ Γ (.lam r m a e) (.arrow r m a b)
  | app {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v1 v2 : Val tv d n} {r : Reg d} {m : Modality} {a b : Ty tv d} :
      SupportedFrag Δ Γ v1 (.arrow r m a b) →
      SupportedFrag Δ Γ v2 a →
      SupportedFrag Δ Γ (.app v1 v2) b
  | case {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {e1 e2 : Expr tv d (n + 1)} {a1 a2 b : Ty tv d} :
      SupportedFrag Δ Γ v (.sum a1 a2) →
      SupportedTy Δ a1 = true → SupportedTy Δ a2 = true →
      ((tyMod Δ a1).lower = .l1 → Upper.le (tyMod Δ a1).upper .u1 = true) →
      ((tyMod Δ a2).lower = .l1 → Upper.le (tyMod Δ a2).upper .u1 = true) →
      SupportedFrag Δ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ) e1 b →
      SupportedFrag Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ) e2 b →
      (∀ z : Fin n,
        (0 < oblCount (erase e1) z.succ → 0 < oblCount (erase v) z + oblCount (erase e2) z.succ) ∧
        (0 < oblCount (erase e2) z.succ → 0 < oblCount (erase v) z + oblCount (erase e1) z.succ)) →
      (∀ z : Fin n, (tyMod Δ (Γ.get z).ty).lower = .l1 →
        oblCount (erase e1) z.succ = 0 ∧ oblCount (erase e2) z.succ = 0) →
      SupportedFrag Δ Γ (.case v e1 e2) b
  | roll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {body : Ty (tv + 1) d} :
      SupportedFrag Δ Γ v (body.instTV (.mu body)) →
      Ty.muFlat body = true →
      SupportedTy Δ (.mu body) = true →
      SupportedFrag Δ Γ (.roll body v) (.mu body)
  | unroll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {body : Ty (tv + 1) d} {e : Expr tv d (n + 1)} {b : Ty tv d} :
      SupportedFrag Δ Γ v (.mu body) →
      Ty.muFlat body = true →
      SupportedTy Δ (.mu body) = true →
      ((tyMod Δ (body.instTV (.mu body))).lower = .l1 →
        Upper.le (tyMod Δ (body.instTV (.mu body))).upper .u1 = true) →
      SupportedFrag Δ (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ) e b →
      SupportedFrag Δ Γ (.unroll v e) b
  | fix {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {v : Val tv d n} {a : Ty tv d} :
      SupportedFrag Δ Γ v (.arrow .topReg Modality.any a a) →
      (rtOf a).recOk = true →
      a.wfAt .topReg = true →
      noPromptB a = true →
      (∀ z : Fin n, (tyMod Δ (Γ.get z).ty).lower = .l1 → oblCount (erase v) z = 0) →
      SupportedFrag Δ Γ (.fix v) a
  | resume {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {mK : Modality} {g : ProtoId} {qD : StateId}
      {vK v : Val tv d n} {pay bRet : Ty tv d} {beta : ActionId} :
      mK.lower = .l1 →
      SupportedFrag Δ Γ vK (.contD r mK g qD bRet) →
      SupportedFrag Δ Γ v pay →
      (∀ σ : Fin d → Nat, rtOfP σ bRet = .unit) →
      (∀ σ : Fin d → Nat, rtOfP σ pay = .unit) →
      SupportedFrag Δ Γ (.resume vK beta v) bRet

end Irinquia
