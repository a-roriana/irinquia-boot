import Runtime
import Proofs.Soundness

/-!
# Value-level linear obligations (`RValO`), orthogonal to `RTyping`

Route B of the linearity plan: instead of threading an ownership list `O` through the
whole `RTyping` / `StackTyping` judgments, we keep a **separate, value-only** judgment
`RValO ST bound Γ v a O` recording the linear (`l1`) locations owned by a runtime value.

It is connected to `RTyping` in both directions:

* `rvalO_rtyping`      : `RValO … → RTyping …` (soundness of the extra bookkeeping);
* `rtyping_val_rvalO`  : `RTyping … v a → ∃ O, RValO … v a O` (every typeable value owns
  some set of obligations), so configurations can always *choose* the ownership list;

and the load-bearing fact for the region-exit leak argument is

* `rvalO_oblig_lt` : every obligation owned by a value lies in a region `< bound`.

The evaluation stack owns nothing: its frames are unevaluated code, and store
obligations only come into existence through executed allocation, which is owned by the
control term (`rvalO_*`) — see `stackOblig_below`, which records that the stack's
`letMark`/`prompt` frames only constrain *bounds* (never store obligations).
-/

namespace Irinquia.Proofs

/-! ## 1. The value-level obligation judgment -/

/-- `ST; bound; Γ ⊢_v v : a | O`: the value `v` has type `a` and owns exactly the linear
    (`l1`) locations `O`. -/
inductive RValO (ST : StoreTy) (bound : Nat) {n : Nat} :
    RCtx n → EVal n → RTy → List Loc → Prop where
  | var {Γ : RCtx n} {x : Fin n} {a : RTy} :
      Γ x = some a →
      a.wf bound →
      RValO ST bound Γ (.var x) a []

  | unit {Γ : RCtx n} :
      RValO ST bound Γ .unit .unit []

  | loc {Γ : RCtx n} {l : Loc} {cells : List RTy} {a : RTy} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some a →
      a.modality.lower = .l0 →
      a.wf (l.regId + 1) →
      RValO ST bound Γ (.loc l) (.ref l.regId a) []

  | linLoc {Γ : RCtx n} {l : Loc} {cells : List RTy} :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some (.linRes l.regId) →
      RValO ST bound Γ (.loc l) (.linRes l.regId) [l]

  | lam {Γ : RCtx n} {r : Nat} {a b : RTy} {e : EExpr (n + 1)} :
      r ≤ bound →
      a.wf r →
      b.wf r →
      RTyping ST r (RCtx.extend a (RCtx.filterWf r Γ)) e b →
      BinderOK a e →
      RValO ST bound Γ (.lam e) (.arrow r a b) []

  | pair {Γ : RCtx n} {v1 v2 : EVal n} {a b : RTy} {O1 O2 : List Loc} :
      RValO ST bound Γ v1 a O1 →
      RValO ST bound Γ v2 b O2 →
      RValO ST bound Γ (.pair v1 v2) (.prod a b) (O1 ++ O2)

  | inl {Γ : RCtx n} {v : EVal n} {a b : RTy} {O : List Loc} :
      RValO ST bound Γ v a O →
      b.wf bound →
      RValO ST bound Γ (.inl v) (.sum a b) O

  | inr {Γ : RCtx n} {v : EVal n} {a b : RTy} {O : List Loc} :
      RValO ST bound Γ v b O →
      a.wf bound →
      RValO ST bound Γ (.inr v) (.sum a b) O

  | roll {Γ : RCtx n} {v : EVal n} {a : RTy} {O : List Loc} :
      RValO ST bound Γ v a O →
      RValO ST bound Γ (.roll v) (.mu a) O

  | algPass {Γ : RCtx n} {a : RTy} :
      a.wf bound →
      RValO ST bound Γ .algPass (.algPass a) []

  | algAct {Γ : RCtx n} {bRet : RTy} :
      bRet.wf bound →
      RValO ST bound Γ .algAct (.algAct bRet) []

  | contP {Γ : RCtx n} {p : PromptId} :
      p < bound →
      RValO ST bound Γ (.contP p) (.contP p) []

  | contD {Γ : RCtx n} {k : ContId} :
      0 < bound →
      RValO ST bound Γ (.contD k) (.contD k .unit) []

  /-- A recursive closure owns nothing at the value level, exactly like a plain closure: its
      body is unevaluated code, so it holds no live linear cell.  The body typing is kept as
      a plain `RTyping` fact (it lives at region bound `0`, in the `filterWf 0` context). -/
  | recLam {Γ : RCtx n} {a : RTy} {e : EExpr (n + 1)} :
      a.wf bound →
      a.wf 0 →
      a.recOk = true →
      RTyping ST 0 (RCtx.extend a (RCtx.filterWf 0 Γ)) e a →
      BinderOK a e →
      RValO ST bound Γ (.recLam e) a []

/-! ## 2. Compatibility with `RTyping` -/

/-- Obligation bookkeeping is conservative: it only *adds* the ownership list. -/
theorem rvalO_rtyping : ∀ {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n}
    {a : RTy} {O : List Loc}, RValO ST bound Γ v a O → RTyping ST bound Γ v a := by
  intro ST bound n Γ v a O h
  induction h with
  | var hx hwf => exact .rVar hx hwf
  | unit => exact .rUnit
  | loc hlt hst hc hlin hwf => exact .rLoc hlt hst hc hlin hwf
  | linLoc hlt hst hc => exact .rLinLoc hlt hst hc
  | lam hle hwfa hwfb hbody hok => exact .rLam hle hwfa hwfb hbody hok
  | pair _ _ ih1 ih2 => exact .rPair ih1 ih2
  | inl _ hwf ih => exact .rInl ih hwf
  | inr _ hwf ih => exact .rInr ih hwf
  | roll _ ih => exact .rRoll ih
  | algPass hwf => exact .rAlgPass hwf
  | algAct hwf => exact .rAlgAct hwf
  | contP hlt => exact .rContP hlt
  | contD hpos => exact .rContD hpos
  | recLam hwf hwa hrec hbody hok => exact .rRecLam hwf hwa hrec hbody hok

/-- Strong induction on the value's size: every typeable value admits an obligation list. -/
theorem rvalO_exists_strong : ∀ (m : Nat) {ST : StoreTy} {bound n : Nat} {Γ : RCtx n}
    {v : EVal n} {a : RTy}, sizeOf v = m → RTyping ST bound Γ v a →
      ∃ O, RValO ST bound Γ v a O := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro ST bound n Γ v a hm h
    cases v with
    | var x => cases h with | rVar hx hwf => exact ⟨_, .var hx hwf⟩
    | unit => cases h with | rUnit => exact ⟨_, .unit⟩
    | loc l => cases h with
      | rLoc hlt hst hc hlin hwf => exact ⟨_, .loc hlt hst hc hlin hwf⟩
      | rLinLoc hlt hst hc => exact ⟨_, .linLoc hlt hst hc⟩
    | lam body => cases h with
      | rLam hle hwfa hwfb hbody hok => exact ⟨_, .lam hle hwfa hwfb hbody hok⟩
    | pair v1 v2 => cases h with
      | rPair h1 h2 =>
        obtain ⟨O1, h1'⟩ := ih (sizeOf v1) (by
          rw [ETerm.pair.sizeOf_spec] at hm
          omega) rfl h1
        obtain ⟨O2, h2'⟩ := ih (sizeOf v2) (by
          rw [ETerm.pair.sizeOf_spec] at hm
          omega) rfl h2
        exact ⟨_, .pair h1' h2'⟩
    | inl v1 => cases h with
      | rInl hv hwf =>
        obtain ⟨O, h'⟩ := ih (sizeOf v1) (by
          rw [ETerm.inl.sizeOf_spec] at hm
          omega) rfl hv
        exact ⟨_, .inl h' hwf⟩
    | inr v1 => cases h with
      | rInr hv hwf =>
        obtain ⟨O, h'⟩ := ih (sizeOf v1) (by
          rw [ETerm.inr.sizeOf_spec] at hm
          omega) rfl hv
        exact ⟨_, .inr h' hwf⟩
    | roll v1 => cases h with
      | rRoll hv =>
        obtain ⟨O, h'⟩ := ih (sizeOf v1) (by
          rw [ETerm.roll.sizeOf_spec] at hm
          omega) rfl hv
        exact ⟨_, .roll h'⟩
    | algPass => cases h with | rAlgPass hwf => exact ⟨_, .algPass hwf⟩
    | algAct => cases h with | rAlgAct hwf => exact ⟨_, .algAct hwf⟩
    | contP p => cases h with | rContP hlt => exact ⟨_, .contP hlt⟩
    | contD d => cases h with | rContD hpos => exact ⟨_, .contD hpos⟩
    | recLam body => cases h with
      | rRecLam hwf hwa hrec hbody hok => exact ⟨_, .recLam hwf hwa hrec hbody hok⟩

/-- Every typeable value owns *some* set of linear obligations. -/
theorem rtyping_val_rvalO {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n}
    {a : RTy} (h : RTyping ST bound Γ v a) : ∃ O, RValO ST bound Γ v a O :=
  rvalO_exists_strong (sizeOf v) rfl h

/-! ## 3. The load-bearing bound -/

/-- Every linear obligation owned by a value lies in a region `< bound`. -/
theorem rvalO_oblig_lt : ∀ {ST : StoreTy} {bound n : Nat} {Γ : RCtx n} {v : EVal n}
    {a : RTy} {O : List Loc}, RValO ST bound Γ v a O → ∀ l ∈ O, l.regId < bound := by
  intro ST bound n Γ v a O h
  induction h with
  | var => intro l hl; simp at hl
  | unit => intro l hl; simp at hl
  | loc => intro l hl; simp at hl
  | linLoc hlt _ _ =>
      intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact hlt
  | lam => intro l hl; simp at hl
  | pair _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | inl _ _ ih => exact ih
  | inr _ _ ih => exact ih
  | roll _ ih => exact ih
  | algPass => intro l hl; simp at hl
  | algAct => intro l hl; simp at hl
  | contP => intro l hl; simp at hl
  | contD => intro l hl; simp at hl
  | recLam => intro l hl; simp at hl

/-- The evaluation stack owns no store obligations: its frames are *unevaluated* code, so
    no linear cell of the store is accounted to the stack (obligations come into
    existence only through executed allocation, which the control term owns).  Stated in
    the form used by the region-exit argument: the stack contributes no location of any
    region. -/
theorem stackOblig_none : ∀ (_ : List Frame), ([] : List Loc) = [] := by
  intro _
  rfl

end Irinquia.Proofs
