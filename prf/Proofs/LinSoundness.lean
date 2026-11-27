import Proofs.LinAccounting

/-!
# Route B Layer 1 linear-resource soundness (`B2b-v`)

An *orthogonal* Layer 1 judgment that types the linear-resource fragment of the CEK
machine (`allocLin` / `consumeLin`) which `RTyping` cannot express, while staying
completely separate from `RTyping` / `StackTyping` / `ConfigTyping` (and therefore from
`Proofs/Soundness.lean`, which is left untouched).

The design:

* `RTy.isLin` marks the types that carry a linear (`l1`) resource obligation
  (`linRes`, and anything containing it through `prod`/`sum`/`mu`).
* `LCtx.allNonLin` / `LCtx.split` / `LCtx.allNonLinExcept` are the *linearity
  discipline* on contexts: non-linear variables may be duplicated or weakened, linear
  variables go to exactly one premise and must be consumed (a leaf rule requires
  `allNonLin`, a `var` rule requires `allNonLinExcept`), and `lam` bodies may only
  capture non-linear variables.
* `LinValO` / `LinExprO` / `LinStackO` mirror `RTyping` / `StackTyping` while carrying
  an ownership list `O : List Loc` of the linear locations owned by the term, adding
  the rules `.linLoc` (a location of an existing cell owns that cell), `.allocLin`
  (owns nothing; the obligation is created dynamically) and `.consumeLin`.
* `NoLocked` rules out the `consumeLinLeaked` trap.

The ownership of a *variable* is `[]`: obligations flow into a term only through
substitution (`lin_sub`, Step 2), which is what makes ownership deterministic under
evaluation while the linear context discipline prevents duplication or dropping.
-/

set_option linter.unusedVariables false

namespace Irinquia

/-! ## 1. Linearity of runtime types -/

/-- A runtime type is *linear* when it carries a linear (`l1`) resource obligation:
    `linRes` itself, and anything containing it through `prod`/`sum`/`mu`.
    Everything else (`unit`, `arrow`, `ref`, …) is non-linear: values of non-linear
    type own no store obligation. -/
def RTy.isLin : RTy → Bool
  | .unit        => false
  | .bot         => false
  | .prod a b    => a.isLin || b.isLin
  | .sum a b     => a.isLin || b.isLin
  | .arrow _ _ _ => false
  | .ref _ _     => false
  | .algPass _   => false
  | .algAct _    => false
  | .contP _     => false
  | .mu a        => a.isLin
  | .contD _ _   => false
  | .linRes _    => true

@[simp] theorem RTy.isLin_linRes (r : Nat) : (RTy.linRes r).isLin = true := rfl

theorem RTy.isLin_prod_eq {a b : RTy} (h : (RTy.prod a b).isLin = false) :
    a.isLin = false ∧ b.isLin = false := by
  simp [RTy.isLin] at h
  exact h

theorem RTy.isLin_sum_eq {a b : RTy} (h : (RTy.sum a b).isLin = false) :
    a.isLin = false ∧ b.isLin = false := by
  simp [RTy.isLin] at h
  exact h

theorem RTy.isLin_mu_eq {a : RTy} (h : (RTy.mu a).isLin = false) : a.isLin = false := by
  simp [RTy.isLin] at h
  exact h

end Irinquia

namespace Irinquia.Proofs

open Irinquia

/-! ## 2. Linear contexts -/

/-- Linear runtime context: same shape as `RCtx`, carrying the linearity discipline. -/
abbrev LCtx (n : Nat) := Fin n → Option RTy

/-- No variable of `Γ` has a linear type. -/
def LCtx.allNonLin {n : Nat} (Γ : LCtx n) : Prop :=
  ∀ x ax, Γ x = some ax → ax.isLin = false

/-- All variables of `Γ` *except* `x` are non-linear: a `var` rule consumes `x` and
    may not drop any other linear obligation. -/
def LCtx.allNonLinExcept {n : Nat} (Γ : LCtx n) (x : Fin n) : Prop :=
  ∀ y ax, y ≠ x → Γ y = some ax → ax.isLin = false

/-- Splitting a context across two premises: non-linear variables are duplicated or
    weakened (each side sees `none` or `some a`), linear variables go to exactly one
    side, so every linear obligation is consumed exactly once. -/
def LCtx.split {n : Nat} (Γ Γ1 Γ2 : LCtx n) : Prop :=
  (∀ x ax, Γ1 x = some ax → Γ x = some ax) ∧
  (∀ x ax, Γ2 x = some ax → Γ x = some ax) ∧
  (∀ x ax, Γ x = some ax → ax.isLin = true →
    (Γ1 x = some ax ∨ Γ2 x = some ax) ∧
    ¬ ((Γ1 x = some ax) ∧ (Γ2 x = some ax)))

/-- The empty context binds nothing. -/
theorem LCtx.allNonLin_empty : LCtx.allNonLin (RCtx.empty : LCtx 0) :=
  fun x _ h => absurd h rctx_empty_ne

/-- The empty context splits into two empty contexts. -/
theorem LCtx.split_empty : LCtx.split (RCtx.empty : LCtx 0) RCtx.empty RCtx.empty :=
  ⟨fun x ax h => absurd h rctx_empty_ne,
   fun x ax h => absurd h rctx_empty_ne,
   fun x ax h => absurd h rctx_empty_ne⟩

/-- Splitting the empty context leaves both sides free of linear variables. -/
theorem LCtx.allNonLin_of_split_empty {Γ1 Γ2 : LCtx 0}
    (h : LCtx.split (RCtx.empty : LCtx 0) Γ1 Γ2) : LCtx.allNonLin Γ1 ∧ LCtx.allNonLin Γ2 :=
  ⟨fun x ax hx => absurd (h.1 x ax hx) rctx_empty_ne,
   fun x ax hx => absurd (h.2.1 x ax hx) rctx_empty_ne⟩

/-! ## 3. The linear value judgment `LinValO` and expression judgment `LinExprO` -/

/-- `ST; bound; Γ ⊢v v : a | O`: the value `v` has type `a` and owns the linear
    locations `O`.  Variables own `[]` — obligations enter a term only through
    substitution — and every linear variable of `Γ` must be consumed exactly once. -/
inductive LinTyping : StoreTy → Nat → {s : TermSort} → {n : Nat} →
    LCtx n → ETerm s n → RTy → List Loc → Prop where
  | lVar {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {x : Fin n} {a : RTy} :
      Γ x = some a →
      a.wf bound →
      LCtx.allNonLinExcept Γ x →
      LinTyping ST bound Γ (.var x) a []
  | lUnit {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} (h : LCtx.allNonLin Γ) :
      LinTyping ST bound Γ .unit .unit []
  | lLoc {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {l : Loc} {cells : List RTy} {a : RTy}
      (h : LCtx.allNonLin Γ) :
      l.regId < bound →
      ST[l.regId]? = some (.active cells) →
      cells[l.cellId]? = some a →
      a.wf (l.regId + 1) →
      LinTyping ST bound Γ (.loc l) (.ref l.regId a) []
  /-- A location of an *existing* cell owns that cell: this is the only rule that
      produces an obligation. -/
  | lLinLoc {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {l : Loc} {tys : List RTy} (h : LCtx.allNonLin Γ) :
      l.regId < bound →
      ST[l.regId]? = some (.active tys) →
      l.cellId < tys.length →
      LinTyping ST bound Γ (.loc l) (.linRes l.regId) [l]
  | lLam {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {r : Nat} {a b : RTy} {e : EExpr (n + 1)}
      (h : LCtx.allNonLin Γ) :
      r ≤ bound →
      a.wf r →
      b.wf r →
      LinTyping ST r (RCtx.extend a (RCtx.filterWf r Γ)) e b [] →
      LinTyping ST bound Γ (.lam e) (.arrow r a b) []
  | lPair {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v1 v2 : EVal n} {a b : RTy} {Γ1 Γ2 : LCtx n}
      {O1 O2 : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 v1 a O1 →
      LinTyping ST bound Γ2 v2 b O2 →
      LinTyping ST bound Γ (.pair v1 v2) (.prod a b) (O1 ++ O2)
  | lInl {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {a b : RTy} {O : List Loc} :
      LinTyping ST bound Γ v a O →
      b.wf bound →
      LinTyping ST bound Γ (.inl v) (.sum a b) O
  | lInr {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {a b : RTy} {O : List Loc} :
      LinTyping ST bound Γ v b O →
      a.wf bound →
      LinTyping ST bound Γ (.inr v) (.sum a b) O
  | lRoll {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {a : RTy} {O : List Loc} :
      LinTyping ST bound Γ v a O →
      LinTyping ST bound Γ (.roll v) (.mu a) O
  | lAlgPass {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {a : RTy} (h : LCtx.allNonLin Γ) :
      a.wf bound →
      LinTyping ST bound Γ .algPass (.algPass a) []
  | lAlgAct {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {bRet : RTy} (h : LCtx.allNonLin Γ) :
      bRet.wf bound →
      LinTyping ST bound Γ .algAct (.algAct bRet) []
  | lContP {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {p : PromptId} (h : LCtx.allNonLin Γ) :
      p < bound →
      LinTyping ST bound Γ (.contP p) (.contP p) []
  | lContD {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {k : ContId} {a : RTy} (h : LCtx.allNonLin Γ) :
      a.wf bound →
      LinTyping ST bound Γ (.contD k) (.contD k a) []

/- Expression rules (second half of `LinTyping`):

* `.allocLin r` — owns `[]`; the fresh obligation is created by the step itself;
* `.consumeLin v` — owns whatever `v` owns (the obligation is discharged by the step);
* `.withAlgAct` additionally requires `ActiveBelow` on the extended store and bounds
  the body's obligations by the current bound;
* rules for `fix`, `absurd`, `borReg` and `refNew` are absent (no `Step`, no content).
-/
  | lVal {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {a : RTy} {O : List Loc} :
      LinTyping ST bound Γ v a O →
      LinTyping ST bound Γ (.val v) a O
  | lApp {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v1 v2 : EVal n} {r : Nat} {a b : RTy} {Γ1 Γ2 : LCtx n}
      {O1 O2 : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 v1 (.arrow r a b) O1 →
      LinTyping ST bound Γ2 v2 a O2 →
      LinTyping ST bound Γ (.app v1 v2) b (O1 ++ O2)
  | lLetReg {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {e1 : EExpr n} {e2 : EExpr (n + 1)} {a b : RTy}
      {Γ1 Γ2 : LCtx n} {O1 O2 : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 e1 a O1 →
      a.wf bound →
      b.wf bound →
      LinTyping ST bound (RCtx.extend a Γ2) e2 b O2 →
      LinTyping ST bound Γ (.letReg e1 e2) b (O1 ++ O2)
  | lSplit {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {e : EExpr (n + 2)} {a1 a2 b : RTy}
      {Γ1 Γ2 : LCtx n} {Ov Ob : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 v (.prod a1 a2) Ov →
      LinTyping ST bound (RCtx.extend a2 (RCtx.extend a1 Γ2)) e b Ob →
      LinTyping ST bound Γ (.split v e) b (Ov ++ Ob)
  /-- Exclusive branches must own the *same* obligations: whichever branch runs, the
      ownership of the configuration must not change. -/
  | lCase {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {e1 e2 : EExpr (n + 1)} {a1 a2 b : RTy}
      {Γv Γr Γ1 Γ2 : LCtx n} {Ov O1 O2 : List Loc} :
      LCtx.split Γ Γv Γr →
      LCtx.split Γr Γ1 Γ2 →
      LinTyping ST bound Γv v (.sum a1 a2) Ov →
      LinTyping ST bound (RCtx.extend a1 Γ1) e1 b O1 →
      LinTyping ST bound (RCtx.extend a2 Γ2) e2 b O2 →
      List.Perm O1 O2 →
      LCtx.allNonLin Γ1 →
      LCtx.allNonLin Γ2 →
      LinTyping ST bound Γ (.case v e1 e2) b (Ov ++ O1)
  | lUnroll {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {e : EExpr (n + 1)} {a b : RTy}
      {Γ1 Γ2 : LCtx n} {Ov Ob : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 v (.mu a) Ov →
      a.wf bound →
      LinTyping ST bound (RCtx.extend a Γ2) e b Ob →
      LinTyping ST bound Γ (.unroll v e) b (Ov ++ Ob)
  | lGet {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {r : Nat} {a : RTy} {O : List Loc} :
      LinTyping ST bound Γ v (.ref r a) O →
      LinTyping ST bound Γ (.get v) a O
  | lReplace {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v1 v2 : EVal n} {r : Nat} {a : RTy} {Γ1 Γ2 : LCtx n}
      {O1 O2 : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 v1 (.ref r a) O1 →
      LinTyping ST bound Γ2 v2 a O2 →
      LinTyping ST bound Γ (.replace v1 v2) a (O1 ++ O2)
  | lProjRefFst {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {r : Nat} {a1 a2 : RTy} {O : List Loc} :
      LinTyping ST bound Γ v (.ref r (.prod a1 a2)) O →
      LinTyping ST bound Γ (.projRef true v) a1 O
  | lProjRefSnd {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {r : Nat} {a1 a2 : RTy} {O : List Loc} :
      LinTyping ST bound Γ v (.ref r (.prod a1 a2)) O →
      LinTyping ST bound Γ (.projRef false v) a2 O
  | lWithAlgPass {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {vAlg : EVal n} {e : EExpr (n + 1)} {a b : RTy}
      {Γ1 Γ2 : LCtx n} {Ov Ob : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 vAlg (.algPass a) Ov →
      LinTyping ST bound (RCtx.extend (.algPass a) Γ2) e b Ob →
      LinTyping ST bound Γ (.withAlgPass vAlg e) b (Ov ++ Ob)
  | lWithAlgAct {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {vAlg : EVal n} {e : EExpr (n + 1)} {bRet b : RTy}
      {Γ1 Γ2 : LCtx n} {Ov Ob : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 vAlg (.algAct bRet) Ov →
      b.wf bound →
      (∀ (ST' : StoreTy) (p : PromptId),
        bound ≤ p →
        p = ST'.length →
        STCellsLeBelow bound ST ST' →
        ActiveBelow bound ST' →
        LinTyping (ST' ++ [RegTy.active []]) (p + 1)
          (RCtx.extend (.contP p) Γ2) e b Ob) →
      (∀ l ∈ Ob, l.regId < bound) →
      LCtx.allNonLin Γ2 →
      LinTyping ST bound Γ (.withAlgAct vAlg e) b (Ov ++ Ob)
  | lResume {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {vK v : EVal n} {beta : ActionId} {k : ContId} {b : RTy}
      {Γ1 Γ2 : LCtx n} {O1 O2 : List Loc} :
      LCtx.split Γ Γ1 Γ2 →
      LinTyping ST bound Γ1 vK (.contD k b) O1 →
      LinTyping ST bound Γ2 v b O2 →
      LinTyping ST bound Γ (.resume vK beta v) b (O1 ++ O2)
  /-- Linear allocation: owns nothing now; the step creates the fresh obligation. -/
  | lAllocLin {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {r : Nat} {tys : List RTy} (h : LCtx.allNonLin Γ) :
      r < bound →
      ST[r]? = some (.active tys) →
      LinTyping ST bound Γ (.allocLin r) (.linRes r) []
  | lConsumeLin {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {v : EVal n} {r : Nat} {O : List Loc} :
      LinTyping ST bound Γ v (.linRes r) O →
      LinTyping ST bound Γ (.consumeLin v) .unit O

/-- Linear *value* judgment: `LinTyping` at sort `.val`. -/
abbrev LinValO (ST : StoreTy) (bd : Nat) {n : Nat} (Γ : LCtx n) (v : EVal n) (a : RTy)
    (O : List Loc) : Prop :=
  LinTyping ST bd Γ v a O

/-- Linear *expression* judgment: `LinTyping` at sort `.expr`. -/
abbrev LinExprO (ST : StoreTy) (bd : Nat) {n : Nat} (Γ : LCtx n) (e : EExpr n) (a : RTy)
    (O : List Loc) : Prop :=
  LinTyping ST bd Γ e a O

/-! ## 5. The linear stack judgment `LinStackO` -/

/-- `ST; bound ⊢ F : a ⇒ b | O`: mirrors `StackTyping`, threading the ownership of
    the frames' unevaluated bodies (a `letCont` frame owns `O2 ++ O_F`). -/
inductive LinStackO (ST : StoreTy) : Nat → List Frame → RTy → RTy → List Loc → Prop where
  | sNil {bound : Nat} {a : RTy} :
      LinStackO ST bound [] a a []
  | sLetCont {bound : Nat} {e2 : EExpr 1} {F : List Frame} {a b1 b : RTy}
      {O2 OF : List Loc} :
      a.wf bound →
      b1.wf bound →
      LinExprO ST bound (RCtx.extend a RCtx.empty) e2 b1 O2 →
      LinStackO ST bound F b1 b OF →
      LinStackO ST bound (.letCont e2 :: F) a b (O2 ++ OF)
  | sLetMark {outerBound i : Nat} {F : List Frame} {a b : RTy} {O : List Loc} :
      outerBound ≤ i →
      i < ST.length →
      FreedRange outerBound i ST →
      a.wf outerBound →
      LinStackO ST outerBound F a b O →
      LinStackO ST (i + 1) (.letMark i :: F) a b O
  | sPrompt {outerBound p : Nat} {F : List Frame} {a b : RTy} {O : List Loc} :
      outerBound ≤ p →
      p < ST.length →
      FreedRange outerBound p ST →
      a.wf outerBound →
      LinStackO ST outerBound F a b O →
      LinStackO ST (p + 1) (.prompt p :: F) a b O

/-! ## 6. The no-locked-cells invariant -/

/-- No cell of the store is exclusively locked, so `Step.consumeLinLeaked` can never
    fire from a well-typed configuration. -/
def NoLocked (S : Store) : Prop :=
  ∀ (j c : Nat) (cells : List RCell) (cell : RCell),
    S[j]? = some (.active cells) → cells[c]? = some cell → cell.locked = false

/-! ## 7. Step 1 theorems -/

/-- Ownership is bounded by the *well-formedness of the value's type*: a location of
    type `linRes r` can only be owned when `r` is below the witness bound.  This is
    the lemma that turns `sLetMark`/`sPrompt`'s `a.wf outerBound` premise into
    "no obligation of region `i` survives the exit of region `i`".  (Values only:
    expression rules such as `withAlgAct` own obligations bounded by the typing
    bound, not by the result type.) -/
theorem linValO_oblig_lt_wf : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : LCtx n} {t : ETerm s n} {a : RTy} {O : List Loc},
    LinTyping ST bound Γ t a O → s = .val →
      ∀ ob, a.wf ob → ∀ l ∈ O, l.regId < ob := by
  intro ST bound s n Γ t a O h hsort
  revert hsort
  induction h with
  | lVar => intro _ ob hwf l hl; simp at hl
  | lUnit => intro _ ob hwf l hl; simp at hl
  | lLoc => intro _ ob hwf l hl; simp at hl
  | lLinLoc _ hlt _ _ =>
      intro _ ob hwf l hl
      simp [RTy.wf, RTy.wfB] at hwf
      rcases List.mem_singleton.mp hl with rfl
      exact hwf
  | lLam => intro _ ob hwf l hl; simp at hl
  | lPair _ _ _ ih1 ih2 =>
      intro _ ob hwf l hl
      simp [RTy.wf, RTy.wfB] at hwf
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 rfl ob hwf.1 l h1
      · exact ih2 rfl ob hwf.2 l h2
  | lInl _ _ ih =>
      intro _ ob hwf l hl
      simp [RTy.wf, RTy.wfB] at hwf
      exact ih rfl ob hwf.1 l hl
  | lInr _ _ ih =>
      intro _ ob hwf l hl
      simp [RTy.wf, RTy.wfB] at hwf
      exact ih rfl ob hwf.2 l hl
  | lRoll _ ih =>
      intro _ ob hwf l hl
      simp [RTy.wf, RTy.wfB] at hwf
      exact ih rfl ob hwf l hl
  | lAlgPass => intro _ ob hwf l hl; simp at hl
  | lAlgAct => intro _ ob hwf l hl; simp at hl
  | lContP => intro _ ob hwf l hl; simp at hl
  | lContD => intro _ ob hwf l hl; simp at hl
  | _ => intro h; simp at h

/-- Every obligation owned by a well-typed term lies in a region below the typing
    bound: obligations can only come from `.linLoc`, whose rule already requires
    `l.regId < bound`, and the `withAlgAct` body's obligations are pinned by the
    rule's own bound premise. -/
theorem linTyping_oblig_lt : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : LCtx n} {t : ETerm s n} {a : RTy} {O : List Loc},
    LinTyping ST bound Γ t a O → ∀ l ∈ O, l.regId < bound := by
  intro ST bound s n Γ t a O h
  induction h with
  | lVar => intro l hl; simp at hl
  | lUnit => intro l hl; simp at hl
  | lLoc => intro l hl; simp at hl
  | lLinLoc _ hlt _ _ =>
      intro l hl
      rcases List.mem_singleton.mp hl with rfl
      exact hlt
  | lLam => intro l hl; simp at hl
  | lPair _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lInl _ _ ih => exact ih
  | lInr _ _ ih => exact ih
  | lRoll _ ih => exact ih
  | lAlgPass => intro l hl; simp at hl
  | lAlgAct => intro l hl; simp at hl
  | lContP => intro l hl; simp at hl
  | lContD => intro l hl; simp at hl
  | lVal _ ih => exact ih
  | lApp _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lLetReg _ _ _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lSplit _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lCase _ _ _ _ _ _ _ _ ihv ihe1 _ =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ihv l h1
      · exact ihe1 l h2
  | lUnroll _ _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lGet _ ih => exact ih
  | lReplace _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lProjRefFst _ ih => exact ih
  | lProjRefSnd _ ih => exact ih
  | lWithAlgPass _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lWithAlgAct _ _ _ _ hob _ ihv =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ihv l h1
      · exact hob l h2
  | lResume _ _ _ ih1 ih2 =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact ih1 l h1
      · exact ih2 l h2
  | lAllocLin => intro l hl; simp at hl
  | lConsumeLin _ ih => exact ih

/-- Expression form of `linTyping_oblig_lt`. -/
theorem linExprO_oblig_lt {ST : StoreTy} {bound n : Nat} {Γ : LCtx n} {e : EExpr n}
    {a : RTy} {O : List Loc} (h : LinExprO ST bound Γ e a O) :
    ∀ l ∈ O, l.regId < bound :=
  linTyping_oblig_lt h

/-- Every obligation owned by a well-typed stack lies below the stack's bound.  For
    `letMark`/`prompt` frames the bound is the *outer* bound, which is what makes the
    region-exit leak argument work. -/
theorem linStackO_oblig_lt : ∀ {ST : StoreTy} {bound : Nat} {F : List Frame}
    {a b : RTy} {O : List Loc},
    LinStackO ST bound F a b O → ∀ l ∈ O, l.regId < bound := by
  intro ST bound F a b O h
  induction h with
  | sNil => intro l hl; simp at hl
  | sLetCont _ _ he _ ih =>
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact linExprO_oblig_lt he l h1
      · exact ih l h2
  | sLetMark _ _ _ _ _ ih =>
      intro l hl
      have hlt := ih l hl
      omega
  | sPrompt _ _ _ _ _ ih =>
      intro l hl
      have hlt := ih l hl
      omega

/-- A well-typed term's type is well-formed at the typing bound. -/
theorem linTyping_rty_wf : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : LCtx n} {t : ETerm s n} {a : RTy} {O : List Loc},
    LinTyping ST bound Γ t a O → a.wf bound := by
  intro ST bound s n Γ t a O h
  induction h with
  | lVar _ hwf _ => exact hwf
  | lUnit _ => simp [RTy.wf, RTy.wfB]
  | lLoc _ hlt _ _ hwf => simp [RTy.wf, RTy.wfB]; exact ⟨hlt, hwf⟩
  | lLinLoc _ hlt _ _ => simp [RTy.wf, RTy.wfB]; exact hlt
  | lLam _ hle hwfa hwfb _ => simp [RTy.wf, RTy.wfB]; exact ⟨⟨hle, hwfa⟩, hwfb⟩
  | lPair _ _ _ iha ihb => simp [RTy.wf, RTy.wfB]; exact ⟨iha, ihb⟩
  | lInl _ hwf iha => simp [RTy.wf, RTy.wfB]; exact ⟨iha, hwf⟩
  | lInr _ hwf ihb => simp [RTy.wf, RTy.wfB]; exact ⟨hwf, ihb⟩
  | lRoll _ ih => simp [RTy.wf, RTy.wfB]; exact ih
  | lAlgPass _ hwf => exact hwf
  | lAlgAct _ hwf => exact hwf
  | lContP _ hlt => simp [RTy.wf, RTy.wfB]; exact hlt
  | lContD _ hwf => exact hwf
  | lVal _ ih => exact ih
  | lApp _ _ _ iha _ =>
      simp [RTy.wf, RTy.wfB] at iha
      simp [RTy.wf]
      exact rty_wf_mono iha.1.1 iha.2
  | lLetReg _ _ _ hwf _ => exact hwf
  | lSplit _ _ _ _ ih => exact ih
  | lCase _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | lUnroll _ _ _ _ _ ih => exact ih
  | lGet _ ih =>
      simp [RTy.wf, RTy.wfB] at ih
      simp [RTy.wf]
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2
  | lReplace _ _ _ _ ih => exact ih
  | lProjRefFst _ ih =>
      simp only [RTy.wf, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at ih
      simp [RTy.wf]
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2.1
  | lProjRefSnd _ ih =>
      simp only [RTy.wf, RTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at ih
      simp [RTy.wf]
      exact rty_wf_mono (Nat.succ_le_of_lt ih.1) ih.2.2
  | lWithAlgPass _ _ _ _ ih => exact ih
  | lWithAlgAct _ _ hwf _ _ => exact hwf
  | lResume _ _ _ _ ih => exact ih
  | lAllocLin _ hlt _ => simp [RTy.wf, RTy.wfB]; exact hlt
  | lConsumeLin _ => simp [RTy.wf, RTy.wfB]

/-- Value form of `linTyping_rty_wf`. -/
theorem linValO_rty_wf {ST : StoreTy} {bound n : Nat} {Γ : LCtx n} {v : EVal n}
    {a : RTy} {O : List Loc} (h : LinValO ST bound Γ v a O) : a.wf bound :=
  linTyping_rty_wf h

/-- Expression form of `linTyping_rty_wf`. -/
theorem linExprO_rty_wf {ST : StoreTy} {bound n : Nat} {Γ : LCtx n} {e : EExpr n}
    {a : RTy} {O : List Loc} (h : LinExprO ST bound Γ e a O) : a.wf bound :=
  linTyping_rty_wf h

/-- Values of non-linear type own no obligations: the ownership of a configuration
    can never mention a payload (cell types are non-linear by `LinStoreOk`). -/
theorem linValO_nonlin_owns_nothing : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort}
    {n : Nat} {Γ : LCtx n} {t : ETerm s n} {a : RTy} {O : List Loc},
    LinTyping ST bound Γ t a O → s = .val → a.isLin = false → O = [] := by
  intro ST bound s n Γ t a O h hsort
  revert hsort
  induction h with
  | lVar => intro _ hlin; rfl
  | lUnit => intro _ hlin; rfl
  | lLoc => intro _ hlin; rfl
  | lLinLoc => intro _ hlin; simp [RTy.isLin] at hlin
  | lLam => intro _ hlin; rfl
  | lPair _ _ _ ih1 ih2 =>
      intro _ hlin
      have h12 := RTy.isLin_prod_eq hlin
      rw [ih1 rfl h12.1, ih2 rfl h12.2]
      rfl
  | lInl _ _ ih =>
      intro _ hlin
      have h12 := RTy.isLin_sum_eq hlin
      exact ih rfl h12.1
  | lInr _ _ ih =>
      intro _ hlin
      have h12 := RTy.isLin_sum_eq hlin
      exact ih rfl h12.2
  | lRoll _ ih =>
      intro _ hlin
      exact ih rfl (RTy.isLin_mu_eq hlin)
  | lAlgPass => intro _ hlin; rfl
  | lAlgAct => intro _ hlin; rfl
  | lContP => intro _ hlin; rfl
  | lContD => intro _ hlin; rfl
  | _ => intro h; simp at h


/-! ## 8. Step 2a: context prefixes, substituted ownership, rename-side masks -/

/-- The first `k` variables of a context: the *kept* prefix under a substitution that
    only touches the suffix. -/
def LCtx.prefix {n : Nat} (k : Nat) (hk : k ≤ n) (Γ : LCtx n) : LCtx k := fun j =>
  Γ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Head contribution of `Γ` at index `j` under a substitution mask. -/
def LCtx.headOwner {n : Nat} (Γ : LCtx n) (j : Nat) (hj : j < n) (k : Nat)
    (Oσ : Fin n → List Loc) : List Loc :=
  match Γ ⟨j, hj⟩ with
  | some _ => if k ≤ j then Oσ ⟨j, hj⟩ else []
  | none => []

/-- Ownership contributed by the substituted (suffix) variables of `Γ`: the variables
    `x` with `k ≤ x.val` that are live in `Γ`. -/
def LCtx.maskedOwners : (n : Nat) → LCtx n → Nat → (Fin n → List Loc) → List Loc
  | 0, _, _, _ => []
  | j + 1, Γ, k, Oσ =>
      LCtx.headOwner Γ j (Nat.lt_succ_self j) k Oσ ++
      LCtx.maskedOwners j (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
        k (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)

/-- `r1 ++ O ++ r2 ~ O ++ r1 ++ r2`. -/
theorem perm_append_middle {α : Type} (r1 O r2 : List α) :
    List.Perm (r1 ++ (O ++ r2)) (O ++ (r1 ++ r2)) := by
  induction r1 with
  | nil => simp
  | cons y r1 ih =>
      have h1 : List.Perm (y :: (r1 ++ (O ++ r2))) (y :: (O ++ (r1 ++ r2))) :=
        List.Perm.cons y ih
      refine List.Perm.trans h1 ?_
      clear h1 ih
      induction O with
      | nil => simp
      | cons z O ihO =>
          refine List.Perm.trans
            (List.Perm.symm (List.Perm.swap y z (O ++ (r1 ++ r2))))
            (List.Perm.cons z ihO)

/-- Ownership glues across a split: linear variables land on exactly one side and
    non-linear ones contribute `[]`. -/
theorem LCtx.maskedOwners_split {n : Nat} {Γ Γ1 Γ2 : LCtx n} {k : Nat}
    {Oσ : Fin n → List Loc} (hs : LCtx.split Γ Γ1 Γ2)
    (hnl : ∀ x ax, Γ x = some ax → k ≤ x.val → ax.isLin = false → Oσ x = []) :
    List.Perm (LCtx.maskedOwners n Γ1 k Oσ ++ LCtx.maskedOwners n Γ2 k Oσ)
      (LCtx.maskedOwners n Γ k Oσ) := by
  induction n with
  | zero => simp [LCtx.maskedOwners]
  | succ j ih =>
      simp only [LCtx.maskedOwners]
      have h1 := hs.1
      have h2 := hs.2.1
      have h3 := hs.2.2
      have hsd : LCtx.split
          (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
          (fun i : Fin j => Γ1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
          (fun i : Fin j => Γ2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) :=
        ⟨fun i ax hi => h1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩ ax hi,
         fun i ax hi => h2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩ ax hi,
         fun i ax hi hlin =>
           h3 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩ ax hi hlin⟩
      have hih := ih hsd
        (fun x ax hx hle hln =>
          hnl ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_succ j)⟩ ax hx hle hln)
      cases hΓ : Γ ⟨j, Nat.lt_succ_self j⟩ with
      | none =>
          have hn1 : Γ1 ⟨j, Nat.lt_succ_self j⟩ = none := by
            cases h1g : Γ1 ⟨j, Nat.lt_succ_self j⟩ with
            | some ax =>
                exact absurd (h1 ⟨j, Nat.lt_succ_self j⟩ ax h1g) (by simp [hΓ])
            | none => rfl
          have hn2 : Γ2 ⟨j, Nat.lt_succ_self j⟩ = none := by
            cases h2g : Γ2 ⟨j, Nat.lt_succ_self j⟩ with
            | some ax =>
                exact absurd (h2 ⟨j, Nat.lt_succ_self j⟩ ax h2g) (by simp [hΓ])
            | none => rfl
          simp [LCtx.headOwner, hΓ, hn1, hn2]
          exact hih
      | some ax =>
          by_cases hkj : k ≤ j
          · by_cases hO : Oσ ⟨j, Nat.lt_succ_self j⟩ = []
            · -- every head contribution vanishes
              have head : ∀ (Δ : LCtx (j + 1)),
                  LCtx.headOwner Δ j (Nat.lt_succ_self j) k Oσ = [] := by
                intro Δ
                unfold LCtx.headOwner
                cases hΔ : Δ ⟨j, Nat.lt_succ_self j⟩ with
                | some a2 => simp [hkj, hO]
                | none => rfl

              rw [head Γ, head Γ1, head Γ2]
              simp
              exact hih
            · -- `Oσ j ≠ []` forces `ax` linear and exactly one side keeps it
              have hlinT : ax.isLin = true := by
                cases hax : ax.isLin
                · exact absurd (hnl ⟨j, Nat.lt_succ_self j⟩ ax hΓ hkj hax) hO
                · rfl
              by_cases h1j : Γ1 ⟨j, Nat.lt_succ_self j⟩ = some ax
              · have h2none : Γ2 ⟨j, Nat.lt_succ_self j⟩ = none := by
                  cases h2g : Γ2 ⟨j, Nat.lt_succ_self j⟩ with
                  | some a2 =>
                      have ha2 : a2 = ax := by
                        have hh := h2 ⟨j, Nat.lt_succ_self j⟩ a2 h2g
                        simp [hΓ] at hh
                        exact hh.symm
                      have h2g' : Γ2 ⟨j, Nat.lt_succ_self j⟩ = some ax := by
                        rw [← ha2]
                        exact h2g
                      exact absurd ⟨h1j, h2g'⟩
                        (h3 ⟨j, Nat.lt_succ_self j⟩ ax hΓ hlinT).2
                  | none => rfl
                simp [LCtx.headOwner, hΓ, h1j, h2none, hkj]
                exact List.Perm.append_left _ hih
              · have h1none : Γ1 ⟨j, Nat.lt_succ_self j⟩ = none := by
                  cases h1g : Γ1 ⟨j, Nat.lt_succ_self j⟩ with
                  | some a2 =>
                      have ha2 : a2 = ax := by
                        have hh := h1 ⟨j, Nat.lt_succ_self j⟩ a2 h1g
                        simp [hΓ] at hh
                        exact hh.symm
                      have h1g' : Γ1 ⟨j, Nat.lt_succ_self j⟩ = some ax := by
                        rw [← ha2]
                        exact h1g
                      exact absurd h1g' h1j
                  | none => rfl
                have h2some : Γ2 ⟨j, Nat.lt_succ_self j⟩ = some ax := by
                  have hdis := (h3 ⟨j, Nat.lt_succ_self j⟩ ax hΓ hlinT).1
                  rcases hdis with hdis | hdis
                  · exact absurd hdis h1j
                  · exact hdis
                simp [LCtx.headOwner, hΓ, h1none, h2some, hkj]
                refine List.Perm.trans (perm_append_middle _ _ _) ?_
                exact List.Perm.append_left _ hih
          · have head : ∀ (Δ : LCtx (j + 1)),
                LCtx.headOwner Δ j (Nat.lt_succ_self j) k Oσ = [] := by
              intro Δ
              unfold LCtx.headOwner
              cases hΔ : Δ ⟨j, Nat.lt_succ_self j⟩ with
              | some a2 => simp [hkj]
              | none => rfl
            rw [head Γ, head Γ1, head Γ2]
            simp
            exact hih

/-- Decidable search over `Fin n`. -/
def anyFin (n : Nat) (P : Fin n → Bool) : Bool :=
  (List.range n).any fun i => if h : i < n then P ⟨i, h⟩ else false

theorem anyFin_eq_true {n : Nat} {P : Fin n → Bool} :
    anyFin n P = true ↔ ∃ x : Fin n, P x := by
  simp only [anyFin, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hP⟩
    have hlt : i < n := List.mem_range.mp hi
    exact ⟨⟨i, hlt⟩, by simpa [hlt] using hP⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, List.mem_range.mpr x.isLt, by simpa [x.isLt] using hx⟩

/-- One side of a renamed split: live *linear* variables of `Γ'` whose preimage under
    `ρ` lies in `Γs`; non-linear variables are duplicated to both sides. -/
def LCtx.renSide {n m : Nat} (ρ : Fin n → Fin m) (Γs : LCtx n) (Γ' : LCtx m) : LCtx m :=
  fun z => match Γ' z with
    | none => none
    | some az =>
        if az.isLin then
          if anyFin n fun x => decide (Γs x = some az) && decide (ρ x = z) then some az
          else none
        else some az

theorem LCtx.renSide_some {n m : Nat} {ρ : Fin n → Fin m} {Γs : LCtx n} {Γ' : LCtx m}
    {z : Fin m} {az : RTy} (h : LCtx.renSide ρ Γs Γ' z = some az) :
    Γ' z = some az := by
  unfold LCtx.renSide at h
  cases hΓ : Γ' z with
  | none => simp [hΓ] at h
  | some a2 =>
      simp only [hΓ] at h
      by_cases hlin : a2.isLin = false
      · simp [hlin] at h
        exact congrArg Option.some h
      · have hlinT : a2.isLin = true := by
          cases hax : a2.isLin <;> simp_all
        by_cases hc : anyFin n fun x => decide (Γs x = some a2) && decide (ρ x = z)
        · simp [hlinT, hc] at h
          exact congrArg Option.some h
        · simp [hlinT, hc] at h

/-- Transporting a split along a renaming: the rename-side masks witness the same
    discipline on `Γ'`. -/
theorem LCtx.split_ren {n m : Nat} {Γ Γ1 Γ2 : LCtx n} {Γ' : LCtx m}
    {ρ : Fin n → Fin m}
    (hs : LCtx.split Γ Γ1 Γ2)
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax)
    (hback : ∀ z az, Γ' z = some az → az.isLin = true → ∃ x, ρ x = z ∧ Γ x = some az)
    (hinj : ∀ x1 x2 ax, Γ x1 = some ax → Γ x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) :
    LCtx.split Γ' (LCtx.renSide ρ Γ1 Γ') (LCtx.renSide ρ Γ2 Γ') := by
  refine ⟨?_, ?_, ?_⟩
  · intro z az hz
    exact LCtx.renSide_some hz
  · intro z az hz
    exact LCtx.renSide_some hz
  · intro z az hz hlin
    have hex := hback z az hz hlin
    obtain ⟨x0, hr0, hg0⟩ := hex
    refine ⟨?_, ?_⟩
    · by_cases h1 : LCtx.renSide ρ Γ1 Γ' z = some az
      · exact Or.inl h1
      · right
        have hdis := (hs.2.2 x0 az hg0 hlin).1
        rcases hdis with hd1 | hd2
        · exfalso
          apply h1
          unfold LCtx.renSide
          rw [hz]
          have hany : anyFin n (fun x => decide (Γ1 x = some az) && decide (ρ x = z)) = true :=
            anyFin_eq_true.mpr ⟨x0, by simp [hd1, hr0]⟩
          simp [hlin, hany]
        · unfold LCtx.renSide
          rw [hz]
          have hany : anyFin n (fun x => decide (Γ2 x = some az) && decide (ρ x = z)) = true :=
            anyFin_eq_true.mpr ⟨x0, by simp [hd2, hr0]⟩
          simp [hlin, hany]
    · rintro ⟨hA, hB⟩
      unfold LCtx.renSide at hA hB
      rw [hz] at hA hB
      simp [hlin] at hA hB
      simp only [anyFin_eq_true] at hA hB
      obtain ⟨x1, hx1⟩ := hA
      obtain ⟨x2, hx2⟩ := hB
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx1 hx2
      have hxi : x1 = x2 :=
        hinj x1 x2 az (hs.1 x1 az hx1.1) (hs.2.1 x2 az hx2.1) hlin
          (hx1.2.trans hx2.2.symm)
      have hp1 : Γ1 x1 = some az := hx1.1
      have hp2 : Γ2 x1 = some az := by
        rw [hxi]
        exact hx2.1
      exact absurd ⟨hp1, hp2⟩ (hs.2.2 x1 az (hs.1 x1 az hp1) hlin).2


/-! ## 8b. Renaming composition and lifted closed substitutions -/

theorem liftRen_comp {n m k : Nat} (ρ : Fin m → Fin k) (ρ' : Fin n → Fin m) :
    ∀ x : Fin (n + 1), liftRen ρ (liftRen ρ' x) = liftRen (fun y => ρ (ρ' y)) x := by
  intro x
  apply Fin.cases (motive := fun y : Fin (n + 1) =>
      liftRen ρ (liftRen ρ' y) = liftRen (fun z => ρ (ρ' z)) y)
  · rfl
  · intro i
    simp [liftRen, Fin.cases_succ]

theorem renETerm_comp {s : TermSort} {n m k : Nat} (ρ : Fin m → Fin k) (ρ' : Fin n → Fin m)
    (t : ETerm s n) : renETerm ρ (renETerm ρ' t) = renETerm (fun x => ρ (ρ' x)) t := by
  induction t generalizing m k ρ <;> simp [renETerm, liftRen_comp, *]

theorem funext_finZero {k : Nat} (ρ ρ' : Fin 0 → Fin k) : ρ = ρ' :=
  funext fun x => Fin.elim0 x

/-- The closed substitution of a `subst0`-style step, lifted under `k` kept variables:
    the first `k` variables map to (shifted) identities, the suffix is replaced by the
    renamed closed values `v x`. -/
def liftSubK {n : Nat} (k : Nat) (hk : k ≤ n) (v : Fin n → EVal 0) : Fin n → EVal k :=
  fun x => if h : k ≤ x.val then
    renETerm (Fin.elim0 : Fin 0 → Fin k) (v x)
  else
    .var ⟨x.val, by omega⟩

/-- One more variable added in front of a closed substitution. -/
def liftV {n : Nat} (v : Fin n → EVal 0) : Fin (n + 1) → EVal 0 := fun y =>
  if h : y.val = 0 then (.unit : EVal 0)
  else v ⟨y.val - 1, by omega⟩

/-- `liftSub` commutes with `liftSubK`: lifting the substitution under one binder is
    the same as shifting the kept variables and renaming the closed values. -/
theorem liftSub_liftSubK {n : Nat} {k : Nat} (hk : k ≤ n) (v : Fin n → EVal 0) :
    liftSub (liftSubK k hk v) = liftSubK (k + 1) (Nat.succ_le_succ hk) (liftV v) := by
  funext y
  refine Fin.cases (motive := fun y : Fin (n + 1) =>
      liftSub (liftSubK k hk v) y =
        liftSubK (k + 1) (Nat.succ_le_succ hk) (liftV v) y) ?_ ?_ y
  · simp [liftSub, liftSubK, liftV]
  · intro i
    by_cases hi : k ≤ i.val
    · have hs : (k + 1) ≤ (Fin.succ i).val := Nat.succ_le_succ hi
      simp [liftSub, liftSubK, liftV, Fin.cases_succ, hi, hs]
      rw [renETerm_comp]
      congr 1
      exact funext_finZero _ _
    · have hi' : i.val < k := Nat.lt_of_not_le hi
      have hne : ¬ (k + 1) ≤ (Fin.succ i).val := by
        have hs : (Fin.succ i).val = i.val + 1 := rfl
        omega
      simp [renETerm, liftSub, liftSubK, liftV, Fin.cases_succ, hi, hne]

/-- Applying a rename-side mask at a renamed index keeps the type. -/
theorem LCtx.renSide_apply {n m : Nat} {ρ : Fin n → Fin m} {Γs : LCtx n} {Γ' : LCtx m}
    {x : Fin n} {ax : RTy} (hs : Γs x = some ax) (hρ : Γ' (ρ x) = some ax) :
    LCtx.renSide ρ Γs Γ' (ρ x) = some ax := by
  unfold LCtx.renSide
  rw [hρ]
  by_cases hlin : ax.isLin = false
  · simp [hlin]
  · have hT : ax.isLin = true := by
      cases hax : ax.isLin <;> simp_all
    simp [hT]
    exact anyFin_eq_true.mpr ⟨x, by simp [hs]⟩

/-- A live *linear* variable of a rename-side mask has a preimage under `ρ`. -/
theorem LCtx.renSide_preimage {n m : Nat} {ρ : Fin n → Fin m} {Γs : LCtx n} {Γ' : LCtx m}
    {z : Fin m} {az : RTy}
    (h : LCtx.renSide ρ Γs Γ' z = some az) (hlin : az.isLin = true) :
    ∃ x : Fin n, ρ x = z ∧ Γs x = some az := by
  unfold LCtx.renSide at h
  cases hΓ : Γ' z with
  | none => simp [hΓ] at h
  | some a2 =>
      simp only [hΓ] at h
      by_cases h2 : a2.isLin = false
      · simp [h2] at h
        rw [← h] at hlin
        exact absurd hlin (by simp [h2])
      · have hT : a2.isLin = true := by
          cases hax : a2.isLin <;> simp_all
        simp [hT] at h
        obtain ⟨hany, ha2⟩ := h
        obtain ⟨x, hx⟩ := anyFin_eq_true.mp hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        refine ⟨x, hx.2, ?_⟩
        rw [← ha2]
        exact hx.1

/-- Linear-backward transport under one `extend`. -/
theorem hback_ext {n m : Nat} {Γ : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m} {a : RTy}
    (hback : ∀ z az, Γ' z = some az → az.isLin = true → ∃ x, ρ x = z ∧ Γ x = some az) :
    ∀ z az, (RCtx.extend a Γ') z = some az → az.isLin = true →
      ∃ x, liftRen ρ x = z ∧ (RCtx.extend a Γ) x = some az := by
  intro z
  refine Fin.cases (motive := fun z : Fin (m + 1) =>
      ∀ az, (RCtx.extend a Γ') z = some az → az.isLin = true →
        ∃ x, liftRen ρ x = z ∧ (RCtx.extend a Γ) x = some az) ?_ ?_ z
  · intro az hz hlin
    simp [RCtx.extend] at hz
    subst hz
    exact ⟨0, rfl, by simp [RCtx.extend]⟩
  · intro i az hz hlin
    simp only [RCtx.extend, Fin.cases_succ] at hz
    obtain ⟨x, hr, hg⟩ := hback i az hz hlin
    exact ⟨Fin.succ x, by simp [liftRen, Fin.cases_succ, hr],
      by simp [RCtx.extend]; exact hg⟩

/-- Linear-injectivity transport under one `extend`. -/
theorem hinj_ext {n m : Nat} {Γ : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m} {a : RTy}
    (hinj : ∀ x1 x2 ax, Γ x1 = some ax → Γ x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) :
    ∀ x1 x2 ax, (RCtx.extend a Γ) x1 = some ax → (RCtx.extend a Γ) x2 = some ax →
      ax.isLin = true → liftRen ρ x1 = liftRen ρ x2 → x1 = x2 := by
  intro x1
  refine Fin.cases (motive := fun x1 : Fin (n + 1) =>
      ∀ x2 ax, (RCtx.extend a Γ) x1 = some ax → (RCtx.extend a Γ) x2 = some ax →
        ax.isLin = true → liftRen ρ x1 = liftRen ρ x2 → x1 = x2) ?_ ?_ x1
  · intro x2 ax h1 h2 hlin heq
    refine Fin.cases (motive := fun x2 : Fin (n + 1) =>
        (RCtx.extend a Γ) x2 = some ax →
          liftRen ρ (0 : Fin (n + 1)) = liftRen ρ x2 → (0 : Fin (n + 1)) = x2) ?_ ?_ x2 h2 heq
    · intro _ _; rfl
    · intro j h2 heq
      simp [liftRen, Fin.cases_succ] at heq
      have heq' : (0 : Fin (m + 1)) = Fin.succ (ρ j) := by simpa [liftRen] using heq
      have hv := congrArg Fin.val heq'
      simp at hv <;> omega
  · intro i x2 ax h1 h2 hlin heq
    refine Fin.cases (motive := fun x2 : Fin (n + 1) =>
        (RCtx.extend a Γ) x2 = some ax →
          liftRen ρ (Fin.succ i) = liftRen ρ x2 → Fin.succ i = x2) ?_ ?_ x2 h2 heq
    · intro h2 heq
      simp [liftRen, Fin.cases_succ] at heq
      have heq' : Fin.succ (ρ i) = (0 : Fin (m + 1)) := by simpa [liftRen] using heq
      have hv := congrArg Fin.val heq'
      simp at hv <;> omega
    · intro j h2 heq
      simp only [RCtx.extend, Fin.cases_succ] at h1 h2
      simp [liftRen, Fin.cases_succ] at heq
      have hρ : ρ i = ρ j := by
        apply Fin.eq_of_val_eq
        exact congrArg Fin.val (by
          simpa [Fin.succ] using heq)
      have h := hinj i j ax h1 h2 hlin hρ
      exact congrArg Fin.succ h

/-- Linear-backward transport through `filterWf`. -/
theorem hback_filterWf {n m : Nat} {Γ : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m} {r : Nat}
    (hback : ∀ z az, Γ' z = some az → az.isLin = true → ∃ x, ρ x = z ∧ Γ x = some az) :
    ∀ z az, (RCtx.filterWf r Γ') z = some az → az.isLin = true →
      ∃ x, ρ x = z ∧ (RCtx.filterWf r Γ) x = some az := by
  intro z az hz hlin
  obtain ⟨hgz, hwf⟩ := rty_filterWf_inv hz
  obtain ⟨x, hr, hg⟩ := hback z az hgz hlin
  exact ⟨x, hr, by simp [RCtx.filterWf, hg]; exact hwf⟩

/-- Linear-injectivity transport through `filterWf`. -/
theorem hinj_filterWf {n m : Nat} {Γ : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m} {r : Nat}
    (hinj : ∀ x1 x2 ax, Γ x1 = some ax → Γ x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) :
    ∀ x1 x2 ax, (RCtx.filterWf r Γ) x1 = some ax → (RCtx.filterWf r Γ) x2 = some ax →
      ax.isLin = true → ρ x1 = ρ x2 → x1 = x2 := by
  intro x1 x2 ax h1 h2 hlin heq
  obtain ⟨h1a, _⟩ := rty_filterWf_inv h1
  obtain ⟨h2a, _⟩ := rty_filterWf_inv h2
  exact hinj x1 x2 ax h1a h2a hlin heq

/-- Non-linear variables of the source stay non-linear on the target. -/
theorem allNonLin_ren {n m : Nat} {Γ : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m}
    (hback : ∀ z az, Γ' z = some az → az.isLin = true → ∃ x, ρ x = z ∧ Γ x = some az)
    (hAN : LCtx.allNonLin Γ) : LCtx.allNonLin Γ' := by
  intro z az hz
  by_cases h : az.isLin = false
  · exact h
  · have hT : az.isLin = true := by
      cases hax : az.isLin <;> simp_all
    obtain ⟨x, -, hg⟩ := hback z az hz hT
    exact hAN x az hg

/-- Forward transport under one `extend` into a rename-side mask. -/
theorem hρ_ext_renSide {n m : Nat} {Γ Γ2 : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m}
    {a : RTy}
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax)
    (hcont : ∀ x ax, Γ2 x = some ax → Γ x = some ax) :
    ∀ x ax, (RCtx.extend a Γ2) x = some ax →
      (RCtx.extend a (LCtx.renSide ρ Γ2 Γ')) (liftRen ρ x) = some ax := by
  intro x ax hx
  refine Fin.cases (motive := fun x : Fin (n + 1) =>
      (RCtx.extend a Γ2) x = some ax →
        (RCtx.extend a (LCtx.renSide ρ Γ2 Γ')) (liftRen ρ x) = some ax) ?_ ?_ x hx
  · intro hx
    simp [RCtx.extend, Fin.cases_zero] at hx
    simp [RCtx.extend, liftRen, Fin.cases_zero]
    exact hx
  · intro i hx
    simp [RCtx.extend, Fin.cases_succ] at hx
    simp [RCtx.extend, liftRen, Fin.cases_succ]
    exact LCtx.renSide_apply hx (hρ i ax (hcont i ax hx))

/-- Forward transport under two `extend`s into a rename-side mask. -/
theorem hρ_ext2_renSide {n m : Nat} {Γ Γ2 : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m}
    {a1 a2 : RTy}
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax)
    (hcont : ∀ x ax, Γ2 x = some ax → Γ x = some ax) :
    ∀ x ax, (RCtx.extend a2 (RCtx.extend a1 Γ2)) x = some ax →
      (RCtx.extend a2 (RCtx.extend a1 (LCtx.renSide ρ Γ2 Γ'))) (liftRen (liftRen ρ) x) = some ax := by
  intro x ax hx
  refine Fin.cases (motive := fun x : Fin (n + 2) =>
      (RCtx.extend a2 (RCtx.extend a1 Γ2)) x = some ax →
        (RCtx.extend a2 (RCtx.extend a1 (LCtx.renSide ρ Γ2 Γ'))) (liftRen (liftRen ρ) x) = some ax)
    ?_ ?_ x hx
  · intro hx
    simp [RCtx.extend, Fin.cases_zero] at hx
    simp [RCtx.extend, liftRen, Fin.cases_zero]
    exact hx
  · intro i hx
    simp [RCtx.extend, Fin.cases_succ] at hx
    refine Fin.cases (motive := fun i : Fin (n + 1) =>
        (RCtx.extend a1 Γ2) i = some ax →
          (RCtx.extend a1 (LCtx.renSide ρ Γ2 Γ')) (liftRen ρ i) = some ax) ?_ ?_ i hx
    · intro hx
      simp [RCtx.extend, Fin.cases_zero] at hx
      simp [RCtx.extend, liftRen, Fin.cases_zero]
      exact hx
    · intro j hx
      simp [RCtx.extend, Fin.cases_succ] at hx
      simp [RCtx.extend, liftRen, Fin.cases_succ]
      exact LCtx.renSide_apply hx (hρ j ax (hcont j ax hx))

/-- Forward transport under one `extend` into a nested rename-side mask (for `case`). -/
theorem hρ_ext_renSide2 {n m : Nat} {Γ Γr Γ1 : LCtx n} {Γ' Γr' : LCtx m}
    {ρ : Fin n → Fin m} {a : RTy}
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax)
    (hsr : ∀ x ax, Γr x = some ax → Γ x = some ax)
    (hs1 : ∀ x ax, Γ1 x = some ax → Γr x = some ax)
    (hρr : ∀ x ax, Γr x = some ax → Γr' (ρ x) = some ax) :
    ∀ x ax, (RCtx.extend a Γ1) x = some ax →
      (RCtx.extend a (LCtx.renSide ρ Γ1 Γr')) (liftRen ρ x) = some ax := by
  intro x ax hx
  refine Fin.cases (motive := fun x : Fin (n + 1) =>
      (RCtx.extend a Γ1) x = some ax →
        (RCtx.extend a (LCtx.renSide ρ Γ1 Γr')) (liftRen ρ x) = some ax) ?_ ?_ x hx
  · intro hx
    simp [RCtx.extend, Fin.cases_zero] at hx
    simp [RCtx.extend, liftRen, Fin.cases_zero]
    exact hx
  · intro i hx
    simp [RCtx.extend, Fin.cases_succ] at hx
    simp [RCtx.extend, liftRen, Fin.cases_succ]
    exact LCtx.renSide_apply hx (hρr i ax (hs1 i ax hx))

/-- Side conditions for a sub-derivation under a rename-side mask. -/
theorem renSide_conds {n m : Nat} {Γ Γs : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m}
    (hcont : ∀ x ax, Γs x = some ax → Γ x = some ax)
    (hρ : ∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax)
    (hinj : ∀ x1 x2 ax, Γ x1 = some ax → Γ x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) :
    (∀ x ax, Γs x = some ax → LCtx.renSide ρ Γs Γ' (ρ x) = some ax) ∧
    (∀ x1 x2 ax, Γs x1 = some ax → Γs x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) :=
  ⟨fun x ax hx => LCtx.renSide_apply hx (hρ x ax (hcont x ax hx)),
   fun x1 x2 ax h1 h2 hlin heq =>
 hinj x1 x2 ax (hcont x1 ax h1) (hcont x2 ax h2) hlin heq⟩

/-- Reduce an `extend` hypothesis at a successor index. -/
theorem extend_succ_eq {n : Nat} {a : RTy} {Γ : LCtx n} {x : Fin (n + 1)} {ax : RTy}
    (h : 0 < x.val) (hx : RCtx.extend a Γ x = some ax) :
    Γ ⟨x.val - 1, by omega⟩ = some ax := by
  by_cases h0 : x.val = 0
  · rw [h0] at h
    exact absurd h (by simp)
  · have hxs : x = Fin.succ ⟨x.val - 1, by omega⟩ :=
      Fin.eq_of_val_eq (by simp [Fin.succ]; omega)
    have hx' : RCtx.extend a Γ (Fin.succ ⟨x.val - 1, by omega⟩) = some ax := by
      rw [← hxs]
      exact hx
    simp only [RCtx.extend, Fin.cases_succ] at hx'
    exact hx'

/-- Rename-side masks preserve non-linearity. -/
theorem allNonLin_renSide {n m : Nat} {Γs : LCtx n} {Γ' : LCtx m} {ρ : Fin n → Fin m}
    (h : LCtx.allNonLin Γs) : LCtx.allNonLin (LCtx.renSide ρ Γs Γ') := by
  intro z az hz
  unfold LCtx.renSide at hz
  cases hΓ : Γ' z with
  | none => simp [hΓ] at hz
  | some a2 =>
      simp only [hΓ] at hz
      by_cases h2 : a2.isLin = false
      · simp [h2] at hz
        rw [← hz]
        exact h2
      · have hT : a2.isLin = true := by
          cases hax : a2.isLin <;> simp_all
        by_cases hc : anyFin n fun x => decide (Γs x = some a2) && decide (ρ x = z)
        · simp [hT, hc] at hz
          obtain ⟨x, hx⟩ := anyFin_eq_true.mp hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          rw [← hz]
          exact h x a2 hx.1
        · simp [hT, hc] at hz

/-- Renaming preserves the linear judgment along a context morphism `ρ`: forward
    (`hρ`), linear-backward (`hback`) and linear-injectivity (`hinj`) transport the
    linear discipline of `Γ` to `Γ'`. -/
theorem lin_ren : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n m : Nat}
    {Γ : LCtx n} {Γ' : LCtx m} {t : ETerm s n} {a : RTy} {O : List Loc},
    LinTyping ST bound Γ t a O →
    (ρ : Fin n → Fin m) →
    (∀ x ax, Γ x = some ax → Γ' (ρ x) = some ax) →
    (∀ z az, Γ' z = some az → az.isLin = true → ∃ x, ρ x = z ∧ Γ x = some az) →
    (∀ x1 x2 ax, Γ x1 = some ax → Γ x2 = some ax → ax.isLin = true →
      ρ x1 = ρ x2 → x1 = x2) →
    LinTyping ST bound Γ' (renETerm ρ t) a O := by
  intro ST bound s n m Γ Γ' t a O h ρ hρ hback hinj
  revert ρ hρ hback hinj Γ' m
  induction h with
  | lVar hx hwf hexc =>
      rename_i x ax
      intro m Γ' ρ hρ hback hinj
      refine .lVar (hρ x ax hx) hwf ?_
      intro y ay hne hmem
      by_cases h : ay.isLin = false
      · exact h
      · have hT : ay.isLin = true := by
          cases h' : ay.isLin <;> simp_all
        obtain ⟨x', hr, hg⟩ := hback y ay hmem hT
        have hnex : x' ≠ x := by
          intro heq
          apply hne
          rw [← hr, heq]
        exact hexc x' ay hnex hg
  | lUnit hAN =>
      intro m Γ' ρ hρ hback hinj
      exact .lUnit (allNonLin_ren hback hAN)
  | lLoc hAN hlt hst hcell hwf =>
      intro m Γ' ρ hρ hback hinj
      exact .lLoc (allNonLin_ren hback hAN) hlt hst hcell hwf
  | lLinLoc hAN hlt hst hcl =>
      intro m Γ' ρ hρ hback hinj
      exact .lLinLoc (allNonLin_ren hback hAN) hlt hst hcl
  | lLam hAN hle hwfa hwfb hbody ih =>
      intro m Γ' ρ hρ hback hinj
      rename_i ST bd nn GG rr aa bb ee
      refine .lLam (allNonLin_ren hback hAN) hle hwfa hwfb ?_
      exact ih (liftRen ρ) (rty_ren_filterWf ρ hρ)
        (hback_ext (Γ' := RCtx.filterWf rr Γ') (hback_filterWf hback))
        (hinj_ext (Γ' := RCtx.filterWf rr Γ')
          (hinj_filterWf (Γ' := Γ') hinj))
  | lPair hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lPair hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 ρ c2.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c2.2)
  | lInl _ hwf ih =>
      intro m Γ' ρ hρ hback hinj
      exact .lInl (ih ρ hρ hback hinj) hwf
  | lInr _ hwf ih =>
      intro m Γ' ρ hρ hback hinj
      exact .lInr (ih ρ hρ hback hinj) hwf
  | lRoll _ ih =>
      intro m Γ' ρ hρ hback hinj
      exact .lRoll (ih ρ hρ hback hinj)
  | lAlgPass hAN hwf =>
      intro m Γ' ρ hρ hback hinj
      exact .lAlgPass (allNonLin_ren hback hAN) hwf
  | lAlgAct hAN hwf =>
      intro m Γ' ρ hρ hback hinj
      exact .lAlgAct (allNonLin_ren hback hAN) hwf
  | lContP hAN hlt =>
      intro m Γ' ρ hρ hback hinj
      exact .lContP (allNonLin_ren hback hAN) hlt
  | lContD hAN hwf =>
      intro m Γ' ρ hρ hback hinj
      exact .lContD (allNonLin_ren hback hAN) hwf
  | lVal _ ih =>
      intro m Γ' ρ hρ hback hinj
      exact .lVal (ih ρ hρ hback hinj)
  | lApp hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lApp hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 ρ c2.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c2.2)
  | lLetReg hs _ hawf hbwf _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      rename_i u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lLetReg hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        hawf hbwf
        (ih2 (liftRen ρ)
          (fun x ax hx => by
            simp only [RCtx.extend] at hx
            cases hx0 : x using Fin.cases with
            | zero =>
                subst hx0
                simp [RCtx.extend, liftRen] at hx ⊢
                exact hx
            | succ i =>
                subst hx0
                simp [RCtx.extend, Fin.cases_succ] at hx
                exact c2.1 i ax hx)
          (hback_ext (Γ' := LCtx.renSide ρ u10 Γ')
            fun z az hz hlin => LCtx.renSide_preimage hz hlin)
          (hinj_ext (Γ' := LCtx.renSide ρ u10 Γ') c2.2))
  | lSplit hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      rename_i v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lSplit hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 (liftRen (liftRen ρ))
          (fun x ax hx => by
            -- body under `extend a2 (extend a1 Γ2)`
            simp only [RCtx.extend] at hx
            cases hx0 : x using Fin.cases with
            | zero =>
                subst hx0
                have h0 : Fin.cases (some v8) (RCtx.extend v7 v11) 0 = some v8 := rfl
                have h0' : RCtx.extend v8 (RCtx.extend v7 (LCtx.renSide ρ v11 Γ'))
                    (liftRen (liftRen ρ) 0) = some v8 := rfl
                rw [h0] at hx
                rw [h0']
                exact hx
            | succ i =>
                subst hx0
                simp [RCtx.extend, Fin.cases_succ] at hx
                cases hx1 : i using Fin.cases with
                | zero =>
                    subst hx1
                    simp [RCtx.extend, liftRen, Fin.cases_succ, Fin.cases_zero] at hx
                    have h0' : RCtx.extend v8 (RCtx.extend v7 (LCtx.renSide ρ v11 Γ'))
                        (liftRen (liftRen ρ) (Fin.succ 0)) = some v7 := rfl
                    rw [h0']
                    exact congrArg Option.some hx
                | succ j =>
                    subst hx1
                    simp [RCtx.extend, Fin.cases_succ] at hx
                    exact c2.1 j ax hx)
          (hback_ext (Γ' := RCtx.extend v7 (LCtx.renSide ρ v11 Γ'))
            (hback_ext (Γ' := LCtx.renSide ρ v11 Γ')
              fun z az hz hlin => LCtx.renSide_preimage hz hlin))
          (hinj_ext (Γ' := RCtx.extend v7 (LCtx.renSide ρ v11 Γ'))
            (hinj_ext (Γ' := LCtx.renSide ρ v11 Γ') c2.2)))
  | lCase hs1 hs2 _ _ _ hperm hAN1 hAN2 ih1 ih2 ih3 =>
      intro m Γ' ρ hρ hback hinj
      rename_i w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18
      have hsv := LCtx.split_ren hs1 hρ hback hinj
      have cv := renSide_conds hs1.1 hρ hinj
      have cr := renSide_conds hs1.2.1 hρ hinj
      have hsr' := LCtx.split_ren hs2 cr.1
        (fun z az hz hlin => LCtx.renSide_preimage hz hlin) cr.2
      have c1 := renSide_conds hs2.1 cr.1 cr.2
      have c2 := renSide_conds hs2.2.1 cr.1 cr.2
      exact .lCase hsv hsr'
        (ih1 ρ cv.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) cv.2)
        (ih2 (liftRen ρ)
          (hρ_ext_renSide2 hρ hs1.2.1 hs2.1 cr.1)
          (hback_ext (Γ' := LCtx.renSide ρ w11 (LCtx.renSide ρ w10 Γ'))
            fun z az hz hlin => LCtx.renSide_preimage hz hlin)
          (hinj_ext (Γ' := LCtx.renSide ρ w11 (LCtx.renSide ρ w10 Γ'))
            fun x1 x2 ax h1 h2 hlin heq =>
              hinj x1 x2 ax (hs1.2.1 _ _ (hs2.1 _ _ h1)) (hs1.2.1 _ _ (hs2.1 _ _ h2)) hlin heq))
        (ih3 (liftRen ρ)
          (hρ_ext_renSide2 hρ hs1.2.1 hs2.2.1 cr.1)
          (hback_ext (Γ' := LCtx.renSide ρ w12 (LCtx.renSide ρ w10 Γ'))
            fun z az hz hlin => LCtx.renSide_preimage hz hlin)
          (hinj_ext (Γ' := LCtx.renSide ρ w12 (LCtx.renSide ρ w10 Γ'))
            fun x1 x2 ax h1 h2 hlin heq =>
              hinj x1 x2 ax (hs1.2.1 _ _ (hs2.2.1 _ _ h1)) (hs1.2.1 _ _ (hs2.2.1 _ _ h2)) hlin heq))
        hperm
        (allNonLin_renSide hAN1)
        (allNonLin_renSide hAN2)
  | lUnroll hs _ hwf _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      rename_i y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lUnroll hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        hwf
        (ih2 (liftRen ρ) (hρ_ext_renSide hρ hs.2.1)
          (hback_ext (Γ' := LCtx.renSide ρ y8 Γ')
            fun z az hz hlin => LCtx.renSide_preimage hz hlin)
          (hinj_ext (Γ' := LCtx.renSide ρ y8 Γ') c2.2))
  | lGet _ ih => intro m Γ' ρ hρ hback hinj; exact .lGet (ih ρ hρ hback hinj)
  | lReplace hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lReplace hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 ρ c2.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c2.2)
  | lProjRefFst _ ih => intro m Γ' ρ hρ hback hinj; exact .lProjRefFst (ih ρ hρ hback hinj)
  | lProjRefSnd _ ih => intro m Γ' ρ hρ hback hinj; exact .lProjRefSnd (ih ρ hρ hback hinj)
  | lWithAlgPass hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      rename_i q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lWithAlgPass hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 (liftRen ρ) (hρ_ext_renSide hρ hs.2.1)
          (hback_ext (Γ' := LCtx.renSide ρ q8 Γ')
            fun z az hz hlin => LCtx.renSide_preimage hz hlin)
          (hinj_ext (Γ' := LCtx.renSide ρ q8 Γ') c2.2))
  | lWithAlgAct hs _ hwf hbody hob hAN2 ihv ihb =>
      intro m Γ' ρ hρ hback hinj
      rename_i s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lWithAlgAct hs'
        (ihv ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        hwf
        (fun ST' p hle hlen hmono hact =>
          ihb ST' p hle hlen hmono hact (liftRen ρ)
            (hρ_ext_renSide hρ hs.2.1)
            (hback_ext (Γ' := LCtx.renSide ρ s10 Γ')
              fun z az hz hlin => LCtx.renSide_preimage hz hlin)
            (hinj_ext (Γ' := LCtx.renSide ρ s10 Γ') c2.2))
        hob
        (allNonLin_renSide hAN2)
  | lResume hs _ _ ih1 ih2 =>
      intro m Γ' ρ hρ hback hinj
      have hs' := LCtx.split_ren hs hρ hback hinj
      have c1 := renSide_conds hs.1 hρ hinj
      have c2 := renSide_conds hs.2.1 hρ hinj
      exact .lResume hs'
        (ih1 ρ c1.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c1.2)
        (ih2 ρ c2.1 (fun z az hz hlin => LCtx.renSide_preimage hz hlin) c2.2)
  | lAllocLin hAN hlt hst =>
      intro m Γ' ρ hρ hback hinj
      exact .lAllocLin (allNonLin_ren hback hAN) hlt hst
  | lConsumeLin _ ih =>
      intro m Γ' ρ hρ hback hinj
      exact .lConsumeLin (ih ρ hρ hback hinj)


/-! ## 8d. Support lemmas for substitution -/

theorem LCtx.allNonLin_prefix {n : Nat} {Γ : LCtx n} {k : Nat} {hk : k ≤ n}
    (h : LCtx.allNonLin Γ) : LCtx.allNonLin (LCtx.prefix k hk Γ) :=
  fun j ax hj => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ax hj

theorem LCtx.prefix_split {n : Nat} {Γ Γ1 Γ2 : LCtx n} {k : Nat} {hk : k ≤ n}
    (hs : LCtx.split Γ Γ1 Γ2) :
    LCtx.split (LCtx.prefix k hk Γ) (LCtx.prefix k hk Γ1) (LCtx.prefix k hk Γ2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j ax hj
    exact hs.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ax hj
  · intro j ax hj
    exact hs.2.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ax hj
  · intro j ax hj hlin
    have hgz : Γ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = some ax := hj
    have hsplit := hs.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ax hgz hlin
    constructor
    · rcases hsplit.1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro ⟨h1, h2⟩
      exact hsplit.2 ⟨h1, h2⟩

theorem LCtx.prefix_extend {n : Nat} {Γ : LCtx n} {k : Nat} {hk : k ≤ n} {a : RTy} :
    LCtx.prefix (k + 1) (Nat.succ_le_succ hk) (RCtx.extend a Γ) =
      RCtx.extend a (LCtx.prefix k hk Γ) := by
  funext j
  refine Fin.cases (motive := fun j : Fin (k + 1) =>
      LCtx.prefix (k + 1) (Nat.succ_le_succ hk) (RCtx.extend a Γ) j =
        RCtx.extend a (LCtx.prefix k hk Γ) j) ?_ ?_ j
  · rfl
  · intro i; rfl

theorem LCtx.prefix_filterWf {n : Nat} {Γ : LCtx n} {k : Nat} {hk : k ≤ n} {r : Nat} :
    LCtx.prefix k hk (RCtx.filterWf r Γ) = RCtx.filterWf r (LCtx.prefix k hk Γ) := by
  funext j
  rfl

/-- If every live suffix variable contributes `[]`, the substituted-ownership mask is
    empty. -/
theorem LCtx.maskedOwners_nil {n : Nat} {Γ : LCtx n} {k : Nat} {Oσ : Fin n → List Loc}
    (h : ∀ j aj, Γ j = some aj → k ≤ j → Oσ j = []) :
    LCtx.maskedOwners n Γ k Oσ = [] := by
  induction n with
  | zero => rfl
  | succ j ih =>
      simp only [LCtx.maskedOwners, LCtx.headOwner]
      rw [ih (fun x ax hx hle =>
        h ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_succ j)⟩ ax hx hle)]
      cases hΓ : Γ ⟨j, Nat.lt_succ_self j⟩ with
      | none => simp [hΓ]
      | some aj =>
          by_cases hkj : k ≤ j
          · have hO : Oσ ⟨j, Nat.lt_succ_self j⟩ = [] :=
              h ⟨j, Nat.lt_succ_self j⟩ aj hΓ hkj
            simp [hΓ, hkj, hO]
          · simp [hΓ, hkj]

/-- Moving a cons to the front of a concatenation. -/
theorem perm_suffix_cons {α : Type} (y : α) (l₁ l₂ : List α) :
    List.Perm (l₁ ++ y :: l₂) (y :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact List.Perm.refl _
  | cons z l₁ ih =>
      refine List.Perm.trans (List.Perm.cons z ih) (List.Perm.swap y z (l₁ ++ l₂))

/-- Swapping two blocks of a concatenation. -/
theorem perm_append_comm {α : Type} : ∀ (l₁ l₂ : List α),
    List.Perm (l₁ ++ l₂) (l₂ ++ l₁) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp
  | cons x l₁ ih =>
      intro l₂
      induction l₂ with
      | nil => simp
      | cons y l₂ ih2 =>
          refine List.Perm.trans (List.Perm.cons x (perm_suffix_cons y l₁ l₂)) ?_
          refine List.Perm.trans (List.Perm.swap y x (l₁ ++ l₂)) ?_
          exact List.Perm.cons y ih2

/-- Re-associating a split ownership assembly. -/
theorem perm_split_owners {α : Type} {A1 A2 C B1 B2 : List α}
    (hAB : List.Perm (A1 ++ A2) C) :
    List.Perm ((A1 ++ B1) ++ (A2 ++ B2)) (C ++ (B1 ++ B2)) := by
  refine List.Perm.trans ?_ (List.Perm.append hAB (List.Perm.refl _))
  -- (A1 ++ B1) ++ (A2 ++ B2) ~ (A1 ++ A2) ++ (B1 ++ B2)
  simp only [List.append_assoc]
  refine List.Perm.trans ?_ (List.Perm.refl _)
  -- A1 ++ (B1 ++ (A2 ++ B2)) ~ A1 ++ ((A2 ++ B1) ++ B2)
  refine List.Perm.append (List.Perm.refl A1) ?_
  refine List.Perm.trans ?_ (List.Perm.refl _)
  -- B1 ++ (A2 ++ B2) ~ (A2 ++ B1) ++ B2
  refine List.Perm.trans (perm_append_comm B1 (A2 ++ B2)) ?_
  simp only [List.append_assoc]
  refine List.Perm.trans ?_ (List.Perm.refl _)
  -- (A2 ++ B2) ++ B1 ~ A2 ++ (B2 ++ B1)
  refine List.Perm.append (List.Perm.refl A2) ?_
  refine List.Perm.trans ?_ (List.Perm.refl _)
  -- B2 ++ B1 ~ B1 ++ B2
  exact perm_append_comm B2 B1

/-- Shifting the substituted-ownership list under one binder. -/
def LCtx.shiftO {n : Nat} (Oσ : Fin n → List Loc) : Fin (n + 1) → List Loc := fun y =>
  if h : 0 < y.val then Oσ ⟨y.val - 1, by omega⟩ else []

/-- Inserting a non-contributing binder commutes with the mask. -/
theorem LCtx.maskedOwners_shift {n : Nat} {Γ : LCtx n} {k : Nat} {Oσ : Fin n → List Loc}
    {a : RTy} :
    LCtx.maskedOwners (n + 1) (RCtx.extend a Γ) (k + 1) (LCtx.shiftO Oσ) =
      LCtx.maskedOwners n Γ k Oσ := by
  induction n with
  | zero =>
      simp [LCtx.maskedOwners, LCtx.headOwner, LCtx.shiftO, RCtx.extend]
  | succ j ih =>
      show
        (LCtx.headOwner (RCtx.extend a Γ) (j + 1) (Nat.lt_succ_self (j + 1)) (k + 1)
            (LCtx.shiftO Oσ) ++
          LCtx.maskedOwners (j + 1)
            (fun i : Fin (j + 1) => RCtx.extend a Γ ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩)
            (k + 1)
            (fun i : Fin (j + 1) => LCtx.shiftO Oσ ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩)) =
        (LCtx.headOwner Γ j (Nat.lt_succ_self j) k Oσ ++
          LCtx.maskedOwners j
            (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
            k
            (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩))
      have hE : RCtx.extend a Γ ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ =
          Γ ⟨j, Nat.lt_succ_self j⟩ := rfl
      simp only [LCtx.headOwner]
      rw [hE]
      have hhead :
          (match Γ ⟨j, Nat.lt_succ_self j⟩ with
           | some _ => if k + 1 ≤ j + 1 then
                 LCtx.shiftO Oσ ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ else []
           | none => []) =
          (match Γ ⟨j, Nat.lt_succ_self j⟩ with
           | some _ => if k ≤ j then Oσ ⟨j, Nat.lt_succ_self j⟩ else []
           | none => []) := by
        cases hΓ : Γ ⟨j, Nat.lt_succ_self j⟩ with
        | none => simp [hΓ]
        | some aj =>
            by_cases hkj : k ≤ j
            · simp [hΓ, hkj, LCtx.shiftO, Nat.succ_le_succ_iff]
            · simp [hΓ, hkj, LCtx.shiftO, Nat.succ_le_succ_iff]
      rw [hhead]
      have htail :
          (LCtx.maskedOwners (j + 1)
            (fun i : Fin (j + 1) => RCtx.extend a Γ ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩)
            (k + 1)
            (fun i : Fin (j + 1) => LCtx.shiftO Oσ ⟨i.val,
              Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩)) =
          (LCtx.maskedOwners (j + 1)
            (RCtx.extend a
              (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩))
            (k + 1)
            (LCtx.shiftO
              (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩))) := by
        have hc : (fun i : Fin (j + 1) => RCtx.extend a Γ ⟨i.val,
            Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩) =
            RCtx.extend a (fun i : Fin j => Γ ⟨i.val,
            Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) := by
          funext i
          refine Fin.cases (motive := fun i : Fin (j + 1) =>
              (fun i' : Fin (j + 1) => RCtx.extend a Γ ⟨i'.val,
                  Nat.lt_of_lt_of_le i'.isLt (Nat.le_succ (j + 1))⟩) i =
                RCtx.extend a (fun i' : Fin j => Γ ⟨i'.val,
                  Nat.lt_of_lt_of_le i'.isLt (Nat.le_succ j)⟩) i) ?_ ?_ i
          · rfl
          · intro i'; rfl
        have ho : (fun i : Fin (j + 1) => LCtx.shiftO Oσ ⟨i.val,
            Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (j + 1))⟩) =
            LCtx.shiftO (fun i : Fin j => Oσ ⟨i.val,
            Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) := by
          funext i
          refine Fin.cases (motive := fun i : Fin (j + 1) =>
              (fun i' : Fin (j + 1) => LCtx.shiftO Oσ ⟨i'.val,
                  Nat.lt_of_lt_of_le i'.isLt (Nat.le_succ (j + 1))⟩) i =
                LCtx.shiftO (fun i' : Fin j => Oσ ⟨i'.val,
                  Nat.lt_of_lt_of_le i'.isLt (Nat.le_succ j)⟩) i) ?_ ?_ i
          · rfl
          · intro i'; rfl
        rw [hc, ho]
      rw [htail]
      simp [ih]

/-- Lift the closed-value premise under one binder. -/
theorem hσ_shift {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : LCtx n} {k : Nat}
    (hk : k ≤ n) {v : Fin n → EVal 0} {Oσ : Fin n → List Loc} {a : RTy}
    (hσ : ∀ x ax, Γ x = some ax → k ≤ x.val →
      LinTyping ST bound RCtx.empty (v x) ax (Oσ x)) :
    ∀ x ax, (RCtx.extend a Γ) x = some ax → k + 1 ≤ x.val →
      LinTyping ST bound RCtx.empty (liftV v x) ax (LCtx.shiftO Oσ x) := by
  intro x ax hx hle
  have hpos : 0 < x.val := by omega
  have hxs : x = Fin.succ ⟨x.val - 1, by omega⟩ :=
    Fin.eq_of_val_eq (by simp [Fin.succ]; omega)
  have hx' : RCtx.extend a Γ (Fin.succ ⟨x.val - 1, by omega⟩) = some ax := by
    rw [← hxs]
    exact hx
  simp only [RCtx.extend, Fin.cases_succ] at hx'
  have hne : x.val ≠ 0 := by omega
  simp only [liftV, LCtx.shiftO, dif_neg hne, dif_pos hpos]
  have hidx : x.val - 1 < n := by
    have hlt := x.isLt
    omega
  have hle' : k ≤ x.val - 1 := by omega
  exact hσ ⟨x.val - 1, hidx⟩ ax hx' hle' 


/-- The mask consists of exactly the one live suffix variable's ownership. -/
theorem LCtx.maskedOwners_single {n : Nat} {Γ : LCtx n} {k : Nat} {Oσ : Fin n → List Loc}
    {x : Fin n} {ax : RTy}
    (hx : Γ x = some ax) (hkx : k ≤ x.val)
    (hne : ∀ j aj, Γ j = some aj → k ≤ j → j ≠ x → Oσ j = []) :
    LCtx.maskedOwners n Γ k Oσ = Oσ x := by
  induction n with
  | zero => exact absurd hx (fun _ => Fin.elim0 x)
  | succ j ih =>
      simp only [LCtx.maskedOwners, LCtx.headOwner]
      by_cases hxj : x.val = j
      · -- the head owns Oσ x, the tail is empty
        have heq : x = ⟨j, Nat.lt_succ_self j⟩ := Fin.eq_of_val_eq hxj
        rw [heq] at hx hkx ⊢
        cases hΓ : Γ ⟨j, Nat.lt_succ_self j⟩ with
        | none => simp [hΓ] at hx
        | some aj =>
            have htail : LCtx.maskedOwners j
                (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) k
                (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) = [] :=
              LCtx.maskedOwners_nil (fun jj aj hjj hle =>
                hne ⟨jj.val, Nat.lt_of_lt_of_le jj.isLt (Nat.le_succ j)⟩ aj hjj hle
                  (fun heq2 => by
                    have h2 : (jj : Nat) = x.val := congrArg Fin.val heq2
                    have hlt := jj.isLt
                    omega))
            simp only [LCtx.headOwner, hΓ, hkx]
            rw [htail]
            simp
      · -- x lives strictly below j: head is empty, tail inducts
        have hemb : x.val < j := by
          have hlt := x.isLt
          omega
        have htailcond : ∀ jj aj,
            (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) jj = some aj →
            k ≤ jj.val → jj ≠ ⟨x.val, hemb⟩ →
            (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩) jj = [] :=
          fun jj aj hjj hle hne' =>
            hne ⟨jj.val, Nat.lt_of_lt_of_le jj.isLt (Nat.le_succ j)⟩ aj hjj hle
              (fun heq2 => hne' (Fin.eq_of_val_eq (by
                have h2 : (jj : Nat) = x.val := congrArg Fin.val heq2
                exact h2)))
        cases hΓ : Γ ⟨j, Nat.lt_succ_self j⟩ with
        | none =>
            simp only [hΓ, List.nil_append]
            rw [@ih (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
              (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
              ⟨x.val, hemb⟩ hx (by omega) htailcond]
        | some aj =>
            have hkj : k ≤ j := Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hemb)
            have hO : Oσ ⟨j, Nat.lt_succ_self j⟩ = [] :=
              hne ⟨j, Nat.lt_succ_self j⟩ aj hΓ hkj
                (fun heq2 => absurd
                  (congrArg Fin.val heq2 : (j : Nat) = x.val).symm hxj)
            simp only [hΓ, hO, List.nil_append]
            rw [@ih (fun i : Fin j => Γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
              (fun i : Fin j => Oσ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ j)⟩)
              ⟨x.val, hemb⟩ hx (by omega) htailcond]
            simp [hkj]

/-- Non-linearity survives `filterWf`. -/
theorem allNonLin_filterWf {n : Nat} {Γ : LCtx n} {r : Nat} (h : LCtx.allNonLin Γ) :
    LCtx.allNonLin (RCtx.filterWf r Γ) :=
  fun y ay hy => h y ay (rty_filterWf_inv hy).1

/-- Parallel substitution along a closed substitution: substituted values contribute
    their obligations exactly where the mask says, and when every live suffix
    variable is non-linear the ownership list is unchanged. -/
theorem lin_sub : ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat}
    {Γ : LCtx n} {t : ETerm s n} {a : RTy} {O_t : List Loc},
    LinTyping ST bound Γ t a O_t →
    ∀ (k : Nat) (hk : k ≤ n) (v : Fin n → EVal 0) (Oσ : Fin n → List Loc),
    (∀ x ax, Γ x = some ax → k ≤ x.val →
        LinTyping ST bound RCtx.empty (v x) ax (Oσ x)) →
    ∃ O', LinTyping ST bound (LCtx.prefix k hk Γ)
        (subETerm (liftSubK k hk v) t) a O' ∧
      O'.Perm (LCtx.maskedOwners n Γ k Oσ ++ O_t) ∧
      ((∀ j aj, Γ j = some aj → k ≤ j → Oσ j = []) → O' = O_t) := by
  intro ST bound s n Γ t a _ h k hk v Oσ hσ
  revert hσ Oσ v hk k
  induction h with
  | lVar hx hwf hexc =>
      intro k hk v Oσ hσ
      rename_i x ax
      by_cases hkx : k ≤ x.val
      · have hsingle : LCtx.maskedOwners _ _ _ _ = Oσ x :=
          LCtx.maskedOwners_single hx hkx (fun j aj hj hle hjne =>
            linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hexc j aj hjne hj))
        simp only [subETerm, liftSubK, hkx]
        refine ⟨Oσ x, ?_, ?_, ?_⟩
        · apply lin_ren (hσ x ax hx hkx) (Fin.elim0)
            (fun y ay hay => absurd hay rctx_empty_ne)
            (fun z az hz hlin => by
              have hf : az.isLin = false := by
                apply hexc ⟨z.val, Nat.lt_of_lt_of_le z.isLt hk⟩ az
                · intro heq
                  have hvc : (z.val : Nat) = x.val := congrArg Fin.val heq
                  have hzl := z.isLt
                  omega
                · simpa [LCtx.prefix] using hz
              rw [hlin] at hf
              cases hf)
            (fun x1 x2 ax1 h1 h2 _ _ => absurd h1 rctx_empty_ne)
        · rw [hsingle]
          simp only [List.append_nil]
          exact List.Perm.refl _
        · intro hcond
          rw [hcond x ax hx hkx]
      · simp only [subETerm, liftSubK]
        rw [dif_neg hkx]
        have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
          LCtx.maskedOwners_nil (fun j aj hj hle =>
            linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl
              (hexc ⟨j.val, j.isLt⟩ aj (fun heq => by
                have hvc : (j : Nat) = x.val := congrArg Fin.val heq
                omega) hj))
        refine ⟨[], ?_, ?_, ?_⟩
        · refine .lVar ?_ hwf ?_
          · exact hx
          · intro y ay hy hgy
            apply hexc ⟨y.val, Nat.lt_of_lt_of_le y.isLt hk⟩ ay
            · intro heq
              have hve : (y.val : Nat) = x.val := congrArg Fin.val heq
              exact hy (Fin.eq_of_val_eq hve)
            · exact hgy
        · simp only [hnil, List.append_nil]; exact List.Perm.refl _
        · intro _; rfl
  | lUnit hAN =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lUnit (LCtx.allNonLin_prefix hAN)
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lLoc hAN hlt hst hcell hwf =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lLoc (LCtx.allNonLin_prefix hAN) hlt hst hcell hwf
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lLinLoc hAN hlt hst hcl =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨?wit, ?typ, ?prm, ?noi⟩
      case typ => exact .lLinLoc (LCtx.allNonLin_prefix hAN) hlt hst hcl
      case prm => simp only [hnil, List.append_nil]; exact List.Perm.refl _
      case noi => intro _; rfl
  | lAlgPass hAN hwf =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lAlgPass (LCtx.allNonLin_prefix hAN) hwf
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lAlgAct hAN hwf =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lAlgAct (LCtx.allNonLin_prefix hAN) hwf
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lContP hAN hlt =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lContP (LCtx.allNonLin_prefix hAN) hlt
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lContD hAN hwf =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lContD (LCtx.allNonLin_prefix hAN) hwf
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lAllocLin hAN hlt hst =>
      intro k hk v Oσ hσ
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil (fun j aj hj hle =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl (hAN j aj hj))
      simp only [subETerm]
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lAllocLin (LCtx.allNonLin_prefix hAN) hlt hst
      · simp only [hnil, List.append_nil]; exact List.Perm.refl _
      · intro _; rfl
  | lInl _ hwf ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lInl ht hwf, hp, hn⟩
  | lInr _ hwf ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lInr ht hwf, hp, hn⟩
  | lRoll _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lRoll ht, hp, hn⟩
  | lVal _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lVal ht, hp, hn⟩
  | lGet _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lGet ht, hp, hn⟩
  | lProjRefFst _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lProjRefFst ht, hp, hn⟩
  | lProjRefSnd _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lProjRefSnd ht, hp, hn⟩
  | lConsumeLin _ ih =>
      intro k hk v Oσ hσ
      obtain ⟨O', ht, hp, hn⟩ := ih k hk v Oσ hσ
      simp only [subETerm]
      exact ⟨O', .lConsumeLin ht, hp, hn⟩
  | lPair hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle)
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      simp only [subETerm]
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lPair (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => hcond j aj (hs.2.1 j aj hj) hle)]
  | lApp hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle)
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      simp only [subETerm]
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lApp (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => hcond j aj (hs.2.1 j aj hj) hle)]
  | lReplace hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle)
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      simp only [subETerm]
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lReplace (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => hcond j aj (hs.2.1 j aj hj) hle)]
  | lResume hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle)
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      simp only [subETerm]
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lResume (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => hcond j aj (hs.2.1 j aj hj) hle)]


  | lLam hAN hle hwfa hwfb hbody ih =>
      intro k hk v Oσ hσ
      rename_i rr
      trace_state
      have hσb : ∀ x ax, (RCtx.extend a (RCtx.filterWf rr Γ)) x = some ax → k + 1 ≤ x.val →
          LinTyping ST bound RCtx.empty (liftV v x) ax (LCtx.shiftO Oσ x) :=
        hσ_shift (hk := hk) (fun x ax hx hle' => hσ x ax (rty_filterWf_inv hx).1 hle')
      have hnil : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil
          (fun j aj hj hle' =>
            linValO_nonlin_owns_nothing (hσb j aj hj hle') rfl
              (allNonLin_filterWf hAN ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
                (extend_succ_eq (by have hlt := j.isLt; omega) hj)))
      obtain ⟨O', ht, hp, hn⟩ := ih (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ) hσb
      rw [← liftSub_liftSubK hk v] at ht
      rw [LCtx.prefix_extend] at ht
      rw [LCtx.prefix_filterWf] at ht
      simp only [subETerm] at ht ⊢
      rw [hnil] at hp
      simp only [List.append_nil] at hp
      have hO' : O' = [] := List.Perm.eq_nil hp
      rw [hO'] at ht
      refine ⟨[], ?_, ?_, ?_⟩
      · exact .lLam (LCtx.allNonLin_prefix hAN) hle hwfa hwfb ht
      · simp only [hnil, List.append_nil]
        exact List.Perm.refl _
      · intro _; rfl
  | lLetReg hs _ hawf hbwf _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ)
        (hσ_shift (hk := hk) (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle))
      rw [← liftSub_liftSubK hk v] at ht2
      rw [LCtx.prefix_extend] at ht2
      rw [LCtx.maskedOwners_shift] at hp2
      simp only [subETerm] at ht1 ht2 ⊢
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lLetReg (LCtx.prefix_split hs) ht1 hawf hbwf ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => by
            have hpos : 0 < j.val := by omega
            have hg := hs.2.1 ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
              (extend_succ_eq hpos hj)
            have hkj : k ≤ j.val - 1 := by omega
            simp only [LCtx.shiftO]
            rw [dif_pos hpos]
            exact hcond ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj hg hkj)]
  | lSplit hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 (k + 2) (by omega) (liftV (liftV v))
        (LCtx.shiftO (LCtx.shiftO Oσ))
        (hσ_shift (hk := Nat.succ_le_succ hk)
          (hσ_shift (hk := hk) (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle)))
      rw [← liftSub_liftSubK (Nat.succ_le_succ hk) (liftV v)] at ht2
      rw [← liftSub_liftSubK hk v] at ht2
      rw [LCtx.prefix_extend] at ht2
      rw [LCtx.prefix_extend] at ht2
      rw [LCtx.maskedOwners_shift] at hp2
      rw [LCtx.maskedOwners_shift] at hp2
      simp only [subETerm] at ht1 ht2 ⊢
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lSplit (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => by
            have hpos : 0 < j.val := by omega
            have hx1 := extend_succ_eq hpos hj
            have hpos2 : 0 < (⟨j.val - 1, by have hlt := j.isLt; omega⟩ : Fin (n + 1)).val := by
              have hlt := j.isLt
              omega
            have hg := extend_succ_eq hpos2 hx1
            have heq : (⟨j.val - 1, by have hlt := j.isLt; omega⟩ : Fin (n + 1)).val - 1 =
                j.val - 2 := by simp; omega
            rw [heq] at hg
            have hkj : k ≤ j.val - 2 := by omega
            simp only [LCtx.shiftO]
            rw [dif_pos hpos]
            rw [dif_pos (by have hlt := j.isLt; omega)]
            rw [heq]
            exact hcond ⟨j.val - 2, by have hlt := j.isLt; omega⟩ aj
              (hs.2.1 ⟨j.val - 2, by have hlt := j.isLt; omega⟩ aj hg) hkj)]
  | lUnroll hs _ hwf _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ)
        (hσ_shift (hk := hk) (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle))
      rw [← liftSub_liftSubK hk v] at ht2
      rw [LCtx.prefix_extend] at ht2
      rw [LCtx.maskedOwners_shift] at hp2
      simp only [subETerm] at ht1 ht2 ⊢
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lUnroll (LCtx.prefix_split hs) ht1 hwf ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => by
            have hpos : 0 < j.val := by omega
            have hg := hs.2.1 ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
              (extend_succ_eq hpos hj)
            have hkj : k ≤ j.val - 1 := by omega
            simp only [LCtx.shiftO]
            rw [dif_pos hpos]
            exact hcond ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj hg hkj)]
  | lWithAlgPass hs _ _ ih1 ih2 =>
      intro k hk v Oσ hσ
      obtain ⟨O1', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      obtain ⟨O2', ht2, hp2, hn2⟩ := ih2 (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ)
        (hσ_shift (hk := hk) (fun x ax hx hle => hσ x ax (hs.2.1 x ax hx) hle))
      rw [← liftSub_liftSubK hk v] at ht2
      rw [LCtx.prefix_extend] at ht2
      rw [LCtx.maskedOwners_shift] at hp2
      simp only [subETerm] at ht1 ht2 ⊢
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      refine ⟨O1' ++ O2', ?_, ?_, ?_⟩
      · exact .lWithAlgPass (LCtx.prefix_split hs) ht1 ht2
      · exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hglue)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle),
          hn2 (fun j aj hj hle => by
            have hpos : 0 < j.val := by omega
            have hg := hs.2.1 ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
              (extend_succ_eq hpos hj)
            have hkj : k ≤ j.val - 1 := by omega
            simp only [LCtx.shiftO]
            rw [dif_pos hpos]
            exact hcond ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj hg hkj)]



  | lCase hs1 hs2 _ _ _ hperm hAN1 hAN2 ih1 ih2 ih3 =>
      intro k hk v Oσ hσ
      trace_state
      obtain ⟨Ov', ht1, hp1, hn1⟩ := ih1 k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs1.1 x ax hx) hle)
      obtain ⟨O1', ht2, hp2, hn2⟩ := ih2 (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ)
        (hσ_shift (hk := hk) (fun x ax hx hle =>
          hσ x ax (hs1.2.1 x ax (hs2.1 x ax hx)) hle))
      obtain ⟨O2', ht3, hp3, hn3⟩ := ih3 (k + 1) (Nat.succ_le_succ hk) (liftV v) (LCtx.shiftO Oσ)
        (hσ_shift (hk := hk) (fun x ax hx hle =>
          hσ x ax (hs1.2.1 x ax (hs2.2.1 x ax hx)) hle))
      rw [← liftSub_liftSubK hk v] at ht2 ht3
      rw [LCtx.prefix_extend] at ht2 ht3
      rw [LCtx.maskedOwners_shift] at hp2
      simp only [subETerm]
      have hn2m : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil
          (fun j aj hj hle =>
            linValO_nonlin_owns_nothing
              (hσ j aj (hs1.2.1 j aj (hs2.2.1 j aj hj)) hle) rfl (hAN2 j aj hj))
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs1 (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      have hglue2 : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs2 (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj (hs1.2.1 j aj hj) hle) rfl hln)
      rw [hn2m] at hglue2
      simp only [List.append_nil] at hglue2
      refine ⟨Ov' ++ O1', ?_, ?_, ?_⟩
      · exact .lCase (LCtx.prefix_split hs1) (LCtx.prefix_split hs2) ht1 ht2 ht3
          hperm hAN1 hAN2
      · have hAB : List.Perm (_ ++ _) _ :=
          List.Perm.trans (List.Perm.append (List.Perm.refl _) hglue2) hglue
        exact List.Perm.trans (List.Perm.append hp1 hp2) (perm_split_owners hAB)
      · intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs1.1 j aj hj) hle),
          hn2 (fun j aj hj hle => by
            have hpos : 0 < j.val := by omega
            have hg := extend_succ_eq hpos hj
            have hkj : k ≤ j.val - 1 := by omega
            simp only [LCtx.shiftO]
            rw [dif_pos hpos]
            exact hcond ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
              (hs1.2.1 ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj
                (hs2.1 ⟨j.val - 1, by have hlt := j.isLt; omega⟩ aj hg)) hkj)]
  | lWithAlgAct hs _ hwf hbody hob hAN2 ihv ihb =>
      intro k hk v Oσ hσ
      trace_state
      obtain ⟨Ov', ht1, hp1, hn1⟩ := ihv k hk v Oσ
        (fun x ax hx hle => hσ x ax (hs.1 x ax hx) hle)
      simp only [subETerm]
      have hn2m : LCtx.maskedOwners _ _ _ _ = [] :=
        LCtx.maskedOwners_nil
          (fun j aj hj hle =>
            linValO_nonlin_owns_nothing (hσ j aj (hs.2.1 j aj hj) hle) rfl (hAN2 j aj hj))
      have hglue : List.Perm (_ ++ _) _ :=
        LCtx.maskedOwners_split hs (fun j aj hj hle hln =>
          linValO_nonlin_owns_nothing (hσ j aj hj hle) rfl hln)
      rw [hn2m] at hglue
      refine ⟨?wit, ?typ, ?prm, ?noi⟩
      case typ =>
        exact .lWithAlgAct (LCtx.prefix_split hs) ht1 hwf
          (fun ST' p hle hlen hmono hact => by
            obtain ⟨Ob', ht2, hp2, hn2⟩ := ihb ST' p hle hlen hmono hact
            rw [← liftSub_liftSubK hk v] at ht2
            rw [LCtx.prefix_extend] at ht2
            exact ht2)
          hob (LCtx.allNonLin_prefix hAN2)
      case prm =>
        exact List.Perm.trans (List.Perm.append hp1 (List.Perm.refl _))
          (perm_split_owners hglue)
      case noi =>
        intro hcond
        rw [hn1 (fun j aj hj hle => hcond j aj (hs.1 j aj hj) hle)]
        rfl

end Irinquia.Proofs
