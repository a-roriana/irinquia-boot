import Runtime
import Proofs.ObligFn

/-!
# Layer 1: single-shot continuation linearity, and the branch-cover predicates

This module owns the operational bookkeeping of the continuation layer of `Runtime.lean`:

* the occurrence counts `contOcc` / `stackContOcc` / `cellsContOcc` / `contOccCfg` and their
  `finSum` plumbing, together with substitution and renaming lemmas;
* the stack-slice invariants `ContSliceCtx` / `ContSliceOk`, the table invariant `ContTableOk`
  and the single-shot accounting invariant `ContAccounting`;
* the marking/allocating lemmas `contUsedFlag_mark_*`, `cellsContOcc_mark`,
  `contTableOk_markUsed`, `contTableOk_alloc` and the unreachability of the `.reentered` and
  `.dangled` traps.

The continuation-table invariant quantifies over the assignment-free branch-cover predicate
`StackCoverAll`, so the three cover predicates (`CoverAll`, `StackCoverAll`,
`StoreCoverAll`) are *defined* here, in the first Layer-1 module that mentions them.  Their
entire theory — store-irrelevance, renaming/substitution transport, region-exit transport and
the branch projections feeding the linear accounting — lives in `Proofs.MainSoundness`, which
imports this module.
-/

namespace Irinquia.Proofs

/-! ## 0. The branch-cover predicates

Defined here because `ContSliceOk` / `ContTableOk` quantify over `StackCoverAll`; the theory
is in `Proofs.MainSoundness` §§11.5–11.16.
-/

/-- **Assignment- and store-free branch cover.**  Every `.case` in `t` may select a branch
    only if the discarded branch's obligations are owned by the scrutinee and by the kept
    branch, for *every* obligation assignment at the node's own level **and every store**.

    Quantifying the store inside the clause (rather than reading it off the ambient
    parameter `S`) makes the predicate *store-uniform*: `CoverAll S t` and `CoverAll S' t`
    are definitionally equal, so every store-changing transition — `storeFree`,
    `storeUpdate`, `storeAllocLinear`, `storeConsumeLinear` — transports it by the identity,
    while the `.case` step instantiates the universally quantified store at the current one
    when it hands the clause to `linAccounting_caseInl_of_cover`. -/
def CoverAll (S : Store) : {n : Nat} → {s : TermSort} → ETerm s n → Prop
  | _, _, .var _        => True
  | _, _, .unit         => True
  | _, _, .loc _        => True
  | _, _, .lam e        => CoverAll S e
  | _, _, .recLam e     => CoverAll S e
  | _, _, .pair v1 v2   => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .inl v        => CoverAll S v
  | _, _, .inr v        => CoverAll S v
  | _, _, .roll v       => CoverAll S v
  | _, _, .algPass      => True
  | _, _, .algAct       => True
  | _, _, .contP _      => True
  | _, _, .contD _      => True
  | _, _, .capture       => True
  | _, _, .val v        => CoverAll S v
  | _, _, .app v1 v2    => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .letReg e1 e2 => CoverAll S e1 ∧ CoverAll S e2
  | _, _, .split v e    => CoverAll S v ∧ CoverAll S e
  | n, _, .case v e1 e2 =>
      CoverAll S v ∧ CoverAll S e1 ∧ CoverAll S e2 ∧
      (∀ (S' : Store) (σ : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ) e1 →
          l ∈ termObligsσ S' σ v ++ termObligsσ S' (liftOblig σ) e2) ∧
      (∀ (S' : Store) (σ : Fin n → List Loc) (l : Loc),
        l ∈ termObligsσ S' (liftOblig σ) e2 →
          l ∈ termObligsσ S' σ v ++ termObligsσ S' (liftOblig σ) e1)
  | _, _, .unroll v e   => CoverAll S v ∧ CoverAll S e
  | _, _, .fix v        => CoverAll S v
  | _, _, .absurd v     => CoverAll S v
  | _, _, .borReg _ e   => CoverAll S e
  | _, _, .refNew v     => CoverAll S v
  | _, _, .get v        => CoverAll S v
  | _, _, .replace v1 v2 => CoverAll S v1 ∧ CoverAll S v2
  | _, _, .projRef _ v  => CoverAll S v
  | _, _, .withAlgPass v e => CoverAll S v ∧ CoverAll S e
  | _, _, .withAlgAct v e  => CoverAll S v ∧ CoverAll S e
  | _, _, .resume vK _ v => CoverAll S vK ∧ CoverAll S v
  | _, _, .allocLin _   => True
  | _, _, .consumeLin v => CoverAll S v

/-- The stack-level form: every suspended `let` body is covered, in the full assignment-free
    sense, which is what `Step.letBind` needs when it substitutes an arbitrary value. -/
def StackCoverAll (S : Store) : List Frame → Prop
  | []                => True
  | .letCont e2 :: F  => CoverAll S e2 ∧ StackCoverAll S F
  | .letMark _ :: F   => StackCoverAll S F
  | .prompt _ :: F    => StackCoverAll S F

/-! ### 11.9b Single-shot continuation handles: occurrences and table invariants

The operational semantics of the continuation layer is unrestricted: `capture` splits the stack
at the innermost prompt into a fresh `ContCell`, `resumeContD` splices that cell's slice back in
front of the current stack and flips the cell's `used` flag, `resumeReentered` traps on a second
resumption and `resumeDangled` traps on a handle that names no cell.

The runtime typing `RTyping` is *table-free*: it cannot inspect the continuation table, so the
single-shot discipline lives in the configuration invariants, exactly like the linear-resource
accounting:

* `ContTableOk S K` — every cell's slice is a `unit`-context in *every* store and at *every*
  region bound, and is covered.  The store/bound polymorphism is what lets the invariant survive
  region entry, region exit and every store operation without re-typing the slices.
* `ContAccounting e F K` — while the cell `k` is unused the handle `.contD k` occurs exactly once
  in the running configuration (control expression, pending frames and the slices of the
  still-unused cells); once the cell is marked used it occurs nowhere.  A duplicated handle is
  therefore impossible, which is what rules out `.reentered`.
-/

/-- Sum of a `Fin n`-indexed family of naturals, by recursion on the index bound. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, h 0, ih (fun i => h i.succ)]

theorem finSum_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) : finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, h 0, ih (fun i => h i.succ), Nat.zero_add]

theorem finSum_one (f : Fin 1 → Nat) : finSum 1 f = f 0 := by
  simp only [finSum, Nat.add_zero]

theorem finSum_two (f : Fin 2 → Nat) : finSum 2 f = f 0 + f 1 := by
  simp only [finSum, Nat.add_zero]
  rfl

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [finSum, ih]
      omega

theorem finSum_add_mul {n : Nat} (f g c : Fin n → Nat) :
    finSum n (fun y => (f y + g y) * c y)
      = finSum n (fun y => f y * c y) + finSum n (fun y => g y * c y) := by
  rw [finSum_congr (fun i => Nat.add_mul _ _ _), finSum_add]

theorem finSum_add3_mul {n : Nat} (f g h c : Fin n → Nat) :
    finSum n (fun y => (f y + g y + h y) * c y)
      = finSum n (fun y => f y * c y) + finSum n (fun y => g y * c y)
        + finSum n (fun y => h y * c y) := by
  rw [finSum_congr (fun i => by rw [Nat.add_mul, Nat.add_mul]), finSum_add, finSum_add]

/-- The indicator sum of a single index: summing `1` at `y` and `0` elsewhere picks `c y`. -/
theorem finSum_delta {n : Nat} (y : Fin n) (c : Fin n → Nat) :
    finSum n (fun z => (if y = z then 1 else 0) * c z) = c y := by
  induction n with
  | zero => exact Fin.elim0 y
  | succ m ih =>
      cases y using Fin.cases with
      | zero =>
          simp only [finSum]
          have ht : finSum m (fun i => (if (0 : Fin (m + 1)) = i.succ then 1 else 0)
              * c i.succ) = 0 := by
            apply finSum_zero
            intro i
            have hne : ¬ ((0 : Fin (m + 1)) = i.succ) := fun h => absurd h.symm (Fin.succ_ne_zero i)
            simp [hne]
          rw [ht, Nat.add_zero]
          simp
      | succ j =>
          simp only [finSum]
          have h0 : (if (j.succ : Fin (m + 1)) = (0 : Fin (m + 1)) then 1 else 0) * c 0 = 0 := by
            have hne : ¬ ((j.succ : Fin (m + 1)) = 0) := Fin.succ_ne_zero j
            simp [hne]
          rw [h0, Nat.zero_add]
          refine (finSum_congr (fun i => ?_)).trans (ih j (fun i => c i.succ))
          have hiff : ((j.succ : Fin (m + 1)) = (i.succ : Fin (m + 1))) = (j = i) :=
            propext Fin.succ_inj
          simp only [hiff]

/-- The `oblCount` indicator of a variable written as a `Fin` equality. -/
theorem bit_beq_fin {n : Nat} (y z : Fin n) :
    bit (y.val == z.val) = if y = z then 1 else 0 := by
  by_cases h : y = z
  · subst h
    rw [nat_beq_self]
    simp [bit]
  · have hne : y.val ≠ z.val := fun hv => absurd (Fin.ext hv) h
    have hb : (y.val == z.val) = false := by
      cases hv : (y.val == z.val) with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp hv) hne
    rw [hb]
    simp [bit, h]

theorem finSum_delta_beq {n : Nat} (y : Fin n) (c : Fin n → Nat) :
    finSum n (fun z => bit (y.val == z.val) * c z) = c y := by
  refine (finSum_congr (fun z => ?_)).trans (finSum_delta y c)
  rw [bit_beq_fin]

/-- Syntactic count of the `.contD k` handles occurring in a term.  The count ignores binders
    (it counts *constructors*, not variables) and counts nothing inside a recursive closure,
    whose body is typed at region bound `0` and therefore cannot mention a handle at all. -/
def contOcc (k : ContId) : {n : Nat} → {s : TermSort} → ETerm s n → Nat
  | _, _, .var _        => 0
  | _, _, .unit         => 0
  | _, _, .loc _        => 0
  | _, _, .lam e        => contOcc k e
  | _, _, .recLam _     => 0
  | _, _, .capture      => 0
  | _, _, .pair v1 v2   => contOcc k v1 + contOcc k v2
  | _, _, .inl v        => contOcc k v
  | _, _, .inr v        => contOcc k v
  | _, _, .roll v       => contOcc k v
  | _, _, .algPass      => 0
  | _, _, .algAct       => 0
  | _, _, .contP _      => 0
  | _, _, .contD j      => if j = k then 1 else 0
  | _, _, .val v        => contOcc k v
  | _, _, .app v1 v2    => contOcc k v1 + contOcc k v2
  | _, _, .letReg e1 e2 => contOcc k e1 + contOcc k e2
  | _, _, .split v e    => contOcc k v + contOcc k e
  | _, _, .case v e1 e2 => contOcc k v + contOcc k e1 + contOcc k e2
  | _, _, .unroll v e   => contOcc k v + contOcc k e
  | _, _, .fix v        => contOcc k v
  | _, _, .absurd v     => contOcc k v
  | _, _, .borReg _ e   => contOcc k e
  | _, _, .refNew v     => contOcc k v
  | _, _, .get v        => contOcc k v
  | _, _, .replace v1 v2 => contOcc k v1 + contOcc k v2
  | _, _, .projRef _ v  => contOcc k v
  | _, _, .withAlgPass v e => contOcc k v + contOcc k e
  | _, _, .withAlgAct v e  => contOcc k v + contOcc k e
  | _, _, .resume vK _ v => contOcc k vK + contOcc k v
  | _, _, .allocLin _   => 0
  | _, _, .consumeLin v => contOcc k v

/-- The handles pending in the evaluation stack (only `letCont` frames carry code). -/
def stackContOcc (k : ContId) : List Frame → Nat
  | []                => 0
  | .letCont e2 :: F  => contOcc k e2 + stackContOcc k F
  | .letMark _ :: F   => stackContOcc k F
  | .prompt _ :: F    => stackContOcc k F

/-- The handles parked inside the slices of the *not yet resumed* continuation cells. -/
def cellsContOcc (k : ContId) : List ContCell → Nat
  | []           => 0
  | cell :: rest =>
      (match cell.used with
       | true  => 0
       | false => stackContOcc k cell.slice) + cellsContOcc k rest

/-- Every handle occurrence of a running configuration. -/
def contOccCfg (k : ContId) (e : EExpr 0) (F : List Frame) (K : List ContCell) : Nat :=
  contOcc k e + stackContOcc k F + cellsContOcc k K

theorem contOcc_ren (k : ContId) {n m : Nat} (ρ : Fin n → Fin m) :
    ∀ {s : TermSort} (e : ETerm s n), contOcc k (renETerm ρ e) = contOcc k e
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .loc _ => rfl
  | _, .lam e => contOcc_ren k (liftRen ρ) e
  | _, .recLam _ => rfl
  | _, .capture => rfl
  | _, .pair v1 v2 => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v1, contOcc_ren k ρ v2]
  | _, .inl v => contOcc_ren k ρ v
  | _, .inr v => contOcc_ren k ρ v
  | _, .roll v => contOcc_ren k ρ v
  | _, .algPass => rfl
  | _, .algAct => rfl
  | _, .contP _ => rfl
  | _, .contD _ => rfl
  | _, .val v => contOcc_ren k ρ v
  | _, .app v1 v2 => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v1, contOcc_ren k ρ v2]
  | _, .letReg e1 e2 => by
      simp only [renETerm, contOcc, contOcc_ren k ρ e1, contOcc_ren k (liftRen ρ) e2]
  | _, .split v e => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v, contOcc_ren k (liftRen (liftRen ρ)) e]
  | _, .case v e1 e2 => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v, contOcc_ren k (liftRen ρ) e1,
        contOcc_ren k (liftRen ρ) e2]
  | _, .unroll v e => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v, contOcc_ren k (liftRen ρ) e]
  | _, .fix v => contOcc_ren k ρ v
  | _, .absurd v => contOcc_ren k ρ v
  | _, .borReg _ e => contOcc_ren k (liftRen ρ) e
  | _, .refNew v => contOcc_ren k ρ v
  | _, .get v => contOcc_ren k ρ v
  | _, .replace v1 v2 => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v1, contOcc_ren k ρ v2]
  | _, .projRef _ v => contOcc_ren k ρ v
  | _, .withAlgPass v e => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v, contOcc_ren k (liftRen ρ) e]
  | _, .withAlgAct v e => by
      simp only [renETerm, contOcc, contOcc_ren k ρ v, contOcc_ren k (liftRen ρ) e]
  | _, .resume vK _ v => by
      simp only [renETerm, contOcc, contOcc_ren k ρ vK, contOcc_ren k ρ v]
  | _, .allocLin _ => rfl
  | _, .consumeLin v => contOcc_ren k ρ v

theorem liftSub_zero {n m : Nat} (σ : Fin n → EVal m) :
    liftSub σ (0 : Fin (n + 1)) = (ETerm.var 0 : EVal (m + 1)) := rfl

theorem liftSub_succ {n m : Nat} (σ : Fin n → EVal m) (i : Fin n) :
    liftSub σ i.succ = renETerm Fin.succ (σ i) := rfl

/-- Shifting a lifted sum back: the fresh binder carries no handles, so the sum over `n + 1`
    positions collapses to the sum over the original `n` positions. -/
theorem finSum_liftSub (k : ContId) {n m : Nat} (σ : Fin n → EVal m) (f : Fin (n + 1) → Nat) :
    finSum (n + 1) (fun z => f z * contOcc k (liftSub σ z))
      = finSum n (fun i => f i.succ * contOcc k (σ i)) := by
  simp only [finSum]
  rw [show contOcc k (liftSub σ 0) = 0 from rfl, Nat.mul_zero, Nat.zero_add]
  exact finSum_congr (fun i => by rw [liftSub_succ, contOcc_ren])

theorem finSum_liftSub2 (k : ContId) {n m : Nat} (σ : Fin n → EVal m)
    (f : Fin (n + 2) → Nat) :
    finSum (n + 2) (fun z => f z * contOcc k (liftSub (liftSub σ) z))
      = finSum n (fun i => f i.succ.succ * contOcc k (σ i)) :=
  (finSum_liftSub (k := k) (n := n + 1) (σ := liftSub σ) (f := f)).trans
    (finSum_liftSub (k := k) (n := n) (σ := σ) (f := fun z => f z.succ))

/-- Substitution multiplies the substituted value's handle count by the number of occurrences of
    the substituted variable: `#handles (e[y := v]) = #handles e + (occurrences of y) · #handles v`.
    This is the combinatorial core of the single-shot accounting. -/
theorem contOcc_subETerm (k : ContId) {n m : Nat} (σ : Fin n → EVal m) :
    ∀ {s : TermSort} (e : ETerm s n),
      contOcc k (subETerm σ e)
        = contOcc k e + finSum n (fun y => oblCount e y * contOcc k (σ y))
  | _, .var y => by
      simp only [subETerm, contOcc, oblCount]
      rw [finSum_delta_beq y (fun z => contOcc k (σ z)), Nat.zero_add]
  | _, .unit => by
      have hz : finSum n (fun y => oblCount (.unit : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .loc l => by
      have hz : finSum n (fun y => oblCount (.loc l : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .lam e => by
      have h1 := contOcc_subETerm k (liftSub σ) e
      have h2 := finSum_liftSub (σ := σ) (f := fun z => oblCount e z) k
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .recLam body => by
      have hz : finSum n (fun y => oblCount (.recLam body) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .capture => by
      have hz : finSum n (fun y => oblCount (.capture : ETerm .expr n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .pair v1 v2 => by
      have h1 := contOcc_subETerm k σ v1
      have h2 := contOcc_subETerm k σ v2
      have h3 : finSum n (fun y => (oblCount v1 y + oblCount v2 y) * contOcc k (σ y))
          = finSum n (fun y => oblCount v1 y * contOcc k (σ y))
            + finSum n (fun y => oblCount v2 y * contOcc k (σ y)) := by
        rw [finSum_congr (fun i => Nat.add_mul _ _ _), finSum_add]
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .inl v => contOcc_subETerm k σ v
  | _, .inr v => contOcc_subETerm k σ v
  | _, .roll v => contOcc_subETerm k σ v
  | _, .algPass => by
      have hz : finSum n (fun y => oblCount (.algPass : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .algAct => by
      have hz : finSum n (fun y => oblCount (.algAct : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .contP p => by
      have hz : finSum n (fun y => oblCount (.contP p : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .contD j => by
      have hz : finSum n (fun y => oblCount (.contD j : ETerm .val n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .val v => contOcc_subETerm k σ v
  | _, .app v1 v2 => by
      have h1 := contOcc_subETerm k σ v1
      have h2 := contOcc_subETerm k σ v2
      have h3 : finSum n (fun y => (oblCount v1 y + oblCount v2 y) * contOcc k (σ y))
          = finSum n (fun y => oblCount v1 y * contOcc k (σ y))
            + finSum n (fun y => oblCount v2 y * contOcc k (σ y)) := by
        rw [finSum_congr (fun i => Nat.add_mul _ _ _), finSum_add]
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .letReg e1 e2 => by
      have h1 := contOcc_subETerm k σ e1
      have h2 := contOcc_subETerm k (liftSub σ) e2
      have h3 := finSum_liftSub (σ := σ) (f := fun z => oblCount e2 z) k
      have h4 := finSum_add_mul (n := n) (f := fun y => oblCount e1 y)
        (g := fun y => oblCount e2 y.succ) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4]
      omega
  | _, .split v e => by
      have h1 := contOcc_subETerm k σ v
      have h2 := contOcc_subETerm k (liftSub (liftSub σ)) e
      have h3 := finSum_liftSub2 (σ := σ) (f := fun z => oblCount e z) k
      have h4 := finSum_add_mul (n := n) (f := fun y => oblCount v y)
        (g := fun y => oblCount e y.succ.succ) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4]
      omega
  | _, .case v e1 e2 => by
      have h1 := contOcc_subETerm k σ v
      have h2 := contOcc_subETerm k (liftSub σ) e1
      have h3 := contOcc_subETerm k (liftSub σ) e2
      have h4 := finSum_liftSub (σ := σ) (f := fun z => oblCount e1 z) k
      have h5 := finSum_liftSub (σ := σ) (f := fun z => oblCount e2 z) k
      have h6 := finSum_add3_mul (n := n) (f := fun y => oblCount v y)
        (g := fun y => oblCount e1 y.succ) (h := fun y => oblCount e2 y.succ)
        (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4, h5, h6]
      omega
  | _, .unroll v e => by
      have h1 := contOcc_subETerm k σ v
      have h2 := contOcc_subETerm k (liftSub σ) e
      have h3 := finSum_liftSub (σ := σ) (f := fun z => oblCount e z) k
      have h4 := finSum_add_mul (n := n) (f := fun y => oblCount v y)
        (g := fun y => oblCount e y.succ) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4]
      omega
  | _, .fix v => contOcc_subETerm k σ v
  | _, .absurd v => contOcc_subETerm k σ v
  | _, .borReg y e => by
      have h1 := contOcc_subETerm k (liftSub σ) e
      have h2 := finSum_liftSub (σ := σ) (f := fun z => oblCount e z) k
      have h4 := finSum_add_mul (n := n) (f := fun z => bit (y.val == z.val))
        (g := fun z => oblCount e z.succ) (c := fun z => contOcc k (σ z))
      have h3 := finSum_delta_beq y (fun z => contOcc k (σ z))
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .refNew v => contOcc_subETerm k σ v
  | _, .get v => contOcc_subETerm k σ v
  | _, .replace v1 v2 => by
      have h1 := contOcc_subETerm k σ v1
      have h2 := contOcc_subETerm k σ v2
      have h3 : finSum n (fun y => (oblCount v1 y + oblCount v2 y) * contOcc k (σ y))
          = finSum n (fun y => oblCount v1 y * contOcc k (σ y))
            + finSum n (fun y => oblCount v2 y * contOcc k (σ y)) := by
        rw [finSum_congr (fun i => Nat.add_mul _ _ _), finSum_add]
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .projRef _ v => contOcc_subETerm k σ v
  | _, .withAlgPass v e => by
      have h1 := contOcc_subETerm k σ v
      have h2 := contOcc_subETerm k (liftSub σ) e
      have h3 := finSum_liftSub (σ := σ) (f := fun z => oblCount e z) k
      have h4 := finSum_add_mul (n := n) (f := fun y => oblCount v y)
        (g := fun y => oblCount e y.succ) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4]
      omega
  | _, .withAlgAct v e => by
      have h1 := contOcc_subETerm k σ v
      have h2 := contOcc_subETerm k (liftSub σ) e
      have h3 := finSum_liftSub (σ := σ) (f := fun z => oblCount e z) k
      have h4 := finSum_add_mul (n := n) (f := fun y => oblCount v y)
        (g := fun y => oblCount e y.succ) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      rw [h1, h2, h3, h4]
      omega
  | _, .resume vK _ v => by
      have h1 := contOcc_subETerm k σ vK
      have h2 := contOcc_subETerm k σ v
      have h3 := finSum_add_mul (n := n) (f := fun y => oblCount vK y)
        (g := fun y => oblCount v y) (c := fun y => contOcc k (σ y))
      simp only [subETerm, contOcc, oblCount]
      omega
  | _, .allocLin r => by
      have hz : finSum n (fun y => oblCount (.allocLin r : ETerm .expr n) y * contOcc k (σ y)) = 0 :=
        finSum_zero (fun i => by simp [oblCount])
      simp only [subETerm, contOcc]
      simp only [hz, Nat.add_zero]
  | _, .consumeLin v => contOcc_subETerm k σ v


/-- Pending handles add up over stack concatenation. -/
theorem stackContOcc_append (k : ContId) : ∀ (A B : List Frame),
    stackContOcc k (A ++ B) = stackContOcc k A + stackContOcc k B
  | [], B => by simp only [List.nil_append, stackContOcc, Nat.zero_add]
  | .letCont e :: A, B => by
      simp only [List.cons_append, stackContOcc]
      rw [stackContOcc_append k A B]
      omega
  | .letMark i :: A, B => by
      simp only [List.cons_append, stackContOcc]
      exact stackContOcc_append k A B
  | .prompt p :: A, B => by
      simp only [List.cons_append, stackContOcc]
      exact stackContOcc_append k A B

theorem contMarkUsed_getElem?_self : ∀ (K : List ContCell) (k : ContId),
    (contMarkUsed K k)[k]? = (K[k]?).map (fun c => { c with used := true })
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => contMarkUsed_getElem?_self rest k

theorem contMarkUsed_getElem?_ne : ∀ (K : List ContCell) {j k : ContId}, j ≠ k →
    (contMarkUsed K k)[j]? = K[j]?
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: rest, j + 1, k + 1, h => by
      show (contMarkUsed rest k)[j]? = rest[j]?
      exact contMarkUsed_getElem?_ne rest (fun he => h (by rw [he]))

/-- Two cells agree with the table after a mark. -/
theorem contMarkUsed_slice {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) :
    ∃ cell', (contMarkUsed K k)[k]? = some cell' ∧ cell'.slice = cell.slice := by
  refine ⟨{ cell with used := true }, ?_, rfl⟩
  rw [contMarkUsed_getElem?_self, h]
  rfl

theorem contMarkUsed_mono {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) : (contMarkUsed K k)[k]? = some { cell with used := true } := by
  rw [contMarkUsed_getElem?_self, h]
  rfl

/-- Marking cell `j` used removes exactly that cell's slice from the parked occurrences. -/
theorem cellsContOcc_mark : ∀ (K : List ContCell) {j : ContId} {cell : ContCell},
    K[j]? = some cell → cell.used = false → ∀ k : ContId,
      cellsContOcc k K = stackContOcc k cell.slice + cellsContOcc k (contMarkUsed K j)
  | [], j, _, h, _, _ => by simp at h
  | c :: rest, 0, cell, h, hu, k => by
      simp only [List.getElem?_cons_zero] at h
      cases h
      simp only [cellsContOcc, contMarkUsed, hu]
      omega
  | c :: rest, j + 1, cell, h, hu, k => by
      simp only [List.getElem?_cons_succ] at h
      have ih := cellsContOcc_mark rest h hu k
      simp only [cellsContOcc, contMarkUsed]
      rw [ih]
      split <;> omega

/-- A fresh cell is appended at the end of the table and contributes its own slice. -/
theorem cellsContOcc_alloc (k : ContId) (K : List ContCell) (slice : List Frame) :
    cellsContOcc k (contAlloc K slice) = cellsContOcc k K + stackContOcc k slice := by
  induction K with
  | nil => simp [contAlloc, cellsContOcc]
  | cons c rest ih =>
      have ih' : cellsContOcc k (rest ++ [{ used := false, slice := slice }])
          = cellsContOcc k rest + stackContOcc k slice := ih
      simp only [contAlloc, List.cons_append, cellsContOcc]
      cases hc : c.used
      · rw [ih']; omega
      · rw [ih']; omega

theorem stackContOcc_contSplit_snd (k : ContId) :
    ∀ (F : List Frame), stackContOcc k F
      = stackContOcc k (contSplit F).1 + stackContOcc k (contSplit F).2
  | [] => rfl
  | .prompt p :: rest => by simp [contSplit, stackContOcc]
  | .letCont e :: rest => by
      simp only [contSplit, stackContOcc]
      have ih := stackContOcc_contSplit_snd k rest
      omega
  | .letMark i :: rest => by
      simp only [contSplit, stackContOcc]
      exact stackContOcc_contSplit_snd k rest

theorem contSplit_append : ∀ F : List Frame, (contSplit F).1 ++ (contSplit F).2 = F
  | [] => rfl
  | .prompt _ :: _ => rfl
  | .letCont _ :: rest => by
      cases hsp : contSplit rest with
      | mk sl rest' =>
          have ih := contSplit_append rest
          rw [hsp] at ih
          simp only [contSplit, hsp, List.cons_append, ih]
  | .letMark _ :: rest => by
      cases hsp : contSplit rest with
      | mk sl rest' =>
          have ih := contSplit_append rest
          rw [hsp] at ih
          simp only [contSplit, hsp, List.cons_append, ih]

/-- A captured slice behaves as a `unit`-context in *every* store and at *every* region bound:
    splicing it in front of any stack that accepts a `unit` yields a stack that accepts a
    `unit` with the same result type.  The store/bound polymorphism is what makes the invariant
    survive region entry, region exit and every store operation without re-typing the slices. -/
def ContSliceCtx (slice : List Frame) : Prop :=
  ∀ (ST : StoreTy) (bound : Nat) (G : List Frame) (c : RTy),
    StackTyping ST bound G .unit c → StackTyping ST bound (slice ++ G) .unit c

/-- A captured slice is fully well-formed: it is a polymorphic `unit`-context, it is covered in
    every store, and it owns no linear location in any store.  These are exactly the three
    fields of `ContTableOk` for the freshly allocated cell. -/
def ContSliceOk (slice : List Frame) : Prop :=
  ContSliceCtx slice ∧ (∀ S : Store, StackCoverAll S slice) ∧
    (∀ S : Store, stackObligs S slice = [])

/-- The continuation table is well typed: every cell's slice is a polymorphic `unit`-context and
    is covered.  `used` cells keep their (now dead) slice, so the requirement is uniform. -/
class ContTableOk (K : outParam (List ContCell)) : Prop where
  slice : ∀ (k : ContId) (cell : ContCell), K[k]? = some cell → ContSliceCtx cell.slice
  cover : ∀ (S : Store) (k : ContId) (cell : ContCell), K[k]? = some cell →
    StackCoverAll S cell.slice
  /-- A parked slice owns no linear location, in *any* store: splicing it back adds nothing to
      the linear accounting. -/
  lin : ∀ (S : Store) (k : ContId) (cell : ContCell), K[k]? = some cell →
    stackObligs S cell.slice = []

/-- The canonical captured slice (witness 3 of `Proofs.Witnesses`): one `let`-continuation that
    rebinds the payload.  It is
    a `unit`-context in every store and at every bound, so it inhabits `ContSliceCtx`. -/
theorem contSliceCtx_letCont_val_var : ContSliceCtx [.letCont (.val (.var 0))] := by
  intro ST bound G c hG
  refine .sLetCont (a := .unit) (b1 := .unit) (e2 := .val (.var 0))
    (by simp [RTy.wf, RTy.wfB]) (by simp [RTy.wf, RTy.wfB])
    (.rVal (.rVar (by rfl) (by simp [RTy.wf, RTy.wfB]))) (Or.inl rfl) ?_
  simpa [StackTyping, List.nil_append] using hG

/-- The number of handles a table still owes: one per unused cell, none for a used one. -/
def contUsedFlag (K : List ContCell) (k : ContId) : Nat :=
  match K[k]? with
  | some cell => (if cell.used then 0 else 1)
  | none => 0

instance contTableOk_nil : ContTableOk ([] : List ContCell) :=
  ⟨fun k cell h => by simp at h, fun S k cell h => by simp at h,
   fun S k cell h => by simp at h⟩

theorem stackObligs_append (S : Store) : ∀ (A B : List Frame),
    stackObligs S (A ++ B) = stackObligs S A ++ stackObligs S B
  | [], B => rfl
  | .letCont e :: A, B => by
      simp only [List.cons_append, stackObligs, stackObligs_append S A B, List.append_assoc]
  | .letMark i :: A, B => by
      simp only [List.cons_append, stackObligs]
      exact stackObligs_append S A B
  | .prompt p :: A, B => by
      simp only [List.cons_append, stackObligs]
      exact stackObligs_append S A B

theorem stackCoverAll_append_left (S : Store) : ∀ (A B : List Frame),
    StackCoverAll S (A ++ B) → StackCoverAll S A
  | [], _, _ => trivial
  | .letCont _ :: A, _, h => ⟨h.1, stackCoverAll_append_left S A _ h.2⟩
  | .letMark _ :: A, _, h => stackCoverAll_append_left S A _ h
  | .prompt _ :: A, _, h => stackCoverAll_append_left S A _ h

theorem stackCoverAll_append_right (S : Store) : ∀ (A B : List Frame),
    StackCoverAll S (A ++ B) → StackCoverAll S B
  | [], _, h => h
  | .letCont _ :: A, B, h => stackCoverAll_append_right S A B h.2
  | .letMark _ :: A, B, h => stackCoverAll_append_right S A B h
  | .prompt _ :: A, B, h => stackCoverAll_append_right S A B h

theorem stackCoverAll_append_intro (S : Store) : ∀ (A B : List Frame),
    StackCoverAll S A → StackCoverAll S B → StackCoverAll S (A ++ B)
  | [], _, _, hB => hB
  | .letCont _ :: A, B, hA, hB =>
      ⟨hA.1, stackCoverAll_append_intro S A B hA.2 hB⟩
  | .letMark _ :: A, B, hA, hB => stackCoverAll_append_intro S A B hA hB
  | .prompt _ :: A, B, hA, hB => stackCoverAll_append_intro S A B hA hB

theorem contSliceOf_ctx {K : List ContCell} (h : ContTableOk K) (k : ContId) :
    ContSliceCtx (contSliceOf K k) := by
  unfold contSliceOf
  cases hk : K[k]? with
  | none => intro ST bound G c hG; simpa using hG
  | some cell => exact h.slice k cell hk

theorem contSliceOf_lin {K : List ContCell} (h : ContTableOk K) (k : ContId) (S : Store) :
    stackObligs S (contSliceOf K k) = [] := by
  unfold contSliceOf
  cases hk : K[k]? with
  | none => rfl
  | some cell => exact h.lin S k cell hk

theorem contMarkUsed_exists {K : List ContCell} {k j : ContId} {cell : ContCell}
    (h : (contMarkUsed K k)[j]? = some cell) :
    ∃ cell', K[j]? = some cell' ∧ cell'.slice = cell.slice := by
  by_cases hjk : j = k
  · subst hjk
    rw [contMarkUsed_getElem?_self] at h
    cases hk : K[j]? with
    | none => rw [hk] at h; cases h
    | some c =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨c, rfl, by rw [← h]⟩
  · exact ⟨cell, by rwa [contMarkUsed_getElem?_ne K hjk] at h, rfl⟩

theorem contTableOk_markUsed {K : List ContCell} (h : ContTableOk K) (k : ContId) :
    ContTableOk (contMarkUsed K k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j cell hj
    obtain ⟨c, hc, hsl⟩ := contMarkUsed_exists hj
    rw [← hsl]
    exact h.slice j c hc
  · intro S j cell hj
    obtain ⟨c, hc, hsl⟩ := contMarkUsed_exists hj
    rw [← hsl]
    exact h.cover S j c hc
  · intro S j cell hj
    obtain ⟨c, hc, hsl⟩ := contMarkUsed_exists hj
    rw [← hsl]
    exact h.lin S j c hc

/-- **Single-shot accounting.**  Every handle occurrence in a running configuration is
    charged to a still-unused cell: the number of `.contD k` occurrences in the control
    expression, the pending frames and the slices of the still-unused cells is bounded by the
    cell's `used` flag (one while unused, zero once marked).  The bound is deliberately an
    *upper* bound: discarding a `case` branch or a `replace`d value may drop occurrences, which
    is harmless, while duplicating a handle would push the count above the flag.  In particular
    a used cell has flag `0`, so `.resume (.contD k) _ _` (which contributes at least one
    occurrence) cannot occur in an accounted configuration; this is what rules out
    `.reentered`. -/
class ContAccounting (e : EExpr 0) (F : List Frame) (K : List ContCell) : Prop where
  budget : ∀ k : ContId, contOccCfg k e F K ≤ contUsedFlag K k

theorem ContAccounting.of_le {e e' : EExpr 0} {F F' : List Frame} {K K' : List ContCell}
    (hsrc : ContAccounting e F K)
    (h : ∀ k, contOccCfg k e' F' K' ≤ contOccCfg k e F K)
    (hK : ∀ k, contUsedFlag K' k = contUsedFlag K k) : ContAccounting e' F' K' :=
  ⟨fun k => by
    have hle : contOccCfg k e' F' K' ≤ contUsedFlag K k :=
      Nat.le_trans (h k) (hsrc.budget k)
    rwa [← hK k] at hle⟩

theorem contUsedFlag_mark_self {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) : contUsedFlag (contMarkUsed K k) k = 0 := by
  unfold contUsedFlag
  rw [contMarkUsed_mono h]
  rfl

theorem contUsedFlag_mark_ne {K : List ContCell} {k : ContId} {cell : ContCell}
    (_h : K[k]? = some cell) {j : ContId} (hj : j ≠ k) :
    contUsedFlag (contMarkUsed K k) j = contUsedFlag K j := by
  unfold contUsedFlag
  rw [contMarkUsed_getElem?_ne K hj]

/-- The flag of an absent cell is zero. -/
theorem contUsedFlag_eq_zero_of_none {K : List ContCell} {k : ContId}
    (h : K[k]? = none) : contUsedFlag K k = 0 := by
  simp only [contUsedFlag, h]

/-- The flag of an unused cell is one. -/
theorem contUsedFlag_eq_one_of_false {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) (hu : cell.used = false) : contUsedFlag K k = 1 := by
  simp [contUsedFlag, h, hu]

/-- The flag of a used cell is zero. -/
theorem contUsedFlag_eq_zero_of_true {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) (hu : cell.used = true) : contUsedFlag K k = 0 := by
  simp [contUsedFlag, h, hu]

/-- A positive budget names a still-unused cell. -/
theorem exists_unused_of_contUsedFlag_pos {K : List ContCell} {k : ContId}
    (h : 0 < contUsedFlag K k) :
    ∃ cell, K[k]? = some cell ∧ cell.used = false := by
  cases hk : K[k]? with
  | none =>
      rw [contUsedFlag_eq_zero_of_none hk] at h
      exact absurd h (Nat.lt_irrefl 0)
  | some cell =>
      cases hu : cell.used
      · exact ⟨cell, rfl, hu⟩
      · rw [contUsedFlag_eq_zero_of_true hk hu] at h
        exact absurd h (Nat.lt_irrefl 0)

/-- If the configuration budget charges at least one occurrence to handle `k`, then the cell
    `k` exists and is still unused. -/
theorem exists_unused_of_accounting {e : EExpr 0} {F : List Frame} {K : List ContCell}
    {k : ContId} (h : ContAccounting e F K) (hocc : 0 < contOccCfg k e F K) :
    ∃ cell, K[k]? = some cell ∧ cell.used = false :=
  exists_unused_of_contUsedFlag_pos (Nat.lt_of_lt_of_le hocc (h.budget k))

/-- A accounted `resume` always owns at least one occurrence of its own handle. -/
theorem contOcc_resume_contD_pos (k : ContId) (beta : ActionId) (v : EVal 0) :
    0 < contOcc k (.resume (.contD k) beta v) := by
  have h : contOcc k (.resume (.contD k) beta v)
      = (if k = k then 1 else 0) + contOcc k v := rfl
  rw [h]
  have hk : (if k = k then 1 else 0) = 1 := by simp
  rw [hk]
  omega

/-- Under single-shot accounting, `resumeReentered` is unreachable. -/
theorem resume_reentered_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0} {cell : ContCell}
    (hcont : ContAccounting (.resume (.contD k) beta v) F K)
    (hkc : K[k]? = some cell) (hused : cell.used = true) : False := by
  have hpos : 0 < contOccCfg k (.resume (.contD k) beta v) F K := by
    unfold contOccCfg
    have := contOcc_resume_contD_pos k beta v
    omega
  obtain ⟨cell', hk', hu'⟩ := exists_unused_of_accounting hcont hpos
  rw [hkc] at hk'
  cases hk'
  rw [hused] at hu'
  cases hu'

/-- Under single-shot accounting, `resumeDangled` is unreachable. -/
theorem resume_dangled_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0}
    (hcont : ContAccounting (.resume (.contD k) beta v) F K)
    (hnone : K[k]? = none) : False := by
  have hpos : 0 < contOccCfg k (.resume (.contD k) beta v) F K := by
    unfold contOccCfg
    have := contOcc_resume_contD_pos k beta v
    omega
  obtain ⟨cell', hk', _⟩ := exists_unused_of_accounting hcont hpos
  rw [hnone] at hk'
  cases hk'

/-- Substituting a handle-free value into a binder body leaves the handle count unchanged. -/
theorem contOcc_subst0_eq_zero {e : EExpr 1} {v : EVal 0} {k : ContId}
    (hv : contOcc k v = 0) : contOcc k (subst0 v e) = contOcc k e := by
  have hsum0 :
      finSum 1 (fun y => oblCount e y * contOcc k (Fin.cases v Fin.elim0 y)) = 0 := by
    rw [finSum_one]
    have h0 : contOcc k (Fin.cases v Fin.elim0 (0 : Fin 1)) = contOcc k v := rfl
    rw [h0, hv, Nat.mul_zero]
  refine (contOcc_subETerm k (σ := Fin.cases v Fin.elim0) e).trans ?_
  rw [hsum0, Nat.add_zero]

/-- The fresh cell of a capture sits at index `K.length`. -/
theorem contAlloc_getElem?_self (K : List ContCell) (slice : List Frame) :
    (contAlloc K slice)[K.length]? = some ⟨false, slice⟩ := by
  induction K with
  | nil => rfl
  | cons c rest ih =>
      simp only [contAlloc, List.cons_append, List.length_cons, List.getElem?_cons_succ]
      exact ih

/-- A capture leaves every old index untouched. -/
theorem contAlloc_getElem?_ne (K : List ContCell) (slice : List Frame) {j : ContId}
    (h : j ≠ K.length) : (contAlloc K slice)[j]? = K[j]? := by
  induction K generalizing j with
  | nil =>
      cases j with
      | zero => exact absurd rfl h
      | succ j' => rfl
  | cons c rest ih =>
      cases j with
      | zero => rfl
      | succ j' =>
          have hj : j' ≠ rest.length := fun he => h (by simp [he])
          simp only [contAlloc, List.cons_append, List.getElem?_cons_succ]
          exact ih hj

/-- The flag charged to the freshly captured cell is one. -/
theorem contUsedFlag_alloc_self (K : List ContCell) (slice : List Frame) :
    contUsedFlag (contAlloc K slice) K.length = 1 := by
  unfold contUsedFlag
  rw [contAlloc_getElem?_self]
  rfl

/-- A capture leaves every old flag untouched. -/
theorem contUsedFlag_alloc_ne (K : List ContCell) (slice : List Frame) {j : ContId}
    (h : j ≠ K.length) : contUsedFlag (contAlloc K slice) j = contUsedFlag K j := by
  unfold contUsedFlag
  rw [contAlloc_getElem?_ne K slice h]

/-- Appending a fully well-formed captured slice preserves table well-typedness. -/
theorem contTableOk_alloc {K : List ContCell} (h : ContTableOk K) {slice : List Frame}
    (hs : ContSliceOk slice) : ContTableOk (contAlloc K slice) := by
  obtain ⟨hctx, hcov, hlin⟩ := hs
  have hlen : (contAlloc K slice).length = K.length + 1 := by simp [contAlloc]
  refine ⟨?_, ?_, ?_⟩
  · intro j cell hj
    by_cases hlt : j < K.length
    · have hne : j ≠ K.length := Nat.ne_of_lt hlt
      rw [contAlloc_getElem?_ne K slice hne] at hj
      exact h.slice j cell hj
    · have hjlen : j = K.length := by
        have hlt' := list_getElem?_some_lt hj
        rw [hlen] at hlt'
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt') (Nat.le_of_not_lt hlt)
      subst hjlen
      rw [contAlloc_getElem?_self] at hj
      cases hj
      exact hctx
  · intro S j cell hj
    by_cases hlt : j < K.length
    · have hne : j ≠ K.length := Nat.ne_of_lt hlt
      rw [contAlloc_getElem?_ne K slice hne] at hj
      exact h.cover S j cell hj
    · have hjlen : j = K.length := by
        have hlt' := list_getElem?_some_lt hj
        rw [hlen] at hlt'
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt') (Nat.le_of_not_lt hlt)
      subst hjlen
      rw [contAlloc_getElem?_self] at hj
      cases hj
      exact hcov S
  · intro S j cell hj
    by_cases hlt : j < K.length
    · have hne : j ≠ K.length := Nat.ne_of_lt hlt
      rw [contAlloc_getElem?_ne K slice hne] at hj
      exact h.lin S j cell hj
    · have hjlen : j = K.length := by
        have hlt' := list_getElem?_some_lt hj
        rw [hlen] at hlt'
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt') (Nat.le_of_not_lt hlt)
      subst hjlen
      rw [contAlloc_getElem?_self] at hj
      cases hj
      exact hlin S

/-- A term typed at region bound `0` mentions no continuation handle at all: handles need a
    positive bound (`rContD`), and the only way a bound-`0` term can reach a later bound is
    through `withAlgAct`, which itself requires a positive bound. -/
theorem contOcc_typing_zero (k : ContId) :
    ∀ {ST : StoreTy} {bound : Nat} {s : TermSort} {n : Nat} {Γ : RCtx n} {t : ETerm s n}
      {a : RTy}, RTyping ST bound Γ t a → bound = 0 → contOcc k t = 0 := by
  intro ST bound s n Γ t a h
  induction h with
  | rVar _ _ => intro _; rfl
  | rUnit => intro _; rfl
  | rLoc _ _ _ _ _ => intro _; rfl
  | rLinLoc hlt _ _ => intro h0; subst h0; exact absurd hlt (Nat.not_lt_zero _)
  | rLam hle _ _ _ _ ih => intro _; exact ih (by omega)
  | rPair _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rInl _ _ ih => intro h0; exact ih h0
  | rInr _ _ ih => intro h0; exact ih h0
  | rAlgPass _ => intro _; rfl
  | rAlgAct _ => intro _; rfl
  | rContP hlt => intro h0; subst h0; exact absurd hlt (Nat.not_lt_zero _)
  | rRoll _ ih => intro h0; exact ih h0
  | rContD hpos => intro h0; subst h0; exact absurd hpos (Nat.lt_irrefl 0)
  | rRecLam _ _ _ _ _ => intro _; rfl
  | rVal _ ih => intro h0; exact ih h0
  | rApp _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rLetReg _ _ _ _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rSplit _ _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rCase _ _ _ _ _ ih1 ih2 ih3 =>
      intro h0; simp only [contOcc, ih1 h0, ih2 h0, ih3 h0]
  | rAbsurd _ _ ih => intro h0; exact ih h0
  | rGet _ ih => intro h0; exact ih h0
  | rReplace _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rWithAlgPass _ _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rWithAlgAct hpos _ _ _ _ => intro h0; subst h0; exact absurd hpos (Nat.lt_irrefl 0)
  | rUnroll _ _ _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rBorReg _ _ _ _ ih => intro h0; exact ih h0
  | rProjRefFst _ ih => intro h0; exact ih h0
  | rProjRefSnd _ ih => intro h0; exact ih h0
  | rResume _ _ ih1 ih2 => intro h0; simp only [contOcc, ih1 h0, ih2 h0]
  | rAllocLin hlt _ => intro h0; subst h0; exact absurd hlt (Nat.not_lt_zero _)
  | rConsumeLin _ ih => intro h0; exact ih h0
  | rRefNew hlt _ _ _ _ => intro h0; subst h0; exact absurd hlt (Nat.not_lt_zero _)
  | rFix _ _ ih => intro h0; exact ih h0

/-- If an arrow type is droppable then its region bound is `0`. -/
theorem arrow_modality_l0 {r : Nat} {a b : RTy} (h : (RTy.arrow r a b).modality.lower = .l0) :
    r = 0 := by
  cases r with
  | zero => rfl
  | succ r' => simp [RTy.modality, Modality.lin] at h

/-- A droppable (`l0`) value mentions no continuation handle: the only `l0` types that can hide
    one are `0`-bounded closures, whose bodies are typed at bound `0` and hence handle-free. -/
theorem contOcc_val_nil_of_l0 (k : ContId) :
    ∀ (m : Nat) {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : RCtx n} {a : RTy} (v : EVal n),
      sizeOf v = m → RTyping ST bound Γ v a → a.modality.lower = .l0 → contOcc k v = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro ST bound n Γ a v hm h hl0
    cases v with
    | var x => cases h with | rVar _ _ => rfl
    | unit => cases h with | rUnit => rfl
    | loc l => cases h with
      | rLoc _ _ _ _ _ => rfl
      | rLinLoc _ _ _ => simp [RTy.modality, Modality.lin] at hl0
    | lam e => cases h with
      | rLam hle hwfa hwfb hbody hok =>
          simpa only [contOcc] using contOcc_typing_zero k hbody (arrow_modality_l0 hl0)
    | pair v1 v2 => cases h with
      | rPair hv1 hv2 =>
          obtain ⟨h1, h2⟩ := rty_modality_prod_l0 hl0
          have i1 := ih (sizeOf v1) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v1 rfl hv1 h1
          have i2 := ih (sizeOf v2) (by rw [ETerm.pair.sizeOf_spec] at hm; omega) v2 rfl hv2 h2
          simp only [contOcc, i1, i2, Nat.add_zero]
    | inl w => cases h with
      | rInl hv hwf =>
          have i1 := ih (sizeOf w) (by rw [ETerm.inl.sizeOf_spec] at hm; omega) w rfl hv
            (rty_modality_sum_l0 hl0).1
          simpa only [contOcc] using i1
    | inr w => cases h with
      | rInr hv hwf =>
          have i2 := ih (sizeOf w) (by rw [ETerm.inr.sizeOf_spec] at hm; omega) w rfl hv
            (rty_modality_sum_l0 hl0).2
          simpa only [contOcc] using i2
    | roll w => cases h with
      | rRoll hv =>
          have i1 := ih (sizeOf w) (by rw [ETerm.roll.sizeOf_spec] at hm; omega) w rfl hv hl0
          simpa only [contOcc] using i1
    | algPass => cases h with | rAlgPass _ => rfl
    | algAct => cases h with | rAlgAct _ => rfl
    | contP p => cases h with | rContP _ => rfl
    | contD d => cases h with | rContD _ => simp [RTy.modality, Modality.lin] at hl0
    | recLam e => cases h with | rRecLam _ _ _ _ _ => rfl

/-- Substituting a value into a binder body changes the handle count by *multiplicity*: with a
    droppable binder the value carries no handle, and with a linear binder it is used exactly
    once.  Either way the count is preserved. -/
theorem contOcc_subst0_eq {ST : StoreTy} {bound : Nat} {a : RTy} {e : EExpr 1} {v : EVal 0}
    (hv : RTyping ST bound RCtx.empty v a) (hok : BinderOK a e) (k : ContId) :
    contOcc k (subst0 v e) = contOcc k e + contOcc k v := by
  have hgen := contOcc_subETerm k (σ := Fin.cases v Fin.elim0) e
  rw [show (fun y : Fin 1 => oblCount e y * contOcc k (Fin.cases v Fin.elim0 y))
      = (fun y : Fin 1 => oblCount e y * contOcc k v) from
    funext (fun y => by cases y using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i)] at hgen
  rcases hok with hl0 | hone
  · have hv0 : contOcc k v = 0 := contOcc_val_nil_of_l0 k (sizeOf v) v rfl hv hl0
    rw [hv0] at hgen
    rw [show finSum 1 (fun y : Fin 1 => oblCount e y * 0) = 0 from
      finSum_zero (fun i => by rw [Nat.mul_zero])] at hgen
    rw [subst0]
    omega
  · have hone' : oblCount e 0 = 1 :=
      (oblCount_eq_usesLevel (sizeOf e) (N := 1) e rfl (0 : Fin 1)).trans hone
    have hsum : finSum 1 (fun y : Fin 1 => oblCount e y * contOcc k v) = contOcc k v := by
      have hsplit : finSum 1 (fun y : Fin 1 => oblCount e y * contOcc k v)
          = oblCount e 0 * contOcc k v := finSum_one _
      rw [hsplit, hone', Nat.one_mul]
    rw [hsum] at hgen
    rw [subst0]
    omega

theorem contOcc_subst00_eq {ST : StoreTy} {bound : Nat} {a1 a2 : RTy} {e : EExpr 2}
    {v1 v2 : EVal 0}
    (hv1 : RTyping ST bound RCtx.empty v1 a1) (hv2 : RTyping ST bound RCtx.empty v2 a2)
    (hok : BinderOK2 a1 a2 e) (k : ContId) :
    contOcc k (subst00 v1 v2 e) = contOcc k e + contOcc k v1 + contOcc k v2 := by
  obtain ⟨hok1, hok2⟩ := hok
  have hgen := contOcc_subETerm k (σ := Fin.cases v2 (Fin.cases v1 Fin.elim0)) e
  have hval : ∀ y : Fin 2, contOcc k (Fin.cases v2 (Fin.cases v1 Fin.elim0) y)
      = (if y = 0 then contOcc k v2 else contOcc k v1) := by
    intro y
    cases y using Fin.cases with
    | zero => rfl
    | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have h1 : (fun y : Fin 2 => oblCount e y * contOcc k (Fin.cases v2 (Fin.cases v1 Fin.elim0) y))
      = (fun y : Fin 2 => oblCount e y * (if y = 0 then contOcc k v2 else contOcc k v1)) := by
    funext y
    rw [hval y]
  rw [h1] at hgen
  have hsum : finSum 2 (fun y : Fin 2 =>
      oblCount e y * (if y = 0 then contOcc k v2 else contOcc k v1))
      = oblCount e 0 * contOcc k v2 + oblCount e 1 * contOcc k v1 := by
    rw [finSum_two]
    simp
  rw [hsum] at hgen
  -- the inner binder of `split` is the *second* component, so `hok2` governs `v2` (var 0)
  have e0 : oblCount e 0 = 1 ∨ contOcc k v2 = 0 := by
    rcases hok2 with h | h
    · exact Or.inr (contOcc_val_nil_of_l0 k (sizeOf v2) v2 rfl hv2 h)
    · exact Or.inl ((oblCount_eq_usesLevel (sizeOf e) (N := 2) e rfl (0 : Fin 2)).trans h)
  have e1 : oblCount e 1 = 1 ∨ contOcc k v1 = 0 := by
    rcases hok1 with h | h
    · exact Or.inr (contOcc_val_nil_of_l0 k (sizeOf v1) v1 rfl hv1 h)
    · exact Or.inl ((oblCount_eq_usesLevel (sizeOf e) (N := 2) e rfl (1 : Fin 2)).trans h)
  rw [subst00]
  rcases e0 with h | h <;> rcases e1 with h' | h' <;> rw [h, h'] at hgen <;> omega


end Irinquia.Proofs
