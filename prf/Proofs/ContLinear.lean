import Runtime
import LinearSpec
import Proofs.ObligFn
import Proofs.Runtime

/-!
# Layer 1: single-shot continuation linearity, and the branch-cover predicates (metatheory)

This module proves the operational bookkeeping facts of the continuation layer of
`Runtime.lean`.  **All of its judgments live in `LinearSpec.lean`** — the occurrence counts
`contOcc` / `stackContOcc` / `cellsContOcc` / `contOccCfg` and their `finSum` plumbing, the
stack-slice invariants `ContSliceCtx` / `ContSliceOk`, the table invariant `ContTableOk`, the
single-shot accounting invariant `ContAccounting`, and the three branch-cover predicates
`CoverAll` / `StackCoverAll` / `CoverCfgAll` / `StoreCoverAll`.  This file therefore defines
nothing and contains only proofs:

* substitution and renaming lemmas for the occurrence counts;
* the marking/allocating lemmas `contUsedFlag_mark_*`, `cellsContOcc_mark`,
  `contTableOk_markUsed`, `contTableOk_alloc` and the unreachability of the `.reentered` and
  `.dangled` traps.

The entire theory of the cover predicates — store-irrelevance, renaming/substitution
transport, region-exit transport and the branch projections feeding the linear accounting —
lives in `Proofs.MainSoundness`, which imports this module.
-/

namespace Irinquia.Proofs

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
  | _, .refNew _ v => contOcc_ren k ρ v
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
  | _, .refNew _ v => contOcc_subETerm k σ v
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

/-- The canonical captured slice (witness 3 of `Proofs.Witnesses`): one `let`-continuation that
    rebinds the payload.  It is
    a `unit`-context in every store and at every bound, so it inhabits `ContSliceCtx`. -/
theorem contSliceCtx_letCont_val_var : ContSliceCtx [.letCont (.val (.var 0))] := by
  intro ST bound G c hG
  refine .sLetCont (a := .unit) (b1 := .unit) (e2 := .val (.var 0))
    (by simp [RTy.wf, RTy.wfB]) (by simp [RTy.wf, RTy.wfB])
    (.rVal (.rVar (by rfl) (by simp [RTy.wf, RTy.wfB]))) (Or.inl rfl) ?_
  simpa [StackTyping, List.nil_append] using hG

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
  · intro S j cell hj
    obtain ⟨c, hc, hsl⟩ := contMarkUsed_exists hj
    rw [← hsl]
    exact h.freshLoc S j c hc
  · intro j cell hj
    obtain ⟨c, hc, hsl⟩ := contMarkUsed_exists hj
    rw [← hsl]
    exact h.noPrompt j c hc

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
  obtain ⟨hctx, hcov, hlin, hfresh, hnp⟩ := hs
  have hlen : (contAlloc K slice).length = K.length + 1 := by simp [contAlloc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
  · intro S j cell hj
    by_cases hlt : j < K.length
    · have hne : j ≠ K.length := Nat.ne_of_lt hlt
      rw [contAlloc_getElem?_ne K slice hne] at hj
      exact h.freshLoc S j cell hj
    · have hjlen : j = K.length := by
        have hlt' := list_getElem?_some_lt hj
        rw [hlen] at hlt'
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt') (Nat.le_of_not_lt hlt)
      subst hjlen
      rw [contAlloc_getElem?_self] at hj
      cases hj
      exact hfresh S
  · intro j cell hj
    by_cases hlt : j < K.length
    · have hne : j ≠ K.length := Nat.ne_of_lt hlt
      rw [contAlloc_getElem?_ne K slice hne] at hj
      exact h.noPrompt j cell hj
    · have hjlen : j = K.length := by
        have hlt' := list_getElem?_some_lt hj
        rw [hlen] at hlt'
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt') (Nat.le_of_not_lt hlt)
      subst hjlen
      rw [contAlloc_getElem?_self] at hj
      cases hj
      exact hnp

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

/-- `ContAccounting` is upward closed in the occurrence budget: a derivation for a
    smaller `contOccCfg` bound implies one for a larger bound with the same flags. -/
theorem ContAccounting.of_le {e e' : EExpr 0} {F F' : List Frame} {K K' : List ContCell}
    (hsrc : ContAccounting e F K)
    (h : ∀ k, contOccCfg k e' F' K' ≤ contOccCfg k e F K)
    (hK : ∀ k, contUsedFlag K' k = contUsedFlag K k) : ContAccounting e' F' K' :=
  ⟨fun k => by
    have hle : contOccCfg k e' F' K' ≤ contUsedFlag K k :=
      Nat.le_trans (h k) (hsrc.budget k)
    rwa [← hK k] at hle⟩


/-! ### `recLam` bodies carry no location literal

The TCO rule `Step.fixBeta`/`appRecBeta` introduced the recursive-closure value `.recLam e`,
whose body is typed at runtime bound `0` (`rRecLam`).  Because no location rule can fire at
bound `0` (`rLoc`/`rLinLoc` demand `l.regId < 0`), such a body contains no location literal at
all.  That is exactly the extra information the freshness theory `NoConsumedLoc` needs: its
`.recLam` clause descends into the body, whereas the obligation function `termObligsσ` skips it.
-/

/-- `noLoc t = true` iff the erased term contains no location literal at all. -/
def noLoc : {s : TermSort} → {n : Nat} → ETerm s n → Bool
  | _, _, .var _        => true
  | _, _, .unit         => true
  | _, _, .loc _        => false
  | _, _, .lam e        => noLoc e
  | _, _, .pair v1 v2   => noLoc v1 && noLoc v2
  | _, _, .inl v        => noLoc v
  | _, _, .inr v        => noLoc v
  | _, _, .roll v       => noLoc v
  | _, _, .algPass      => true
  | _, _, .algAct       => true
  | _, _, .contP _      => true
  | _, _, .contD _      => true
  | _, _, .recLam e     => noLoc e
  | _, _, .val v        => noLoc v
  | _, _, .app v1 v2    => noLoc v1 && noLoc v2
  | _, _, .letReg e1 e2 => noLoc e1 && noLoc e2
  | _, _, .split v e    => noLoc v && noLoc e
  | _, _, .case v e1 e2 => noLoc v && noLoc e1 && noLoc e2
  | _, _, .unroll v e   => noLoc v && noLoc e
  | _, _, .fix v        => noLoc v
  | _, _, .absurd v     => noLoc v
  | _, _, .borReg _ e   => noLoc e
  | _, _, .refNew _ v   => noLoc v
  | _, _, .get v        => noLoc v
  | _, _, .replace v1 v2 => noLoc v1 && noLoc v2
  | _, _, .projRef _ v  => noLoc v
  | _, _, .withAlgPass v e => noLoc v && noLoc e
  | _, _, .withAlgAct v e  => noLoc v && noLoc e
  | _, _, .resume vK _ v => noLoc vK && noLoc v
  | _, _, .allocLin _   => true
  | _, _, .consumeLin v => noLoc v
  | _, _, .capture      => true

/-- Every `recLam` body occurring in the term contains no location literal. -/
def RecLamNoLoc : {s : TermSort} → {n : Nat} → ETerm s n → Prop
  | _, _, .var _        => True
  | _, _, .unit         => True
  | _, _, .loc _        => True
  | _, _, .lam e        => RecLamNoLoc e
  | _, _, .pair v1 v2   => RecLamNoLoc v1 ∧ RecLamNoLoc v2
  | _, _, .inl v        => RecLamNoLoc v
  | _, _, .inr v        => RecLamNoLoc v
  | _, _, .roll v       => RecLamNoLoc v
  | _, _, .algPass      => True
  | _, _, .algAct       => True
  | _, _, .contP _      => True
  | _, _, .contD _      => True
  | _, _, .recLam e     => noLoc e = true
  | _, _, .val v        => RecLamNoLoc v
  | _, _, .app v1 v2    => RecLamNoLoc v1 ∧ RecLamNoLoc v2
  | _, _, .letReg e1 e2 => RecLamNoLoc e1 ∧ RecLamNoLoc e2
  | _, _, .split v e    => RecLamNoLoc v ∧ RecLamNoLoc e
  | _, _, .case v e1 e2 => RecLamNoLoc v ∧ RecLamNoLoc e1 ∧ RecLamNoLoc e2
  | _, _, .unroll v e   => RecLamNoLoc v ∧ RecLamNoLoc e
  | _, _, .fix v        => RecLamNoLoc v
  | _, _, .absurd v     => RecLamNoLoc v
  | _, _, .borReg _ e   => RecLamNoLoc e
  | _, _, .refNew _ v   => RecLamNoLoc v
  | _, _, .get v        => RecLamNoLoc v
  | _, _, .replace v1 v2 => RecLamNoLoc v1 ∧ RecLamNoLoc v2
  | _, _, .projRef _ v  => RecLamNoLoc v
  | _, _, .withAlgPass v e => RecLamNoLoc v ∧ RecLamNoLoc e
  | _, _, .withAlgAct v e  => RecLamNoLoc v ∧ RecLamNoLoc e
  | _, _, .resume vK _ v => RecLamNoLoc vK ∧ RecLamNoLoc v
  | _, _, .allocLin _   => True
  | _, _, .consumeLin v => RecLamNoLoc v
  | _, _, .capture      => True

/-- A term with no location literal satisfies `NoConsumedLoc` in every store. -/
theorem noConsumedLoc_of_noLoc {S : Store} :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n), noLoc t = true → NoConsumedLoc S t
  | _, _, .var _, _ => trivial
  | _, _, .unit, _ => trivial
  | _, _, .loc _, h => by simp [noLoc] at h
  | _, _, .lam e, h => noConsumedLoc_of_noLoc e h
  | _, _, .pair v1 v2, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v1 h.1, noConsumedLoc_of_noLoc v2 h.2⟩
  | _, _, .inl v, h => noConsumedLoc_of_noLoc v h
  | _, _, .inr v, h => noConsumedLoc_of_noLoc v h
  | _, _, .roll v, h => noConsumedLoc_of_noLoc v h
  | _, _, .algPass, _ => trivial
  | _, _, .algAct, _ => trivial
  | _, _, .contP _, _ => trivial
  | _, _, .contD _, _ => trivial
  | _, _, .recLam e, h => noConsumedLoc_of_noLoc e h
  | _, _, .val v, h => noConsumedLoc_of_noLoc v h
  | _, _, .app v1 v2, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v1 h.1, noConsumedLoc_of_noLoc v2 h.2⟩
  | _, _, .letReg e1 e2, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc e1 h.1, noConsumedLoc_of_noLoc e2 h.2⟩
  | _, _, .split v e, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v h.1, noConsumedLoc_of_noLoc e h.2⟩
  | _, _, .case v e1 e2, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v h.1.1, noConsumedLoc_of_noLoc e1 h.1.2,
        noConsumedLoc_of_noLoc e2 h.2⟩
  | _, _, .unroll v e, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v h.1, noConsumedLoc_of_noLoc e h.2⟩
  | _, _, .fix v, h => noConsumedLoc_of_noLoc v h
  | _, _, .absurd v, h => noConsumedLoc_of_noLoc v h
  | _, _, .borReg _ e, h => noConsumedLoc_of_noLoc e h
  | _, _, .refNew _ v, h => noConsumedLoc_of_noLoc v h
  | _, _, .get v, h => noConsumedLoc_of_noLoc v h
  | _, _, .replace v1 v2, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v1 h.1, noConsumedLoc_of_noLoc v2 h.2⟩
  | _, _, .projRef _ v, h => noConsumedLoc_of_noLoc v h
  | _, _, .withAlgPass v e, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v h.1, noConsumedLoc_of_noLoc e h.2⟩
  | _, _, .withAlgAct v e, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc v h.1, noConsumedLoc_of_noLoc e h.2⟩
  | _, _, .resume vK _ v, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      exact ⟨noConsumedLoc_of_noLoc vK h.1, noConsumedLoc_of_noLoc v h.2⟩
  | _, _, .allocLin _, _ => trivial
  | _, _, .consumeLin v, h => noConsumedLoc_of_noLoc v h
  | _, _, .capture, _ => trivial


/-- `liftOblig` of an all-nil assignment is all-nil. -/
theorem liftOblig_nil {n : Nat} {σ : Fin n → List Loc} (h : ∀ x, σ x = ([] : List Loc)) :
    ∀ y, liftOblig σ y = [] := by
  intro y
  cases y using Fin.cases with
  | zero => rfl
  | succ k => exact h k

/-- A term with no location literal owns no store obligation, for any all-nil assignment. -/
theorem termObligsσ_nil_of_noLoc {S : Store} :
    ∀ {n : Nat} {s : TermSort} (t : ETerm s n) {σ : Fin n → List Loc},
      (∀ x, σ x = ([] : List Loc)) → noLoc t = true → termObligsσ S σ t = []
  | _, _, .var x, _, hσ, _ => hσ x
  | _, _, .unit, _, _, _ => rfl
  | _, _, .loc _, _, _, h => by simp [noLoc] at h
  | _, _, .lam e, _, hσ, h => termObligsσ_nil_of_noLoc e (liftOblig_nil hσ) h
  | _, _, .pair v1 v2, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v1 hσ h.1,
        termObligsσ_nil_of_noLoc v2 hσ h.2]
  | _, _, .inl v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .inr v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .roll v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .algPass, _, _, _ => rfl
  | _, _, .algAct, _, _, _ => rfl
  | _, _, .contP _, _, _, _ => rfl
  | _, _, .contD _, _, _, _ => rfl
  | _, _, .recLam e, _, _, _ => rfl
  | _, _, .val v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .app v1 v2, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v1 hσ h.1,
        termObligsσ_nil_of_noLoc v2 hσ h.2]
  | _, _, .letReg e1 e2, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc e1 hσ h.1,
        termObligsσ_nil_of_noLoc e2 (liftOblig_nil hσ) h.2]
  | _, _, .split v e, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v hσ h.1,
        termObligsσ_nil_of_noLoc e (liftOblig_nil (liftOblig_nil hσ)) h.2]
  | _, _, .case v e1 e2, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v hσ h.1.1,
        termObligsσ_nil_of_noLoc e1 (liftOblig_nil hσ) h.1.2,
        termObligsσ_nil_of_noLoc e2 (liftOblig_nil hσ) h.2]
  | _, _, .unroll v e, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v hσ h.1,
        termObligsσ_nil_of_noLoc e (liftOblig_nil hσ) h.2]
  | _, _, .fix v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .absurd v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .borReg x e, _, hσ, h =>
      by simp [termObligsσ, hσ x, termObligsσ_nil_of_noLoc e (liftOblig_nil hσ) h]
  | _, _, .refNew _ v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .get v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .replace v1 v2, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v1 hσ h.1,
        termObligsσ_nil_of_noLoc v2 hσ h.2]
  | _, _, .projRef _ v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .withAlgPass v e, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v hσ h.1,
        termObligsσ_nil_of_noLoc e (liftOblig_nil hσ) h.2]
  | _, _, .withAlgAct v e, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc v hσ h.1,
        termObligsσ_nil_of_noLoc e (liftOblig_nil hσ) h.2]
  | _, _, .resume vK _ v, _, hσ, h => by
      simp only [noLoc, Bool.and_eq_true] at h
      simp [termObligsσ, termObligsσ_nil_of_noLoc vK hσ h.1,
        termObligsσ_nil_of_noLoc v hσ h.2]
  | _, _, .allocLin _, _, _, _ => rfl
  | _, _, .consumeLin v, _, hσ, h => termObligsσ_nil_of_noLoc v hσ h
  | _, _, .capture, _, _, _ => rfl

/-- A term with no location literal owns no obligation in the store. -/
theorem exprObligs_nil_of_noLoc {S : Store} {n : Nat} {t : EExpr n}
    (h : noLoc t = true) : exprObligs S t = [] :=
  termObligsσ_nil_of_noLoc t (fun _ => rfl) h

/-- A term typed at runtime bound `0` contains no location literal: every location rule
    (`rLoc`, `rLinLoc`) demands `l.regId < 0`, and `rWithAlgAct` demands `0 < 0`. -/
theorem noLoc_of_rtyping_zero {ST : StoreTy} {b : Nat} {n : Nat} {s : TermSort}
    {Γ : RCtx n} {t : ETerm s n} {a : RTy} (h : RTyping ST b Γ t a) (hb : b = 0) :
    noLoc t = true := by
  revert hb
  induction h with
  | rVar _ _ => intro _; rfl
  | rUnit => intro _; rfl
  | rLoc hl _ _ _ _ => intro hb; simp only [noLoc]; omega
  | rLinLoc hl _ _ => intro hb; simp only [noLoc]; omega
  | rLam hrle _ _ _ _ ih => intro hb; exact ih (by omega)
  | rPair _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rInl _ _ ih => intro hb; simp [noLoc, ih hb]
  | rInr _ _ ih => intro hb; simp [noLoc, ih hb]
  | rAlgPass _ => intro _; rfl
  | rAlgAct _ => intro _; rfl
  | rContP _ => intro _; rfl
  | rRoll _ ih => intro hb; simp [noLoc, ih hb]
  | rContD _ => intro _; rfl
  | rRecLam _ _ _ _ _ ih => intro _; exact ih rfl
  | rVal _ ih => intro hb; simp [noLoc, ih hb]
  | rApp _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rLetReg _ _ _ _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rSplit _ _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rCase _ _ _ _ _ ih1 ih2 ih3 => intro hb; simp [noLoc, ih1 hb, ih2 hb, ih3 hb]
  | rAbsurd _ _ ih => intro hb; simp [noLoc, ih hb]
  | rFix _ _ ih => intro hb; simp [noLoc, ih hb]
  | rRefNew _ _ _ _ _ ih => intro hb; simp [noLoc, ih hb]
  | rGet _ ih => intro hb; simp [noLoc, ih hb]
  | rReplace _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rWithAlgPass _ _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rWithAlgAct hp _ _ _ _ _ => intro hb; exact absurd hb (by omega)
  | rUnroll _ _ _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rBorReg _ _ _ _ ih => intro hb; simp [noLoc, ih hb]
  | rProjRefFst _ ih => intro hb; simp [noLoc, ih hb]
  | rProjRefSnd _ ih => intro hb; simp [noLoc, ih hb]
  | rResume _ _ ih1 ih2 => intro hb; simp [noLoc, ih1 hb, ih2 hb]
  | rAllocLin _ _ => intro _; rfl
  | rConsumeLin _ ih => intro hb; simp [noLoc, ih hb]


/-- Every `recLam` body occurring in a well-typed term contains no location literal
    (`rRecLam` types its body at bound `0`).  The `bound ≤ ST.length` side condition is only
    used to instantiate the store-polymorphic premise of `rWithAlgAct`. -/
theorem RecLamNoLoc_of_rtyping {ST : StoreTy} :
    ∀ {b : Nat} {n : Nat} {s : TermSort} {Γ : RCtx n} {t : ETerm s n} {a : RTy},
      RTyping ST b Γ t a → b ≤ ST.length → RecLamNoLoc t := by
  intro b n s Γ t a h
  induction h with
  | rVar _ _ => intro _; trivial
  | rUnit => intro _; trivial
  | rLoc _ _ _ _ _ => intro _; trivial
  | rLinLoc _ _ _ => intro _; trivial
  | rLam hrle _ _ _ _ ih => intro hle; exact ih (by omega)
  | rPair _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rInl _ _ ih => intro hle; exact ih hle
  | rInr _ _ ih => intro hle; exact ih hle
  | rAlgPass _ => intro _; trivial
  | rAlgAct _ => intro _; trivial
  | rContP _ => intro _; trivial
  | rRoll _ ih => intro hle; exact ih hle
  | rContD _ => intro _; trivial
  | rRecLam _ _ _ hbody _ _ => intro _; exact noLoc_of_rtyping_zero hbody rfl
  | rVal _ ih => intro hle; exact ih hle
  | rApp _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rLetReg _ _ _ _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rSplit _ _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rCase _ _ _ _ _ ih1 ih2 ih3 => intro hle; exact ⟨ih1 hle, ih2 hle, ih3 hle⟩
  | rAbsurd _ _ ih => intro hle; exact ih hle
  | rFix _ _ ih => intro hle; exact ih hle
  | rRefNew _ _ _ _ _ ih => intro hle; exact ih hle
  | rGet _ ih => intro hle; exact ih hle
  | rReplace _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rWithAlgPass _ _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rWithAlgAct _ _ _ hall _ ihv ihe =>
      intro hle
      refine ⟨ihv hle, ihe _ _ hle rfl (stCellsLeBelow_refl _ _) ?_⟩
      simp
  | rUnroll _ _ _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rBorReg _ _ _ _ ih => intro hle; exact ih hle
  | rProjRefFst _ ih => intro hle; exact ih hle
  | rProjRefSnd _ ih => intro hle; exact ih hle
  | rResume _ _ ih1 ih2 => intro hle; exact ⟨ih1 hle, ih2 hle⟩
  | rAllocLin _ _ => intro _; trivial
  | rConsumeLin _ ih => intro hle; exact ih hle

/-- Stack-level form of `RecLamNoLoc`: every suspended `let` body satisfies it. -/
def StackRecLamNoLoc : List Frame → Prop
  | []               => True
  | .letCont e2 :: F => RecLamNoLoc e2 ∧ StackRecLamNoLoc F
  | .letMark _ :: F  => StackRecLamNoLoc F
  | .prompt _ :: F   => StackRecLamNoLoc F

theorem StackRecLamNoLoc_of_stackTyping {ST : StoreTy} :
    ∀ {b : Nat} {F : List Frame} {a b' : RTy},
      StackTyping ST b F a b' → b ≤ ST.length → StackRecLamNoLoc F := by
  intro b F a b' h
  induction h with
  | sNil => intro _; trivial
  | sLetCont _ _ hbody _ _ ih => intro hle; exact ⟨RecLamNoLoc_of_rtyping hbody hle, ih hle⟩
  | sLetMark _ _ _ _ _ ih => intro hle; exact ih (by omega)
  | sPrompt _ _ _ _ _ ih => intro hle; exact ih (by omega)

end Irinquia.Proofs
