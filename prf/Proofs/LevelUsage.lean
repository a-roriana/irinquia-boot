import Runtime

/-!
# De Bruijn-level usage discipline (core)

This file carries the usage discipline that makes a `let`-bound linear capability impossible to
drop or duplicate.

Occurrence counts are taken at **de Bruijn levels** (distance from the outermost binder),
which are stable under every binder: entering a binder leaves the levels of all existing
variables unchanged.  A variable at index `i` of a context of size `n` has level
`n - 1 - i`, so the variable bound by the innermost binder of a body
`e : ETerm s (n + 1)` has level `n`; that is exactly the level `BinderOK` checks.

`usesLevel` traverses a closure body just like any other binder body (at the level of the
closure's own binder), so it counts exactly the positions `oblCount`/`termObligsσ` visit.
That makes the level `n` of a context `n` genuinely occupied by the binders of the closures
living there, which is why the substitution transports below are indexed by `k + 1` rather
than `k`: a bare substitution `σ` is not level-avoiding, but one with a `Fin.succ` shift in
front of it is.

The difficult transport lemmas need the level offset of a context *resize* (`n ↦ m`), i.e.
`m - 1 - (ρ i).val = n - 1 - i` for outer variables and level `n ↦ m` for the binder; the
`Fin`-indexed prototype does not typecheck across a resize, which is why the level
formulation is used here.  The two transports (`usesLevel_ren_bound`, `usesLevel_sub_bound`)
are what attaches `BinderOK` to the binding rules.

No induction index uses `BEq (Fin n)`; the level comparison is a plain `Nat` comparison in
the defining equation, so no `Classical.choice` is introduced.
-/

namespace Irinquia.Proofs

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## Level-preserving liftings for renamings and substitutions -/

/-- `k`-fold lift of a variable renaming under `k` binders. -/
def liftRens {n m : Nat} : (k : Nat) → (Fin n → Fin m) → Fin (n + k) → Fin (m + k)
  | 0, ρ => ρ
  | k + 1, ρ => liftRen (liftRens k ρ)

/-- `k`-fold lift of a value substitution under `k` binders. -/
def liftSubs {n m : Nat} : (k : Nat) → (Fin n → EVal m) → Fin (n + k) → EVal (m + k)
  | 0, σ => σ
  | k + 1, σ => liftSub (liftSubs k σ)

theorem liftRens_zero {n m : Nat} (ρ : Fin n → Fin m) : liftRens 0 ρ = ρ := rfl

theorem liftRens_succ {n m : Nat} (k : Nat) (ρ : Fin n → Fin m) :
    liftRens (k + 1) ρ = liftRen (liftRens k ρ) := rfl

theorem liftSubs_zero {n m : Nat} (σ : Fin n → EVal m) : liftSubs 0 σ = σ := rfl

theorem liftSubs_succ {n m : Nat} (k : Nat) (σ : Fin n → EVal m) :
    liftSubs (k + 1) σ = liftSub (liftSubs k σ) := rfl

theorem liftRens_var_lt {n m : Nat} {ρ : Fin n → Fin m} :
    ∀ (k : Nat) (i : Fin (n + k)), i.val < k → (liftRens k ρ i).val = i.val
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          simp only [liftRens_succ, liftRen, Fin.cases_succ, Fin.val_succ]
          have hj : j.val < k := by simpa using h
          rw [liftRens_var_lt (ρ := ρ) k j hj]

theorem bit_eq_zero_of_ne {a b : Nat} (h : a ≠ b) : bit (a == b) = 0 := by
  cases hb : (a == b) with
  | true => exact absurd (Nat.beq_eq.mp hb) h
  | false => rfl

theorem bit_eq_one_of_eq {a b : Nat} (h : a = b) : bit (a == b) = 1 := by
  cases hb : (a == b) with
  | true => rfl
  | false =>
      have h2 : (a == b) = true := Nat.beq_eq.mpr h
      rw [hb] at h2
      exact absurd h2 (by simp)

/-- `bit` of two boolean equalities only depends on their truth values. -/
theorem bit_eq_iff {a b c d : Nat} (h : a = b ↔ c = d) : bit (a == b) = bit (c == d) := by
  by_cases h1 : a = b
  · rw [bit_eq_one_of_eq h1, bit_eq_one_of_eq (h.mp h1)]
  · have h2 : c ≠ d := fun h2 => h1 (h.mpr h2)
    rw [bit_eq_zero_of_ne h1, bit_eq_zero_of_ne h2]

/-- Addition of two equations, used to concatenate the per-subterm occurrence counts. -/
theorem add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

/-- `liftRens d Fin.succ` fixes every index below `d`. -/
theorem liftRens_succ_val_lt {N : Nat} (d : Nat) (y : Fin (N + d)) (h : y.val < d) :
    (liftRens d (Fin.succ : Fin N → Fin (N + 1)) y).val = y.val :=
  liftRens_var_lt (ρ := Fin.succ) d y h

/-- Above `d`, `liftRens d Fin.succ` shifts the index by one, i.e. it inserts a fresh
    binder directly outside the innermost `d` binders. -/
theorem liftRens_succ_val_ge {N : Nat} :
    ∀ (d : Nat) (y : Fin (N + d)),
      d ≤ y.val → (liftRens d (Fin.succ : Fin N → Fin (N + 1)) y).val = y.val + 1
  | 0, y, _ => rfl
  | d + 1, y, h => by
      cases y using Fin.cases with
      | zero =>
          simp only [Fin.val_zero] at h
          omega
      | succ j =>
          simp only [liftRens_succ, liftRen, Fin.cases_succ, Fin.val_succ]
          have hj : d ≤ j.val := by simpa using h
          rw [liftRens_succ_val_ge d j hj]

/-- `liftRens d Fin.succ` inserts one fresh binder outside `d` binders, so it keeps every
    level strictly below the base `N` unchanged.  Stating the target context as `(N + 1) + d`
    makes the binder branch definitionally equal to the recursive instance at `d + 1`, which
    is why no associativity reasoning is needed. -/
theorem usesLevel_ren_liftRens_succ_lt {N : Nat} :
    ∀ (d : Nat) {s : TermSort} (t : ETerm s (N + d)) {T : Nat}, T < N →
      usesLevel ((N + 1) + d)
        (renETerm (liftRens d (Fin.succ : Fin N → Fin (N + 1))) t) T
        = usesLevel (N + d) t T
  | d, _, .var y, T, hT => by
      show bit (((N + 1) + d) - 1 -
          (liftRens d (Fin.succ : Fin N → Fin (N + 1)) y).val == T)
        = bit (((N + d) - 1 - y.val) == T)
      apply bit_eq_iff
      by_cases hvar : y.val < d
      · rw [liftRens_succ_val_lt d y hvar]
        constructor <;> intro h <;> omega
      · rw [liftRens_succ_val_ge d y (by omega)]
        constructor <;> intro h <;> omega
  | _, _, .unit, _, _ => rfl
  | _, _, .loc _, _, _ => rfl
  | d, _, .lam e, T, hT => by
      show usesLevel (((N + 1) + d) + 1)
        (renETerm (liftRens (d + 1) (Fin.succ : Fin N → Fin (N + 1))) e) T
        = usesLevel ((N + d) + 1) e T
      exact usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e hT
  | _, _, .recLam _, _, _ => rfl
  | _, _, .capture, _, _ => rfl
  | d, _, .pair v1 v2, T, hT => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_lt (N := N) d v1 hT,
        usesLevel_ren_liftRens_succ_lt (N := N) d v2 hT]
  | d, _, .inl v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .inr v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .roll v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | _, _, .algPass, _, _ => rfl
  | _, _, .algAct, _, _ => rfl
  | _, _, .contP _, _, _ => rfl
  | _, _, .contD _, _, _ => rfl
  | d, _, .val v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .app v1 v2, T, hT => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_lt (N := N) d v1 hT,
        usesLevel_ren_liftRens_succ_lt (N := N) d v2 hT]
  | d, _, .letReg e1 e2, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d e1 hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e2 hT)
  | d, _, .split v e, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d v hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 2) e hT)
  | d, _, .case v e1 e2, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d v hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e1 hT))
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e2 hT)
  | d, _, .unroll v e, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d v hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e hT)
  | d, _, .fix v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .absurd v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .borReg x e, T, hT => by
      simp only [renETerm, usesLevel]
      refine add_congr ?_ (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e hT)
      by_cases hvar : x.val < d
      · rw [liftRens_succ_val_lt d x hvar]
        apply bit_eq_iff
        constructor <;> intro h <;> omega
      · rw [liftRens_succ_val_ge d x (by omega)]
        apply bit_eq_iff
        constructor <;> intro h <;> omega
  | d, _, .refNew _ v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .get v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .replace v1 v2, T, hT => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_lt (N := N) d v1 hT,
        usesLevel_ren_liftRens_succ_lt (N := N) d v2 hT]
  | d, _, .projRef _ v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT
  | d, _, .withAlgPass v e, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d v hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e hT)
  | d, _, .withAlgAct v e, T, hT => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_lt (N := N) d v hT)
        (usesLevel_ren_liftRens_succ_lt (N := N) (d + 1) e hT)
  | d, _, .resume vK _ v, T, hT => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_lt (N := N) d vK hT,
        usesLevel_ren_liftRens_succ_lt (N := N) d v hT]
  | _, _, .allocLin _, _, _ => rfl
  | d, _, .consumeLin v, T, hT => usesLevel_ren_liftRens_succ_lt (N := N) d v hT

/-- The fresh level `N` introduced by `liftRens d Fin.succ` is never occupied: below the
    `d` fixed binders the renaming keeps levels, above them it only raises levels, and each
    of the `d` shifted binders lands strictly above `N`. -/
theorem usesLevel_ren_liftRens_succ_fresh {N : Nat} :
    ∀ (d : Nat) {s : TermSort} (t : ETerm s (N + d)),
      usesLevel ((N + 1) + d)
        (renETerm (liftRens d (Fin.succ : Fin N → Fin (N + 1))) t) N = 0
  | d, _, .var y => by
      show bit (((N + 1) + d) - 1 -
          (liftRens d (Fin.succ : Fin N → Fin (N + 1)) y).val == N) = 0
      apply bit_eq_zero_of_ne
      by_cases hvar : y.val < d
      · rw [liftRens_succ_val_lt d y hvar]
        omega
      · rw [liftRens_succ_val_ge d y (by omega)]
        omega
  | _, _, .unit => rfl
  | _, _, .loc _ => rfl
  | d, _, .lam e => by
      show usesLevel (((N + 1) + d) + 1)
        (renETerm (liftRens (d + 1) (Fin.succ : Fin N → Fin (N + 1))) e) N = 0
      exact usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e
  | _, _, .recLam _ => rfl
  | _, _, .capture => rfl
  | d, _, .pair v1 v2 => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v1,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v2]
  | d, _, .inl v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .inr v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .roll v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | _, _, .algPass => rfl
  | _, _, .algAct => rfl
  | _, _, .contP _ => rfl
  | _, _, .contD _ => rfl
  | d, _, .val v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .app v1 v2 => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v1,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v2]
  | d, _, .letReg e1 e2 => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d e1)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e2)
  | d, _, .split v e => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d v)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1 + 1) e)
  | d, _, .case v e1 e2 => by
      simp only [renETerm, usesLevel]
      exact add_congr (add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d v)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e1))
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e2)
  | d, _, .unroll v e => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d v)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e)
  | d, _, .fix v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .absurd v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .borReg x e => by
      have hb : bit (((N + 1) + d) - 1 -
          (liftRens d (Fin.succ : Fin N → Fin (N + 1)) x).val == N) = 0 := by
        apply bit_eq_zero_of_ne
        by_cases hvar : x.val < d
        · rw [liftRens_succ_val_lt d x hvar]
          omega
        · rw [liftRens_succ_val_ge d x (by omega)]
          omega
      simp only [renETerm, usesLevel]
      exact add_congr hb (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e)
  | d, _, .refNew _ v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .get v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .replace v1 v2 => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v1,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v2]
  | d, _, .projRef _ v => usesLevel_ren_liftRens_succ_fresh (N := N) d v
  | d, _, .withAlgPass v e => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d v)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e)
  | d, _, .withAlgAct v e => by
      simp only [renETerm, usesLevel]
      exact add_congr (usesLevel_ren_liftRens_succ_fresh (N := N) d v)
        (usesLevel_ren_liftRens_succ_fresh (N := N) (d + 1) e)
  | d, _, .resume vK _ v => by
      simp only [renETerm, usesLevel,
        usesLevel_ren_liftRens_succ_fresh (N := N) d vK,
        usesLevel_ren_liftRens_succ_fresh (N := N) d v]
  | _, _, .allocLin _ => rfl
  | d, _, .consumeLin v => usesLevel_ren_liftRens_succ_fresh (N := N) d v

/-- Inside the first `k` binders, `liftSubs k σ` maps an index to a variable of the very
    same index. -/
theorem liftSubs_var_lt {n m : Nat} (σ : Fin n → EVal m) :
    ∀ (k : Nat) (i : Fin (n + k)), i.val < k →
      ∃ y : Fin (m + k), y.val = i.val ∧ liftSubs k σ i = .var y
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
      cases i using Fin.cases with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ j =>
          have hj : j.val < k := by simpa using h
          obtain ⟨y, hyv, hy⟩ := liftSubs_var_lt σ k j hj
          refine ⟨y.succ, ?_, ?_⟩
          · simp only [Fin.val_succ]
            omega
          · show renETerm Fin.succ (liftSubs k σ j) = .var y.succ
            rw [hy]
            rfl

/-- For an index among the first `k`, `liftSubs` maps it positionally, so the tracked
    level `m` of the substituted value behaves like the tracked level `n` of the variable. -/
theorem liftSubs_var_lt_levels {n m : Nat} (σ : Fin n → EVal m) :
    ∀ (k : Nat) (i : Fin (n + k)), i.val < k →
      usesLevel (m + k) (liftSubs k σ i) m = usesLevel (n + k) (.var i) n := by
  intro k i h
  obtain ⟨y, hyv, hy⟩ := liftSubs_var_lt σ k i h
  rw [hy]
  show bit (((m + k) - 1 - y.val) == m) = bit (((n + k) - 1 - i.val) == n)
  rw [hyv]
  apply bit_eq_iff
  constructor <;> intro hh <;> omega

/-- For an index at or beyond the first `k + 1` binders, the substituted value avoids the
    base level `m`: one `Fin.succ` shift is always present, which moves every level of the
    substituted value strictly above `m`. -/
theorem liftSubs_avoids {n m : Nat} (σ : Fin n → EVal m) :
    ∀ (k : Nat) (i : Fin (n + (k + 1))), k + 1 ≤ i.val →
      usesLevel (m + (k + 1)) (liftSubs (k + 1) σ i) m = 0
  | 0, i, h => by
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero] at h
          omega
      | succ j =>
          show usesLevel (m + 1) (renETerm Fin.succ (liftSubs 0 σ j)) m = 0
          exact usesLevel_ren_liftRens_succ_fresh (N := m) (d := 0) (liftSubs 0 σ j)
  | k + 1, i, h => by
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero] at h
          omega
      | succ j =>
          have hj : k + 1 ≤ j.val := by simpa using h
          have hstep : liftSubs ((k + 1) + 1) σ (Fin.succ j)
              = renETerm Fin.succ (liftSubs (k + 1) σ j) := rfl
          rw [hstep]
          refine Eq.trans (usesLevel_ren_liftRens_succ_lt (N := m + (k + 1)) (d := 0) (T := m)
            (liftSubs (k + 1) σ j) (by omega)) ?_
          exact liftSubs_avoids σ k j hj

theorem liftRens_var_ge {n m : Nat} {ρ : Fin n → Fin m} :
    ∀ (k : Nat) (i : Fin (n + k)), k ≤ i.val → k ≤ (liftRens k ρ i).val
  | 0, i, _ => Nat.zero_le _
  | k + 1, i, h => by
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero] at h
          omega
      | succ j =>
          simp only [liftRens_succ, liftRen, Fin.cases_succ, Fin.val_succ]
          have hj : k ≤ j.val := by simpa using h
          have := liftRens_var_ge (ρ := ρ) k j hj
          omega

end Irinquia.Proofs


namespace Irinquia.Proofs

theorem usesLevel_ren_bound {n m : Nat} {ρ : Fin n → Fin m} :
    ∀ {s : TermSort} (k : Nat) (e : ETerm s (n + k)),
      usesLevel (m + k) (renETerm (liftRens k ρ) e) m = usesLevel (n + k) e n
  | _, k, .var y => by
      show bit (((m + k) - 1 - (liftRens k ρ y).val) == m) =
        bit (((n + k) - 1 - y.val) == n)
      apply bit_eq_iff
      constructor <;> intro h
      · by_cases hlt : y.val < k
        · have hfix := liftRens_var_lt (ρ := ρ) k y hlt; omega
        · have hge := liftRens_var_ge (ρ := ρ) k y (by omega); omega
      · by_cases hlt : y.val < k
        · have hfix := liftRens_var_lt (ρ := ρ) k y hlt; omega
        · have hge := liftRens_var_ge (ρ := ρ) k y (by omega); omega
  | _, _, .unit => rfl
  | _, _, .loc _ => rfl
  | _, k, .lam e => usesLevel_ren_bound (ρ := ρ) (k + 1) e
  | _, _, .recLam _ => rfl
  | _, _, .capture => rfl
  | _, k, .pair v1 v2 => by
      simp [usesLevel, renETerm, usesLevel_ren_bound k v1, usesLevel_ren_bound k v2]
  | _, k, .inl v => usesLevel_ren_bound k v
  | _, k, .inr v => usesLevel_ren_bound k v
  | _, k, .roll v => usesLevel_ren_bound k v
  | _, _, .algPass => rfl
  | _, _, .algAct => rfl
  | _, _, .contP _ => rfl
  | _, _, .contD _ => rfl
  | _, k, .val v => usesLevel_ren_bound k v
  | _, k, .app v1 v2 => by
      simp [usesLevel, renETerm, usesLevel_ren_bound k v1, usesLevel_ren_bound k v2]
  | _, k, .letReg e1 e2 => by
      simp only [usesLevel, renETerm]
      exact add_congr (usesLevel_ren_bound k e1) (usesLevel_ren_bound (k + 1) e2)
  | _, k, .split v e => by
      simp only [usesLevel, renETerm]
      exact add_congr (usesLevel_ren_bound k v) (usesLevel_ren_bound (k + 2) e)
  | _, k, .case v e1 e2 => by
      simp only [usesLevel, renETerm]
      exact add_congr (add_congr (usesLevel_ren_bound k v)
        (usesLevel_ren_bound (k + 1) e1)) (usesLevel_ren_bound (k + 1) e2)
  | _, k, .unroll v e => by
      simp only [usesLevel, renETerm]
      exact add_congr (usesLevel_ren_bound k v) (usesLevel_ren_bound (k + 1) e)
  | _, k, .fix v => usesLevel_ren_bound k v
  | _, k, .absurd v => by
      simp only [usesLevel, renETerm, usesLevel_ren_bound k v]
  | _, k, .borReg x e => by
      simp only [usesLevel, renETerm]
      refine add_congr ?_ (usesLevel_ren_bound (k + 1) e)
      apply bit_eq_iff
      constructor <;> intro h
      · by_cases hlt : x.val < k
        · have hfix := liftRens_var_lt (ρ := ρ) k x hlt; omega
        · have hge := liftRens_var_ge (ρ := ρ) k x (by omega); omega
      · by_cases hlt : x.val < k
        · have hfix := liftRens_var_lt (ρ := ρ) k x hlt; omega
        · have hge := liftRens_var_ge (ρ := ρ) k x (by omega); omega
  | _, k, .refNew _ v => usesLevel_ren_bound k v
  | _, k, .get v => usesLevel_ren_bound k v
  | _, k, .replace v1 v2 => by
      simp [usesLevel, renETerm, usesLevel_ren_bound k v1, usesLevel_ren_bound k v2]
  | _, k, .projRef _ v => usesLevel_ren_bound k v
  | _, k, .withAlgPass v e => by
      simp only [usesLevel, renETerm]
      exact add_congr (usesLevel_ren_bound k v) (usesLevel_ren_bound (k + 1) e)
  | _, k, .withAlgAct v e => by
      simp only [usesLevel, renETerm]
      exact add_congr (usesLevel_ren_bound k v) (usesLevel_ren_bound (k + 1) e)
  | _, k, .resume vK b v => by
      simp [usesLevel, renETerm, usesLevel_ren_bound k vK, usesLevel_ren_bound k v]
  | _, _, .allocLin _ => rfl
  | _, k, .consumeLin v => usesLevel_ren_bound k v

/-- Level transport under a `(k + 1)`-fold lifted substitution.  The family is indexed by
    one *plus* `k` because a bare `σ` is not level-avoiding: only once at least one `Fin.succ`
    shift is present does a substituted value really avoid the base level `m`. -/
theorem usesLevel_sub_bound {n m : Nat} (σ : Fin n → EVal m) :
    ∀ {s : TermSort} (k : Nat) (e : ETerm s (n + (k + 1))),
      usesLevel (m + (k + 1)) (subETerm (liftSubs (k + 1) σ) e) m
        = usesLevel (n + (k + 1)) e n
  | _, k, .var y => by
      by_cases hlt : y.val < k + 1
      · simp only [subETerm]
        exact liftSubs_var_lt_levels σ (k + 1) y hlt
      · have hge : k + 1 ≤ y.val := by omega
        have hleft : usesLevel (m + (k + 1))
            (subETerm (liftSubs (k + 1) σ) (.var y)) m = 0 := by
          simp only [subETerm]
          exact liftSubs_avoids σ k y hge
        have hright : usesLevel (n + (k + 1)) (.var y) n = 0 := by
          simp only [usesLevel]
          apply bit_eq_zero_of_ne
          have hy : y.val < n + (k + 1) := y.isLt
          omega
        rw [hleft, hright]
  | _, _, .unit => rfl
  | _, _, .loc _ => rfl
  | _, k, .lam e => usesLevel_sub_bound σ (k + 1) e
  | _, _, .recLam _ => rfl
  | _, _, .capture => rfl
  | _, k, .pair v1 v2 => by
      simp [usesLevel, subETerm, usesLevel_sub_bound σ k v1, usesLevel_sub_bound σ k v2]
  | _, k, .inl v => usesLevel_sub_bound σ k v
  | _, k, .inr v => usesLevel_sub_bound σ k v
  | _, k, .roll v => usesLevel_sub_bound σ k v
  | _, _, .algPass => rfl
  | _, _, .algAct => rfl
  | _, _, .contP _ => rfl
  | _, _, .contD _ => rfl
  | _, k, .val v => usesLevel_sub_bound σ k v
  | _, k, .app v1 v2 => by
      simp [usesLevel, subETerm, usesLevel_sub_bound σ k v1, usesLevel_sub_bound σ k v2]
  | _, k, .letReg e1 e2 => by
      simp only [usesLevel, subETerm]
      exact add_congr (usesLevel_sub_bound σ k e1) (usesLevel_sub_bound σ (k + 1) e2)
  | _, k, .split v e => by
      simp only [usesLevel, subETerm]
      exact add_congr (usesLevel_sub_bound σ k v) (usesLevel_sub_bound σ (k + 2) e)
  | _, k, .case v e1 e2 => by
      simp only [usesLevel, subETerm]
      exact add_congr (add_congr (usesLevel_sub_bound σ k v)
        (usesLevel_sub_bound σ (k + 1) e1)) (usesLevel_sub_bound σ (k + 1) e2)
  | _, k, .unroll v e => by
      simp only [usesLevel, subETerm]
      exact add_congr (usesLevel_sub_bound σ k v) (usesLevel_sub_bound σ (k + 1) e)
  | _, k, .fix v => usesLevel_sub_bound σ k v
  | _, k, .absurd v => by
      simp only [usesLevel, subETerm, usesLevel_sub_bound σ k v]
  | _, k, .borReg x e => by
      simp only [usesLevel, subETerm]
      refine add_congr ?_ (usesLevel_sub_bound σ (k + 1) e)
      by_cases hlt : x.val < k + 1
      · exact liftSubs_var_lt_levels σ (k + 1) x hlt
      · have hge : k + 1 ≤ x.val := by omega
        have hleft : usesLevel (m + (k + 1)) (liftSubs (k + 1) σ x) m = 0 :=
          liftSubs_avoids σ k x hge
        have hright : bit (((n + (k + 1)) - 1 - x.val) == n) = 0 := by
          apply bit_eq_zero_of_ne
          have hx : x.val < n + (k + 1) := x.isLt
          omega
        rw [hleft, hright]
  | _, k, .refNew _ v => usesLevel_sub_bound σ k v
  | _, k, .get v => usesLevel_sub_bound σ k v
  | _, k, .replace v1 v2 => by
      simp [usesLevel, subETerm, usesLevel_sub_bound σ k v1, usesLevel_sub_bound σ k v2]
  | _, k, .projRef _ v => usesLevel_sub_bound σ k v
  | _, k, .withAlgPass v e => by
      simp only [usesLevel, subETerm]
      exact add_congr (usesLevel_sub_bound σ k v) (usesLevel_sub_bound σ (k + 1) e)
  | _, k, .withAlgAct v e => by
      simp only [usesLevel, subETerm]
      exact add_congr (usesLevel_sub_bound σ k v) (usesLevel_sub_bound σ (k + 1) e)
  | _, k, .resume vK b v => by
      simp [usesLevel, subETerm, usesLevel_sub_bound σ k vK, usesLevel_sub_bound σ k v]
  | _, _, .allocLin _ => rfl
  | _, k, .consumeLin v => usesLevel_sub_bound σ k v

end Irinquia.Proofs

namespace Irinquia.Proofs

/-! ## Binder-usage transport -/

theorem BinderOK_ren {n m : Nat} {a : RTy} {ρ : Fin n → Fin m} {e : EExpr (n + 1)}
    (h : BinderOK a e) : BinderOK a (renETerm (liftRen ρ) e) := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show usesLevel (m + 1) (renETerm (liftRens 1 ρ) e) m = 1
    rw [usesLevel_ren_bound (k := 1)]
    exact h

theorem BinderOK_sub {n m : Nat} {a : RTy} {σ : Fin n → EVal m} {e : EExpr (n + 1)}
    (h : BinderOK a e) : BinderOK a (subETerm (liftSub σ) e) := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show usesLevel (m + 1) (subETerm (liftSubs 1 σ) e) m = 1
    rw [usesLevel_sub_bound (k := 0)]
    exact h

theorem BinderOK2_ren {n m : Nat} {a1 a2 : RTy} {ρ : Fin n → Fin m} {e : EExpr (n + 2)}
    (h : BinderOK2 a1 a2 e) :
    BinderOK2 a1 a2 (renETerm (liftRen (liftRen ρ)) e) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ?_
      show usesLevel (m + 2) (renETerm (liftRens 2 ρ) e) m = 1
      rw [usesLevel_ren_bound (k := 2)]
      exact h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ?_
      show usesLevel (m + 2) (renETerm (liftRens 2 ρ) e) (m + 1) = 1
      have hstep := usesLevel_ren_bound (n := n + 1) (m := m + 1) (ρ := liftRen ρ) (k := 1) e
      exact hstep.trans h2

theorem BinderOK2_sub {n m : Nat} {a1 a2 : RTy} {σ : Fin n → EVal m} {e : EExpr (n + 2)}
    (h : BinderOK2 a1 a2 e) :
    BinderOK2 a1 a2 (subETerm (liftSub (liftSub σ)) e) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ?_
      show usesLevel (m + 2) (subETerm (liftSubs 2 σ) e) m = 1
      rw [usesLevel_sub_bound (k := 1)]
      exact h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ?_
      show usesLevel (m + 2) (subETerm (liftSubs 2 σ) e) (m + 1) = 1
      have hstep := usesLevel_sub_bound (σ := liftSub σ) (n := n + 1) (m := m + 1) (k := 0) e
      exact hstep.trans h2

end Irinquia.Proofs
