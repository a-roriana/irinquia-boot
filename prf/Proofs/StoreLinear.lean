import Runtime
import Proofs.ObligFn

/-!
# Linear-cell store typing: markers, coherence and its preservation

This file lands the *store-typing half* of the linear-resource discipline, in an additive form
that does not disturb the existing `StoreOk`/`STCellsLeBelow` proofs:

* `RTy.isLinRes` -- the decidable marker that a store cell is the `l1` capability cell of a
  region (`RegTy.active` cell type `.linRes r`);
* `RTy.payloadTy` -- the payload type of a cell (a linear cell stores a `unit` payload);
  with `payloadTy_of_not_linRes`, the bridge used later to restate the `StoreOk` payload
  clause;
* `StoreLin ST S` -- length agreement plus coherence between the store typing's
  linear-cell markers and the runtime cell modalities: a cell typed `.linRes r` is an `l1`
  runtime cell, every other stored cell type is an `l0` runtime cell;
* `locOblig_eq_nil_of_not_linRes` / `locOblig_of_linRes` -- under `StoreLin` an `l0`
  (non-`.linRes`) cell type owns nothing and a linear cell type owns at most its own
  location (the key input for `rval_l0_empty` at the discard positions);
* `StoreLin` is preserved by region entry/free and by linear allocation (the fresh cell is
  typed `.linRes r`).

The remaining mechanical step (next round) is to move `StoreOk`'s payload clause to
`payloadTy`, add the `rLoc` marker premise, and add `rLinLoc`/`rAllocLin`/`rConsumeLin`; that
lets `StoreLin` be *derived* from `StoreOk` and gives the linearized rules their store side.
Nothing here changes any existing judgment, so the tree stays green.
-/

namespace Irinquia.Proofs

/-! ## 2. Obligation facts for coherent linear cells -/

/-- A non-linear cell type (`isLinRes = false`) is an `l0` runtime cell, hence the location
    has no linear obligation. -/
theorem locOblig_eq_nil_of_not_linRes {ST : StoreTy} {S : Store} (hlin : StoreLin ST S)
    {j c : Nat} {tys : List RTy} {a : RTy} {cells : List RCell} {cell : RCell}
    (hst : ST[j]? = some (.active tys)) (hc : tys[c]? = some a)
    (ha : a.isLinRes = false)
    (hs : S[j]? = some (.active cells)) (hcell : cells[c]? = some cell) :
    locOblig S ⟨j, c⟩ = [] := by
  have hm : cell.mod.lower = .l0 := (hlin.2 j c tys a cells cell hst hc hs hcell).2 ha
  unfold locOblig locLin
  simp only [hs, hcell]
  rw [hm]
  simp

/-- A linear cell type is an `l1` runtime cell, so its location owns `[]` (consumed) or
    `[⟨j,c⟩]` (unconsumed). -/
theorem locOblig_of_linRes {ST : StoreTy} {S : Store} (hlin : StoreLin ST S)
    {j c : Nat} {tys : List RTy} {a : RTy} {cells : List RCell} {cell : RCell}
    (hst : ST[j]? = some (.active tys)) (hc : tys[c]? = some a)
    (ha : a.isLinRes = true)
    (hs : S[j]? = some (.active cells)) (hcell : cells[c]? = some cell) :
    locOblig S ⟨j, c⟩ = [] ∨ locOblig S ⟨j, c⟩ = [⟨j, c⟩] := by
  have hm : cell.mod.lower = .l1 := (hlin.2 j c tys a cells cell hst hc hs hcell).1 ha
  unfold locOblig locLin
  simp only [hs, hcell]
  rw [hm]
  cases hc' : cell.consumed with
  | false => exact Or.inr (by simp)
  | true => exact Or.inl (by simp)

/-! ## 3. `StoreLin` is preserved by the store operations -/

/-- Region entry (an empty active region appended to both stores). -/
theorem storeLin_append_region {ST : StoreTy} {S : Store} (h : StoreLin ST S) :
    StoreLin (ST ++ [RegTy.active []]) (S ++ [RegionState.active []]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro j c tys a cells cell hst hc hs hcl
  by_cases hlt : j < S.length
  · have hlt' : j < ST.length := by have := h.1; omega
    exact h.2 j c tys a cells cell
      (by rw [List.getElem?_append_left hlt'] at hst; exact hst) hc
      (by rw [List.getElem?_append_left hlt] at hs; exact hs) hcl
  · have hge : S.length ≤ j := by omega
    rw [List.getElem?_append_right hge] at hs
    by_cases h0 : j - S.length = 0
    · rw [h0] at hs
      simp only [List.getElem?_cons_zero, Option.some.injEq, RegionState.active.injEq] at hs
      subst hs
      cases hcl
    · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hs
      cases hs

/-- Freeing region `i` (never active in the new store typing). -/
theorem storeLin_free {ST : StoreTy} {S : Store} (h : StoreLin ST S) (i : Nat) :
    StoreLin (storeTyFree ST i) (storeFree S i) := by
  refine ⟨by rw [storeFree_length, storeTyFree_length]; exact h.1, ?_⟩
  intro j c tys a cells cell hst hc hs hcl
  by_cases hji : i = j
  · rw [hji] at hst
    by_cases hlt : j < ST.length
    · rw [storeTyFree_getElem?_self hlt] at hst
      cases hst
    · rw [storeTyFree_getElem?_self_none (by omega)] at hst
      cases hst
  · exact h.2 j c tys a cells cell
      (by rw [storeTyFree_getElem?_ne hji] at hst; exact hst) hc
      (by rw [storeFree_getElem?_ne hji] at hs; exact hs) hcl

/-- Linear allocation: the store typing gains a `.linRes r` cell type, the runtime store
    gains the fresh `linCell`; every old cell is unchanged. -/
theorem storeLin_alloc_lin {ST : StoreTy} {S : Store} (h : StoreLin ST S)
    {r : Nat} {tys : List RTy} {cells : List RCell}
    (hst : ST[r]? = some (.active tys)) (hs : S[r]? = some (.active cells))
    (hlen : cells.length = tys.length) :
    StoreLin (storeTyAppendCell ST r (.linRes r)) (storeAllocLinear S r) := by
  have hrlt : r < ST.length := list_getElem?_some_lt hst
  have hrltS : r < S.length := by have := h.1; omega
  refine ⟨by rw [storeAllocLinear_length, storeTyAppendCell_length]; exact h.1, ?_⟩
  intro j c tys' a cells' cell hst' hc' hs' hcl'
  by_cases hjr : j = r
  · rw [hjr] at hst' hs'
    have hst'' : (storeTyAppendCell ST r (.linRes r))[r]? =
        some (.active (tys ++ [.linRes r])) := storeTyAppendCell_getElem?_self hst
    have hs'' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
      storeAllocLinear_getElem?_self hs
    rw [hst''] at hst'
    rw [hs''] at hs'
    simp only [Option.some.injEq, RegionState.active.injEq] at hst' hs'
    cases hst'
    cases hs'
    by_cases hclt : c < tys.length
    · have hc0 : tys[c]? = some a := by
        rw [List.getElem?_append_left (l₂ := [.linRes r]) hclt] at hc'
        exact hc'
      have hcl0 : cells[c]? = some cell := by
        rw [List.getElem?_append_left (l₂ := [linCell]) (by omega)] at hcl'
        exact hcl'
      exact h.2 r c tys a cells cell hst hc0 hs hcl0
    · by_cases hceq : c = tys.length
      · rw [hceq] at hc' hcl'
        rw [List.getElem?_append_right (by omega), Nat.sub_self] at hc'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        rw [List.getElem?_append_right (by omega)] at hcl'
        have h0 : tys.length - cells.length = 0 := by omega
        rw [h0] at hcl'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hcl'
        cases hc'
        cases hcl'
        exact ⟨fun _ => rfl, fun ha => absurd ha (by simp [RTy.isLinRes])⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hc'
        cases hc'
  · have hst'' : (storeTyAppendCell ST r (.linRes r))[j]? = ST[j]? :=
      storeTyAppendCell_getElem?_ne (by omega) _
    have hs'' : (storeAllocLinear S r)[j]? = S[j]? := storeAllocLinear_getElem?_ne (by omega)
    rw [hst''] at hst'
    rw [hs''] at hs'
    exact h.2 j c tys' a cells' cell hst' hc' hs' hcl'

/-! ## 4. Modality invariance of consumption and update -/

theorem storeConsumeLinear_getElem?_ne_region {S : Store} {l : Loc} {j : Nat}
    (h : l.regId ≠ j) : (storeConsumeLinear S l)[j]? = S[j]? := by
  cases hs : S[l.regId]? with
  | none => simp [storeConsumeLinear, hs]
  | some rs =>
      cases rs with
      | freed => simp [storeConsumeLinear, hs]
      | active cells =>
          cases hc : cells[l.cellId]? with
          | none => simp [storeConsumeLinear, hs, hc]
          | some cell =>
              simp only [storeConsumeLinear, hs, hc]
              exact List.getElem?_set_ne h

/-- `storeConsumeLinear` never changes a cell's modality (it only flips `consumed`). -/
theorem exists_cell_mod_of_consume {S : Store} {l : Loc} {j c : Nat}
    {cells : List RCell} {cell : RCell}
    (hs : (storeConsumeLinear S l)[j]? = some (.active cells))
    (hc : cells[c]? = some cell) :
    ∃ (cells0 : List RCell) (cell0 : RCell),
      S[j]? = some (.active cells0) ∧ cells0[c]? = some cell0 ∧ cell0.mod = cell.mod := by
  by_cases hjr : j = l.regId
  · subst hjr
    cases hs0 : S[l.regId]? with
    | none =>
        have hval : storeConsumeLinear S l = S := by simp [storeConsumeLinear, hs0]
        rw [hval] at hs
        rw [hs0] at hs
        cases hs
    | some rs =>
        cases rs with
        | freed =>
            have hval : storeConsumeLinear S l = S := by simp [storeConsumeLinear, hs0]
            rw [hval] at hs
            rw [hs0] at hs
            cases hs
        | active cells0 =>
            cases hc0 : cells0[l.cellId]? with
            | none =>
                have hval : storeConsumeLinear S l = S := by
                  simp [storeConsumeLinear, hs0, hc0]
                rw [hval] at hs
                rw [hs0] at hs
                have hcells : cells = cells0 := by
                  injection hs with h
                  injection h with h'
                  exact h'.symm
                rw [hcells] at hc
                exact ⟨cells0, cell, rfl, hc, rfl⟩
            | some cell0 =>
                rw [storeConsumeLinear_getElem?_self hs0 hc0] at hs
                have hcells : cells = cells0.set l.cellId { cell0 with consumed := true } := by
                  injection hs with h
                  injection h with h'
                  exact h'.symm
                rw [hcells] at hc
                by_cases hce : c = l.cellId
                · subst hce
                  rw [List.getElem?_set_self (list_getElem?_some_lt hc0)] at hc
                  simp only [Option.some.injEq] at hc
                  cases hc
                  exact ⟨cells0, cell0, rfl, hc0, rfl⟩
                · rw [List.getElem?_set_ne (Ne.symm hce)] at hc
                  exact ⟨cells0, cell, rfl, hc, rfl⟩
  · rw [storeConsumeLinear_getElem?_ne_region (by omega)] at hs
    exact ⟨cells, cell, hs, hc, rfl⟩

theorem exists_cell_mod_of_update {S : Store} {l : Loc} {v : EVal 0} {j c : Nat}
    {cells : List RCell} {cell : RCell}
    (hs : (storeUpdate S l v)[j]? = some (.active cells))
    (hc : cells[c]? = some cell) :
    ∃ (cells0 : List RCell) (cell0 : RCell),
      S[j]? = some (.active cells0) ∧ cells0[c]? = some cell0 ∧ cell0.mod = cell.mod := by
  by_cases hjr : j = l.regId
  · subst hjr
    cases hs0 : S[l.regId]? with
    | none =>
        have hval : storeUpdate S l v = S := by simp [storeUpdate, hs0]
        rw [hval] at hs
        rw [hs0] at hs
        cases hs
    | some rs =>
        cases rs with
        | freed =>
            have hval : storeUpdate S l v = S := by simp [storeUpdate, hs0]
            rw [hval] at hs
            rw [hs0] at hs
            cases hs
        | active cells0 =>
            cases hc0 : cells0[l.cellId]? with
            | none =>
                have hval : storeUpdate S l v = S.set l.regId (.active cells0) := by
                  simp [storeUpdate, hs0, hc0, RCell.withVal]
                rw [hval] at hs
                have hlt : l.regId < S.length := list_getElem?_some_lt hs0
                rw [List.getElem?_set_self hlt] at hs
                have hcells : cells = cells0 := by
                  injection hs with h
                  injection h with h'
                  exact h'.symm
                rw [hcells] at hc
                exact ⟨cells0, cell, rfl, hc, rfl⟩
            | some cell0 =>
                have hlt : l.regId < S.length := list_getElem?_some_lt hs0
                rw [storeUpdate_getElem?_self hs0 hc0 hlt] at hs
                have hcells : cells = cells0.set l.cellId { cell0 with val := v } := by
                  injection hs with h
                  injection h with h'
                  exact h'.symm
                rw [hcells] at hc
                by_cases hce : c = l.cellId
                · subst hce
                  rw [List.getElem?_set_self (list_getElem?_some_lt hc0)] at hc
                  simp only [Option.some.injEq] at hc
                  cases hc
                  exact ⟨cells0, cell0, rfl, hc0, rfl⟩
                · rw [List.getElem?_set_ne (Ne.symm hce)] at hc
                  exact ⟨cells0, cell, rfl, hc, rfl⟩
  · rw [storeUpdate_getElem?_ne (by omega)] at hs
    exact ⟨cells, cell, hs, hc, rfl⟩

/-- `StoreLin` is preserved by consumption. -/
theorem storeLin_consume {ST : StoreTy} {S : Store} (h : StoreLin ST S) (l : Loc) :
    StoreLin ST (storeConsumeLinear S l) := by
  refine ⟨by rw [storeConsumeLinear_length]; exact h.1, ?_⟩
  intro j c tys a cells cell hst hc hs hcl
  obtain ⟨cells0, cell0, hs0, hc0, hmod⟩ := exists_cell_mod_of_consume hs hcl
  have hres := h.2 j c tys a cells0 cell0 hst hc hs0 hc0
  rw [← hmod]
  exact hres

/-- `StoreLin` is preserved by payload update. -/
theorem storeLin_update {ST : StoreTy} {S : Store} (h : StoreLin ST S) (l : Loc)
    (v : EVal 0) : StoreLin ST (storeUpdate S l v) := by
  refine ⟨by rw [storeUpdate_length]; exact h.1, ?_⟩
  intro j c tys a cells cell hst hc hs hcl
  obtain ⟨cells0, cell0, hs0, hc0, hmod⟩ := exists_cell_mod_of_update hs hcl
  have hres := h.2 j c tys a cells0 cell0 hst hc hs0 hc0
  rw [← hmod]
  exact hres

end Irinquia.Proofs
