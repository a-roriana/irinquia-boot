import Runtime
import Proofs.Soundness

/-!
# Layer 1 linear-resource lifecycle and ownership accounting

Store-level dynamic creation / consumption of linear (`l1`) cells, together with the
ownership list `O` of exactly the unconsumed linear locations (`LinAccounting`), and a
pair of machine witnesses showing that the region-exit leak is governed by the linear
resource's *lifecycle*:

* allocate a linear cell, then exit the region **without** consuming it  -> `.leaked`;
* allocate, **consume**, then exit                                     -> safe final step.
-/

namespace Irinquia.Proofs

/-! ## 1. Ownership predicate -/

/-! ## 2. Dynamic allocation and consumption -/

/-- A fresh, unconsumed linear (`l1`) cell. -/
def linCell : RCell := ⟨.unit, Modality.lin, false, false⟩

/-- Append an unconsumed linear cell to region `r` (the region must be active). -/
def storeAllocLinear (S : Store) (r : Nat) : Store :=
  match S[r]? with
  | some (.active cells) => S.set r (.active (cells ++ [linCell]))
  | _ => S

/-- Mark the cell at `l` as consumed (its slot is kept). -/
def storeConsumeLinear (S : Store) (l : Loc) : Store :=
  match S[l.regId]? with
  | some (.active cells) =>
      match cells[l.cellId]? with
      | some cell => S.set l.regId (.active (cells.set l.cellId { cell with consumed := true }))
      | none => S
  | _ => S

/-! ## 3. Basic store-level facts -/

theorem storeAllocLinear_getElem?_self {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) :
    (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) := by
  simp only [storeAllocLinear, hs]
  exact List.getElem?_set_self (by
    apply Nat.lt_of_not_le
    intro hge
    rw [List.getElem?_eq_none hge] at hs
    cases hs)

theorem storeAllocLinear_getElem?_ne {S : Store} {r j : Nat} (h : r ≠ j) :
    (storeAllocLinear S r)[j]? = S[j]? := by
  simp only [storeAllocLinear]
  cases hs : S[r]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          exact List.getElem?_set_ne (a := RegionState.active (cells ++ [linCell])) h

theorem storeAllocLinear_length (S : Store) (r : Nat) :
    (storeAllocLinear S r).length = S.length := by
  simp only [storeAllocLinear]
  cases hs : S[r]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells => simp [List.length_set]

theorem storeConsumeLinear_getElem?_self {S : Store} {l : Loc} {cells : List RCell}
    {cell : RCell} (hs : S[l.regId]? = some (.active cells)) (hc : cells[l.cellId]? = some cell) :
    (storeConsumeLinear S l)[l.regId]? =
      some (.active (cells.set l.cellId { cell with consumed := true })) := by
  simp only [storeConsumeLinear, hs, hc]
  exact List.getElem?_set_self (by
    apply Nat.lt_of_not_le
    intro hge
    rw [List.getElem?_eq_none hge] at hs
    cases hs)

theorem storeConsumeLinear_length (S : Store) (l : Loc) :
    (storeConsumeLinear S l).length = S.length := by
  simp only [storeConsumeLinear]
  cases hs : S[l.regId]? with
  | none => rfl
  | some rs =>
      cases rs with
      | freed => rfl
      | active cells =>
          cases hc : cells[l.cellId]? with
          | none => simp [hc]
          | some cell => simp [hc, List.length_set]

/-- `storeConsumeLinear` leaves every *other* region index untouched. -/
theorem storeConsumeLinear_getElem?_ne_reg {S : Store} {l : Loc} {j : Nat}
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

/-- Consuming a cell keeps `StoreOk`: the payload and the cell-type list are unchanged,
    only the `consumed` flag of one runtime cell is set. -/
theorem storeOk_storeConsumeLinear {ST : StoreTy} {S : Store} (h : StoreOk ST S)
    (l : Loc) : StoreOk ST (storeConsumeLinear S l) := by
  rw [storeOk_iff] at h ⊢
  obtain ⟨hlen, hcells⟩ := h
  refine ⟨by rw [storeConsumeLinear_length]; exact hlen, fun j => ?_⟩
  by_cases hj : j = l.regId
  · subst hj
    simp only [CellOk]
    cases hs : S[l.regId]? with
    | none =>
        have hval : storeConsumeLinear S l = S := by simp [storeConsumeLinear, hs]
        rw [hval]
        exact hcells l.regId
    | some rs =>
        cases rs with
        | freed =>
            have hval : storeConsumeLinear S l = S := by simp [storeConsumeLinear, hs]
            rw [hval]
            exact hcells l.regId
        | active cells =>
            cases hc : cells[l.cellId]? with
            | none =>
                have hval : storeConsumeLinear S l = S := by
                  simp [storeConsumeLinear, hs, hc]
                rw [hval]
                exact hcells l.regId
            | some cell =>
                have hnew : (storeConsumeLinear S l)[l.regId]? =
                    some (.active (cells.set l.cellId { cell with consumed := true })) :=
                  storeConsumeLinear_getElem?_self hs hc
                rw [hnew]
                have hcellok := hcells l.regId
                simp only [CellOk, hs] at hcellok
                cases hstj : ST[l.regId]? with
                | none =>
                    rw [hstj] at hcellok
                    exact hcellok
                | some rt =>
                    cases rt with
                    | freed =>
                        rw [hstj] at hcellok
                        exact hcellok
                    | active tys =>
                        rw [hstj] at hcellok
                        refine ⟨by rw [List.length_set]; exact hcellok.1, ?_⟩
                        intro c a cell' hty hcell'
                        by_cases hce : c = l.cellId
                        · subst hce
                          have hlt : l.cellId < cells.length :=
                            (List.getElem?_eq_some_iff.mp hc).1
                          rw [List.getElem?_set_self hlt] at hcell'
                          cases hcell'
                          have hold := hcellok.2 l.cellId a cell hty hc
                          exact ⟨hold.1, hold.2⟩
                        · rw [List.getElem?_set_ne (l := cells) (i := l.cellId) (j := c)
                            (Ne.symm hce)] at hcell'
                          exact hcellok.2 c a cell' hty hcell'
  · simp only [CellOk]
    have hval : (storeConsumeLinear S l)[j]? = S[j]? :=
      storeConsumeLinear_getElem?_ne_reg (by omega)
    rw [hval]
    exact hcells j

/-- Consuming `l` removes exactly that linear obligation. -/
theorem consumeLinear_not_unconsumed {S : Store} {l : Loc} {cells : List RCell} {cell : RCell}
    (hs : S[l.regId]? = some (.active cells)) (hc : cells[l.cellId]? = some cell) :
    ¬ IsUnconsumedLinR (storeConsumeLinear S l) l := by
  rintro ⟨cells', cell', hs', hc', _, hcons⟩
  rw [storeConsumeLinear_getElem?_self hs hc] at hs'
  simp only [Option.some.injEq, RegionState.active.injEq] at hs'
  subst hs'
  rw [List.getElem?_set_self (by
    apply Nat.lt_of_not_le
    intro hge
    rw [List.getElem?_eq_none hge] at hc
    cases hc)] at hc'
  simp only [Option.some.injEq] at hc'
  subst hc'
  simp at hcons

/-- Allocating in region `r` adds exactly one unconsumed linear obligation, at `⟨r, n⟩`. -/
theorem allocLinear_unconsumed {S : Store} {r : Nat} {cells : List RCell}
    (hs : S[r]? = some (.active cells)) :
    IsUnconsumedLinR (storeAllocLinear S r) ⟨r, cells.length⟩ := by
  refine ⟨cells ++ [linCell], linCell, storeAllocLinear_getElem?_self hs, ?_, rfl, rfl⟩
  exact list_getElem?_append_singleton_self cells linCell

/-! ## 4. Region-exit safety from consumption -/

/-- If the cells of the exited region are exactly the cells after consuming every owned
    linear location of that region, the region is leak-free. -/
theorem consume_all_region_cells_leak_free (cells : List RCell) :
    hasUnconsumedLinR (cells.map (fun c => { c with consumed := true })) = false := by
  induction cells with
  | nil => rfl
  | cons c rest _ih =>
      simp [hasUnconsumedLinR, List.any_cons]

/-! ## 5. Machine witnesses: the leak follows the resource's lifecycle -/

/-- Allocate a linear cell in region `0`, then leave the region without consuming it:
    the machine traps with `.leaked`. -/
theorem alloc_then_exit_leaks :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [linCell]] [])
      (.trapped .leaked) :=
  Step.letExitLeaked rfl (by decide)

/-- Allocate, then consume: the region is leak-free and the exit step succeeds. -/
theorem consume_then_exit_ok :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        [RegionState.active [{ linCell with consumed := true }]] [])
      (.running (.val (.unit : EVal 0)) [] (storeFree [RegionState.active [{ linCell with consumed := true }]] 0) []) :=
  Step.letExit

theorem consume_then_exit_leak_free :
    hasUnconsumedLinR [{ linCell with consumed := true }] = false := by
  decide

/-! ## 6. The load-bearing lemma for route B: ownership exclusion

If no owned linear location lies in region `i`, that region holds no unconsumed linear
cell.  Note the *hypothesis* `∀ l ∈ O, l.regId ≠ i`: a bare store-level "no obligations"
invariant (route A) would be destroyed by any `allocLin` inside a live `let` body, so the
exclusion necessarily goes through the ownership list `O` of the typing.
-/

/-- A region holds an unconsumed linear cell iff some cell is a linear `l1` cell that is
    still unconsumed. -/
theorem hasUnconsumedLinR_witness {cells : List RCell} (h : hasUnconsumedLinR cells = true) :
    ∃ (c : Nat) (cell : RCell), cells[c]? = some cell ∧ cell.mod.lower = .l1 ∧
      cell.consumed = false := by
  obtain ⟨cell, hmem, hpred⟩ := List.any_eq_true.mp h
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact ⟨c, cell, hc, hpred.1, by simpa using hpred.2⟩

/-- **Ownership exclusion** (route B crux): if the ownership list contains no location of
    region `i`, then region `i` is leak-free. -/
theorem linAccounting_region_clean {S : Store} {O : List Loc} (h : LinAccounting S O)
    {i : Nat} (hno : ∀ l ∈ O, l.regId ≠ i) {cells : List RCell}
    (hs : S[i]? = some (.active cells)) : hasUnconsumedLinR cells = false := by
  cases hany : hasUnconsumedLinR cells with
  | false => rfl
  | true =>
      obtain ⟨c, cell, hc, hmod, hcons⟩ := hasUnconsumedLinR_witness hany
      have hmem : (⟨i, c⟩ : Loc) ∈ O :=
        (h.2 ⟨i, c⟩).mp ⟨cells, cell, hs, hc, hmod, hcons⟩
      exact absurd rfl (hno ⟨i, c⟩ hmem)

/-- Owned locations are exactly the consumed-linear cells; in particular a consumed cell
    is no longer owned. -/
theorem linAccounting_not_mem_of_consumed {S : Store} {O : List Loc} (h : LinAccounting S O)
    {l : Loc} {cells : List RCell} {cell : RCell} (hs : S[l.regId]? = some (.active cells))
    (hc : cells[l.cellId]? = some cell) (hcons : cell.consumed = true) : l ∉ O := by
  intro hmem
  obtain ⟨cells', cell', hs', hc', _, hfalse⟩ := (h.2 l).mpr hmem
  rw [hs] at hs'
  simp only [Option.some.injEq, RegionState.active.injEq] at hs'
  subst hs'
  rw [hc] at hc'
  simp only [Option.some.injEq] at hc'
  subst hc'
  rw [hcons] at hfalse
  cases hfalse

/-- Alloc: the fresh location joins the ownership list. -/
theorem linAccounting_alloc_mem {S : Store} {O : List Loc} (_h : LinAccounting S O) {r : Nat}
    {cells : List RCell} (hs : S[r]? = some (.active cells)) :
    IsUnconsumedLinR (storeAllocLinear S r) ⟨r, cells.length⟩ :=
  allocLinear_unconsumed hs

/-! ## 7. Discharge ⇒ leak-free (progress/preservation support)

Mirrors the Layer 1.5 `hasUnconsumedLin_false_of_discharged`: if every *linear* cell of a
region is already consumed, the region has no undischarged linear obligation.
-/

theorem hasUnconsumedLinR_false_of_discharged {cells : List RCell}
    (h : ∀ (c : Nat) (cell : RCell), cells[c]? = some cell → cell.mod.lower = .l1 →
      cell.consumed = true) :
    hasUnconsumedLinR cells = false := by
  cases hany : hasUnconsumedLinR cells with
  | false => rfl
  | true =>
      obtain ⟨c, cell, hc, hmod, hcons⟩ := hasUnconsumedLinR_witness hany
      rw [h c cell hc hmod] at hcons
      cases hcons

/-- The ownership list of a well-accounted store: an owned location is exactly an
    unconsumed linear cell (membership form). -/
theorem linAccounting_mem_iff {S : Store} {O : List Loc} (h : LinAccounting S O) {l : Loc} :
    l ∈ O ↔ IsUnconsumedLinR S l :=
  (h.2 l).symm

/-- Splitting the ownership list: an obligation in `O₁ ++ O₂` belongs to one of them. -/
theorem linAccounting_append_elim {S : Store} {O₁ O₂ : List Loc}
    (_h : LinAccounting S (O₁ ++ O₂)) {l : Loc} (hl : l ∈ O₁ ++ O₂) :
    l ∈ O₁ ∨ l ∈ O₂ :=
  List.mem_append.mp hl

/-! ## 8. Store-transport for the ownership list (needed by `step_preservation`)

In the linear-free fragment the obligations never change, so the accounting list `O`
stays fixed while the store evolves.  These are the transports for the store-changing
steps (`let`-entry, region exit, `replace`).
-/

/-- Appending a fresh (empty) region does not change the store's obligations. -/
theorem linAccounting_append_region {S : Store} {O : List Loc} (h : LinAccounting S O) :
    LinAccounting (S ++ [RegionState.active []]) O := by
  refine ⟨h.1, fun l => ?_⟩
  constructor
  · rintro ⟨cells, cell, hs, hc, hmod, hcons⟩
    rw [List.getElem?_append] at hs
    split at hs
    · exact (h.2 l).mp ⟨cells, cell, hs, hc, hmod, hcons⟩
    · have h0 : l.regId - S.length = 0 := list_getElem?_singleton hs
      rw [h0] at hs
      simp only [List.getElem?_cons_zero, Option.some.injEq, RegionState.active.injEq] at hs
      subst hs
      simp only [List.getElem?_nil] at hc
      exact absurd hc (by simp)
  · intro hmem
    obtain ⟨cells, cell, hs, hc, hmod, hcons⟩ := (h.2 l).mpr hmem
    refine ⟨cells, cell, ?_, hc, hmod, hcons⟩
    rw [List.getElem?_append_left (list_getElem?_some_lt hs)]
    exact hs

/-- Freeing a region that owns no obligation preserves the accounting. -/
theorem linAccounting_free {S : Store} {O : List Loc} (h : LinAccounting S O)
    {i : Nat} (hno : ∀ l ∈ O, l.regId ≠ i) : LinAccounting (storeFree S i) O := by
  refine ⟨h.1, fun l => ?_⟩
  constructor
  · rintro ⟨cells, cell, hs, hc, hmod, hcons⟩
    rw [storeFree_getElem?] at hs
    split at hs
    · split at hs <;> cases hs
    · exact (h.2 l).mp ⟨cells, cell, hs, hc, hmod, hcons⟩
  · intro hmem
    obtain ⟨cells, cell, hs, hc, hmod, hcons⟩ := (h.2 l).mpr hmem
    have hne : i ≠ l.regId := Ne.symm (hno l hmem)
    refine ⟨cells, cell, ?_, hc, hmod, hcons⟩
    rw [storeFree_getElem?_ne hne]
    exact hs

/-! ## 9. Machine-level linear lifecycle chain

The two runs share the same allocation and the same exit frame; they differ only by the
consumption step in between, which shows that the `.leaked` trap is decided by the
*lifecycle* of the linear resource and not by any static property of the store.
-/

/-- Region `0` of the store after allocating one linear cell. -/
def linStoreAlloc : Store := storeAllocLinear [RegionState.active []] 0

/-- The allocated region carries an undischarged linear obligation. -/
theorem linStoreAlloc_dirty : hasUnconsumedLinR [linCell] = true := by decide

theorem linStoreAlloc_get : linStoreAlloc[0]? = some (.active [linCell]) := rfl

theorem linStoreConsumed_get :
    (storeConsumeLinear linStoreAlloc ⟨0, 0⟩)[0]? =
      some (.active [{ linCell with consumed := true }]) := by
  simp only [linStoreAlloc, storeAllocLinear, storeConsumeLinear, List.getElem?_cons_zero,
    List.set_cons_zero]
  rfl

/-- Path 1: allocate, then leave the region **without** consuming -> `.leaked`. -/
theorem lin_chain_leak :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0] linStoreAlloc [])
      (.trapped .leaked) :=
  Step.letExitLeaked linStoreAlloc_get (by decide)

/-- Path 2: allocate, **consume**, then leave the region -> the exit step is taken. -/
theorem lin_chain_ok :
    Step (.running (.val (.unit : EVal 0)) [.letMark 0]
        (storeConsumeLinear linStoreAlloc ⟨0, 0⟩) [])
      (.running (.val (.unit : EVal 0)) []
        (storeFree (storeConsumeLinear linStoreAlloc ⟨0, 0⟩) 0) []) :=
  Step.letExit

/-- After consuming, the region-exit leak premise can no longer be met. -/
theorem lin_chain_consumed_clean :
    ¬ ∃ cells, (storeConsumeLinear linStoreAlloc ⟨0, 0⟩)[0]? = some (.active cells) ∧
      hasUnconsumedLinR cells = true := by
  rintro ⟨cells, hc, hany⟩
  rw [linStoreConsumed_get] at hc
  simp only [Option.some.injEq, RegionState.active.injEq] at hc
  subst hc
  simp only [hasUnconsumedLinR, List.any_cons, List.any_nil] at hany
  simp at hany

/-- The two runs differ exactly by the consumption step: the leak is available iff the
    linear obligation is undischarged. -/
theorem lin_chain_dichotomy :
    (∃ st', Step (.running (.val (.unit : EVal 0)) [.letMark 0] linStoreAlloc []) st' ∧
        st'.isTrapped) ∧
      ¬ ∃ cells, (storeConsumeLinear linStoreAlloc ⟨0, 0⟩)[0]? = some (.active cells) ∧
        hasUnconsumedLinR cells = true :=
  ⟨⟨_, lin_chain_leak, trivial⟩, lin_chain_consumed_clean⟩

/-! ## 10. `StoreOk` after a linear allocation -/

/-- Allocating one linear cell keeps `StoreOk`: store and store typing both grow by one
    `unit` cell in the *same* region `r`, so the per-region length equations survive; the
    old cells keep their types (prefix property) and their runtime typings are transported
    by `rtyping_cells_mono`, while the fresh cell types as `unit`. -/
theorem storeOk_allocLinear {ST : StoreTy} {S : Store} (h : StoreOk ST S)
    {r : Nat} {tys : List RTy} {cells : List RCell}
    (hst : ST[r]? = some (RegTy.active tys))
    (hs : S[r]? = some (RegionState.active cells))
    (hlen : cells.length = tys.length) :
    StoreOk (storeTyAppendCell ST r (.linRes r)) (storeAllocLinear S r) := by
  obtain ⟨hSlen, hclause⟩ := h
  have hrlt : r < ST.length := (List.getElem?_eq_some_iff.mp hst).1
  have hS' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
    storeAllocLinear_getElem?_self hs
  have hST' : (storeTyAppendCell ST r (.linRes r))[r]? =
      some (RegTy.active (tys ++ [.linRes r])) :=
    storeTyAppendCell_getElem?_self hst
  have hmono : STCellsLeBelow ST.length ST (storeTyAppendCell ST r (.linRes r)) :=
    stCellsLeBelow_of_cellsLe (stCellsLe_appendCell ST r (.linRes r)) (Nat.le_refl _)
  have hmono' : ∀ j, j < ST.length →
      STCellsLeBelow (j + 1) ST (storeTyAppendCell ST r (.linRes r)) := fun j hj =>
    stCellsLeBelow_mono (Nat.succ_le_of_lt hj) hmono
  refine ⟨by rw [storeAllocLinear_length, storeTyAppendCell_length, hSlen], ?_⟩
  intro j
  have hc := hclause j
  by_cases hj : j = r
  · -- the region that grew
    subst j
    rw [hST', hS']
    have hc0 : cells.length = tys.length ∧
        ∀ (c : Nat) (a : RTy) (cell : RCell), tys[c]? = some a → cells[c]? = some cell →
          RTy.wf (r + 1) a ∧ RTyping ST (r + 1) RCtx.empty cell.val a.payloadTy := by
      rw [hst, hs] at hc
      exact hc
    obtain ⟨hclen, hcells⟩ := hc0
    refine ⟨by simp only [List.length_append, List.length_singleton, hclen], ?_⟩
    intro c a cell hty hcell
    by_cases hclt : c < tys.length
    · rw [List.getElem?_append_left (l₂ := [RTy.linRes r]) hclt] at hty
      rw [List.getElem?_append_left (l₂ := [linCell]) (by omega)] at hcell
      obtain ⟨hwf, htyped⟩ := hcells c a cell hty hcell
      exact ⟨hwf, rtyping_cells_mono (hmono' r (by omega)) htyped⟩
    · have hclen2 : c < (tys ++ [RTy.linRes r]).length := (List.getElem?_eq_some_iff.mp hty).1
      have hceq : c = tys.length := by
        simp only [List.length_append, List.length_singleton] at hclen2
        omega
      subst hceq
      have hty' : (tys ++ [RTy.linRes r])[tys.length]? = some (RTy.linRes r) := by
        rw [List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      have hcell' : (cells ++ [linCell])[tys.length]? = some linCell := by
        rw [List.getElem?_append_right (by omega)]
        have h0 : tys.length - cells.length = 0 := by omega
        rw [h0]
        rfl
      rw [hty'] at hty
      rw [hcell'] at hcell
      have ha : a = RTy.linRes r := by simpa using hty.symm
      have hce : cell = linCell := by simpa using hcell.symm
      subst ha
      subst hce
      exact ⟨by simp [RTy.wf, RTy.wfB],
        by simpa [RTy.payloadTy, RTy.isLinRes, linCell] using RTyping.rUnit⟩
  · -- every other region is untouched
    have hSTj : (storeTyAppendCell ST r (.linRes r))[j]? = ST[j]? :=
      storeTyAppendCell_getElem?_ne (by omega) (RTy.linRes r)
    have hSj : (storeAllocLinear S r)[j]? = S[j]? := storeAllocLinear_getElem?_ne (by omega)
    rw [hSTj, hSj]
    cases h1 : ST[j]? with
    | none =>
        rw [h1] at hc
        cases h2 : S[j]? with
        | none => rw [h2] at hc; exact hc
        | some rs => rw [h2] at hc; exact hc
    | some rt =>
        cases rt with
        | freed =>
            rw [h1] at hc
            cases h2 : S[j]? with
            | none => rw [h2] at hc; exact hc
            | some rs =>
                cases rs with
                | freed => rw [h2] at hc; exact hc
                | active _ => rw [h2] at hc; exact hc
        | active tys2 =>
            rw [h1] at hc
            have hjlt : j < ST.length := (List.getElem?_eq_some_iff.mp h1).1
            cases h2 : S[j]? with
            | none => rw [h2] at hc; exact hc
            | some rs =>
                cases rs with
                | freed => rw [h2] at hc; exact hc
                | active cells2 =>
                    rw [h2] at hc
                    have hc0 : cells2.length = tys2.length ∧
                        ∀ (c : Nat) (a : RTy) (cell : RCell), tys2[c]? = some a →
                          cells2[c]? = some cell →
                          RTy.wf (j + 1) a ∧ RTyping ST (j + 1) RCtx.empty cell.val a.payloadTy := by
                      simpa using hc
                    obtain ⟨hcl2, hcells2⟩ := hc0
                    refine ⟨hcl2, ?_⟩
                    intro c a cell hty hcell
                    obtain ⟨hwf, htyped⟩ := hcells2 c a cell hty hcell
                    exact ⟨hwf, rtyping_cells_mono (hmono' j hjlt) htyped⟩

/-- Allocating one linear cell extends the ownership list by the fresh location. -/
theorem linAccounting_alloc {S : Store} {O : List Loc} (h : LinAccounting S O)
    {r : Nat} {cells : List RCell} (hs : S[r]? = some (.active cells)) :
    LinAccounting (storeAllocLinear S r) (O ++ [⟨r, cells.length⟩]) := by
  obtain ⟨hnd, hmem⟩ := h
  have hS' : (storeAllocLinear S r)[r]? = some (.active (cells ++ [linCell])) :=
    storeAllocLinear_getElem?_self hs
  have hlin : linCell.mod.lower = .l1 := rfl
  have hunc : linCell.consumed = false := rfl
  have hnew : IsUnconsumedLinR (storeAllocLinear S r) ⟨r, cells.length⟩ := by
    refine ⟨cells ++ [linCell], linCell, hS', ?_, hlin, hunc⟩
    rw [List.getElem?_append_right (by simp), Nat.sub_self]
    rfl
  have hfresh : (⟨r, cells.length⟩ : Loc) ∉ O := by
    intro hmemO
    have hun := (hmem ⟨r, cells.length⟩).mpr hmemO
    obtain ⟨cs, c, hcs, hc, -, -⟩ := hun
    rw [hs] at hcs
    obtain rfl : cs = cells := by simpa using hcs.symm
    have hlt := (List.getElem?_eq_some_iff.mp hc).1
    simp only [] at hlt
    omega
  have hother : ∀ l : Loc, l.regId ≠ r →
      (IsUnconsumedLinR (storeAllocLinear S r) l ↔ IsUnconsumedLinR S l) := by
    intro l hl
    have hs1 : (storeAllocLinear S r)[l.regId]? = S[l.regId]? :=
      storeAllocLinear_getElem?_ne (Ne.symm hl)
    constructor
    · rintro ⟨cs, c, hcs, hc, hm, hcon⟩
      exact ⟨cs, c, by rw [← hs1]; exact hcs, hc, hm, hcon⟩
    · rintro ⟨cs, c, hcs, hc, hm, hcon⟩
      exact ⟨cs, c, by rw [hs1]; exact hcs, hc, hm, hcon⟩
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b = ⟨r, cells.length⟩ := List.mem_singleton.mp hb
    subst hb'
    exact hfresh (hab ▸ ha)
  · intro l
    constructor
    · intro hun
      by_cases hl : l.regId = r
      · have hr : r = l.regId := hl.symm
        have hsl : S[l.regId]? = some (.active cells) := by rw [← hr]; exact hs
        have hS'l : (storeAllocLinear S r)[l.regId]? =
            some (.active (cells ++ [linCell])) := by rw [← hr]; exact hS'
        obtain ⟨cs, c, hcs, hc, hm, hcon⟩ := hun
        rw [hS'l] at hcs
        obtain rfl : cs = cells ++ [linCell] := by simpa using hcs.symm
        have hclt : l.cellId < (cells ++ [linCell]).length := (List.getElem?_eq_some_iff.mp hc).1
        rw [List.length_append, List.length_singleton] at hclt
        by_cases hce : l.cellId = cells.length
        · have hlnew : l = ⟨r, cells.length⟩ := by
            cases l
            simp only at hl hce ⊢
            rw [hl, hce]
          rw [hlnew]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · have hcl2 : l.cellId < cells.length := by omega
          have hc' : cells[l.cellId]? = some c := by
            rw [List.getElem?_append_left (l₂ := [linCell]) hcl2] at hc
            exact hc
          have hlin' : IsUnconsumedLinR S l := ⟨cells, c, hsl, hc', hm, hcon⟩
          exact List.mem_append_left _ ((hmem l).mp hlin')
      · have := (hother l hl).mp hun
        exact List.mem_append_left _ ((hmem l).mp this)
    · intro hmem'
      rcases List.mem_append.mp hmem' with hin | hnew'
      · have hun := (hmem l).mpr hin
        by_cases hl : l.regId = r
        · have hr : r = l.regId := hl.symm
          have hsl : S[l.regId]? = some (.active cells) := by rw [← hr]; exact hs
          have hS'l : (storeAllocLinear S r)[l.regId]? =
              some (.active (cells ++ [linCell])) := by rw [← hr]; exact hS'
          obtain ⟨cs, c, hcs, hc, hm, hcon⟩ := hun
          rw [hsl] at hcs
          have hcs' : cs = cells := by simpa using hcs.symm
          rw [hcs'] at hc
          have hclt : l.cellId < cells.length := (List.getElem?_eq_some_iff.mp hc).1
          refine ⟨cells ++ [linCell], c, hS'l, ?_, hm, hcon⟩
          rw [List.getElem?_append_left (l₂ := [linCell]) hclt]
          exact hc
        · exact (hother l hl).mpr hun
      · have hle : l = ⟨r, cells.length⟩ := List.mem_singleton.mp hnew'
        rw [hle]
        exact hnew

theorem storeConsumeLinear_getElem?_ne {S : Store} {l l' : Loc} (h : l.regId ≠ l'.regId) :
    (storeConsumeLinear S l)[l'.regId]? = S[l'.regId]? := by
  cases hs : S[l.regId]? with
  | none =>
      have hval : storeConsumeLinear S l = S := by simp only [storeConsumeLinear, hs]
      rw [hval]
  | some rs =>
      cases rs with
      | freed =>
          have hval : storeConsumeLinear S l = S := by simp only [storeConsumeLinear, hs]
          rw [hval]
      | active cells =>
          cases hc : cells[l.cellId]? with
          | none =>
              have hval : storeConsumeLinear S l = S := by
                simp only [storeConsumeLinear, hs, hc]
              rw [hval]
          | some cell =>
              have hval : storeConsumeLinear S l =
                  S.set l.regId (.active (cells.set l.cellId { cell with consumed := true })) := by
                simp only [storeConsumeLinear, hs, hc]
              rw [hval]
              exact List.getElem?_set_ne
                (a := RegionState.active (cells.set l.cellId { cell with consumed := true })) h

theorem mem_filter_ne {l l' : Loc} {O : List Loc} :
    l' ∈ O.filter (fun x => decide (x ≠ l)) ↔ l' ∈ O ∧ l' ≠ l := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, decide_eq_true h2⟩

theorem nodup_filter_ne {O : List Loc} (l : Loc) (h : O.Nodup) :
    (O.filter (fun x => decide (x ≠ l))).Nodup :=
  h.filter _

/-- Consuming the linear cell at `l` drops exactly `l` from the ownership list. -/
theorem linAccounting_consume {S : Store} {O : List Loc} (h : LinAccounting S O)
    {l : Loc} {cells : List RCell} {cell : RCell}
    (hs : S[l.regId]? = some (.active cells)) (hc : cells[l.cellId]? = some cell) :
    LinAccounting (storeConsumeLinear S l) (O.filter (fun x => decide (x ≠ l))) := by
  obtain ⟨hnd, hmem⟩ := h
  have hS' : (storeConsumeLinear S l)[l.regId]? =
      some (.active (cells.set l.cellId { cell with consumed := true })) :=
    storeConsumeLinear_getElem?_self hs hc
  have hcellAt : (cells.set l.cellId { cell with consumed := true })[l.cellId]? =
      some { cell with consumed := true } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).1
  -- the consumed cell is no longer an obligation
  have hnotAt : ¬ IsUnconsumedLinR (storeConsumeLinear S l) l := by
    rintro ⟨cs, c, hcs, hcc, -, hcon⟩
    rw [hS'] at hcs
    obtain rfl : cs = cells.set l.cellId { cell with consumed := true } := by
      simpa using hcs.symm
    rw [hcellAt] at hcc
    have hce : c = { cell with consumed := true } := by simpa using hcc.symm
    rw [hce] at hcon
    exact absurd hcon (by simp)
  refine ⟨nodup_filter_ne l hnd, ?_⟩
  intro l'
  rw [mem_filter_ne]
  constructor
  · rintro hun
    have hlne : l' ≠ l := by
      intro heq
      exact hnotAt (heq ▸ hun)
    refine ⟨?_, hlne⟩
    by_cases hr : l'.regId = l.regId
    · obtain ⟨cs, c, hcs, hcc, hm, hcon⟩ := hun
      have hS'l : (storeConsumeLinear S l)[l'.regId]? =
          some (.active (cells.set l.cellId { cell with consumed := true })) := by
        rw [hr]; exact hS'
      rw [hS'l] at hcs
      obtain rfl : cs = cells.set l.cellId { cell with consumed := true } := by
        simpa using hcs.symm
      have hcne : l'.cellId ≠ l.cellId := by
        intro heq
        exact hlne (by cases l'; cases l; simp_all)
      have hc' : cells[l'.cellId]? = some c := by
        rw [List.getElem?_set_ne (l := cells) (i := l.cellId) (j := l'.cellId)
          (a := ({ cell with consumed := true } : RCell)) (by omega)] at hcc
        exact hcc
      have hun0 : IsUnconsumedLinR S l' := ⟨cells, c, by rw [hr]; exact hs, hc', hm, hcon⟩
      exact (hmem l').mp hun0
    · obtain ⟨cs, c, hcs, hcc, hm, hcon⟩ := hun
      have hstep : (storeConsumeLinear S l)[l'.regId]? = S[l'.regId]? :=
        storeConsumeLinear_getElem?_ne (by omega)
      have hun0 : IsUnconsumedLinR S l' := by
        refine ⟨cs, c, ?_, hcc, hm, hcon⟩
        rw [← hstep]
        exact hcs
      exact (hmem l').mp hun0
  · rintro ⟨hin, hlne⟩
    have hun := (hmem l').mpr hin
    obtain ⟨cs, c, hcs, hcc, hm, hcon⟩ := hun
    by_cases hr : l'.regId = l.regId
    · have hsl' : S[l'.regId]? = some (.active cells) := by rw [hr]; exact hs
      rw [hsl'] at hcs
      have hcs' : cs = cells := by simpa using hcs.symm
      rw [hcs'] at hcc
      have hcne : l'.cellId ≠ l.cellId := by
        intro heq
        exact hlne (by cases l'; cases l; simp_all)
      refine ⟨cells.set l.cellId { cell with consumed := true }, c, ?_, ?_, hm, hcon⟩
      · rw [hr]; exact hS'
      rw [List.getElem?_set_ne (l := cells) (i := l.cellId) (j := l'.cellId)
        (a := ({ cell with consumed := true } : RCell)) (by omega)]
      exact hcc
    · have hstep : (storeConsumeLinear S l)[l'.regId]? = S[l'.regId]? :=
        storeConsumeLinear_getElem?_ne (by omega)
      exact ⟨cs, c, by rw [hstep]; exact hcs, hcc, hm, hcon⟩


/-- An empty accounting list means the store holds no unconsumed linear cell. -/
theorem not_isUnconsumed_of_linAccounting_nil {S : Store} (h : LinAccounting S []) (l : Loc) :
    ¬ IsUnconsumedLinR S l := by
  intro hu
  have hm : l ∈ ([] : List Loc) := (linAccounting_mem_iff h).mpr hu
  simp at hm

end Irinquia.Proofs