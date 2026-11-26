/-
# Cell-level monotonicity of store typings

`allocLin` grows a store by appending one cell to an *existing, active* region below the
current bound, so the store typing must grow with it and an `RTyping` derivation has to be
transported from `ST` to `ST` with one more cell type in some region.  The variance that
makes this work is `STCellsLe` (defined in `Runtime`): same region count, freed stays
freed, and every active region's cell-type list only grows at the end.

This file provides the order-theoretic prerequisites and the *interfaces* the two
inductions consume (`stCellsLe_freed`, `stCellsLe_active`).
-/
import Runtime

namespace Irinquia
namespace Proofs

/-! ## 1. Reflexivity -/

theorem cellListLe_refl (o : Option RegTy) : CellListLe o o := by
  cases o with
  | none => trivial
  | some rt =>
      cases rt with
      | freed => trivial
      | active tys => exact ⟨Nat.le_refl _, fun i _ => rfl⟩

theorem stCellsLe_refl (ST : StoreTy) : STCellsLe ST ST :=
  ⟨rfl, fun j _ => cellListLe_refl ST[j]?⟩

theorem stCellsLe_length {ST ST' : StoreTy} (h : STCellsLe ST ST') : ST.length = ST'.length :=
  h.1

theorem cellListLe_none {o o' : Option RegTy} (h : CellListLe o o') (ho : o = none) :
    o' = none := by
  rw [ho] at h
  cases o' with
  | none => rfl
  | some rt => cases rt <;> exact absurd h (by simp [CellListLe])

theorem cellListLe_freed {o o' : Option RegTy} (h : CellListLe o o')
    (ho : o = some RegTy.freed) : o' = some RegTy.freed := by
  rw [ho] at h
  cases o' with
  | none => exact absurd h (by simp [CellListLe])
  | some rt =>
      cases rt with
      | freed => rfl
      | active _ => exact absurd h (by simp [CellListLe])

/-! ## 2. Interface consumed by the transport inductions -/

/-- A freed region stays freed under cell-level extension. -/
theorem stCellsLe_freed {ST ST' : StoreTy} (h : STCellsLe ST ST') {j : Nat}
    (hj : j < ST.length) : ST[j]? = some RegTy.freed → ST'[j]? = some RegTy.freed := by
  intro hf
  exact cellListLe_freed (h.2 j hj) hf

/-- An active region's old cell types are a prefix of the new ones. -/
theorem stCellsLe_active {ST ST' : StoreTy} (h : STCellsLe ST ST') {j : Nat}
    (hj : j < ST.length) {tys tys' : List RTy}
    (h1 : ST[j]? = some (RegTy.active tys)) (h2 : ST'[j]? = some (RegTy.active tys')) :
    tys.length ≤ tys'.length ∧ ∀ i, i < tys.length → tys'[i]? = tys[i]? := by
  have hc := h.2 j hj
  rw [h1, h2] at hc
  exact hc

/-- Cell-level extension is transitive. -/
theorem cellListLe_trans {o1 o2 o3 : Option RegTy} (h12 : CellListLe o1 o2)
    (h23 : CellListLe o2 o3) : CellListLe o1 o3 := by
  match o1, o2, o3, h12, h23 with
  | none, none, none, _, _ => trivial
  | some RegTy.freed, some RegTy.freed, some RegTy.freed, _, _ => trivial
  | some (RegTy.active t1), some (RegTy.active t2), some (RegTy.active t3), h12, h23 =>
      exact ⟨Nat.le_trans h12.1 h23.1, fun i hi =>
        by rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

theorem stCellsLe_trans {ST1 ST2 ST3 : StoreTy} (h12 : STCellsLe ST1 ST2)
    (h23 : STCellsLe ST2 ST3) : STCellsLe ST1 ST3 := by
  refine ⟨h12.1.trans h23.1, fun j hj => cellListLe_trans (h12.2 j hj) (h23.2 j ?_)⟩
  rw [← h12.1]
  exact hj

/-! ## 3. `FreedRange` transport -/

theorem freedRange_cells_mono {lo hi : Nat} {ST ST' : StoreTy} (h : STCellsLe ST ST')
    (hlohi : hi ≤ ST.length) (hfr : FreedRange lo hi ST) : FreedRange lo hi ST' := by
  intro j cells hlo hhi hcontra
  have hj : j < ST.length := by omega
  have hc := h.2 j hj
  cases hlt : ST[j]? with
  | none =>
      rw [cellListLe_none hc hlt] at hcontra
      exact absurd hcontra (by simp)
  | some rt =>
      cases rt with
      | freed =>
          rw [cellListLe_freed hc hlt] at hcontra
          exact absurd hcontra (by simp)
      | active cs => exact absurd hlt (hfr j cs hlo hhi)

/-- `FreedRange` transport using only the truncated relation. -/
theorem freedRange_cells_mono_below {lo hi : Nat} {ST ST' : StoreTy}
    (h : STCellsLeBelow hi ST ST') (hfr : FreedRange lo hi ST) : FreedRange lo hi ST' := by
  intro j cells hlo hhi hcontra
  have hc := h j hhi
  cases hlt : ST[j]? with
  | none =>
      rw [cellListLe_none hc hlt] at hcontra
      exact absurd hcontra (by simp)
  | some rt =>
      cases rt with
      | freed =>
          rw [cellListLe_freed hc hlt] at hcontra
          exact absurd hcontra (by simp)
      | active cs => exact absurd hlt (hfr j cs hlo hhi)

/-! ## 4. The truncated relation `STCellsLeBelow` -/

theorem stCellsLeBelow_of_agreeBelow {bound : Nat} {ST ST' : StoreTy}
    (h : ∀ j, j < bound → ST[j]? = ST'[j]?) : STCellsLeBelow bound ST ST' :=
  fun j hj => by rw [h j hj]; exact cellListLe_refl _

theorem stCellsLeBelow_of_cellsLe {bound : Nat} {ST ST' : StoreTy} (h : STCellsLe ST ST')
    (hb : bound ≤ ST.length) : STCellsLeBelow bound ST ST' :=
  fun j hj => h.2 j (by omega)

theorem cellListLe_active_inv {cells : List RTy} {o' : Option RegTy}
    (h : CellListLe (some (RegTy.active cells)) o') : ∃ cells', o' = some (RegTy.active cells') := by
  cases o' with
  | none => exact absurd h (by simp [CellListLe])
  | some rt =>
      cases rt with
      | freed => exact absurd h (by simp [CellListLe])
      | active t => exact ⟨t, rfl⟩

theorem stCellsLeBelow_refl (bound : Nat) (ST : StoreTy) : STCellsLeBelow bound ST ST :=
  fun _ _ => cellListLe_refl _

theorem stCellsLeBelow_trans {bound : Nat} {ST1 ST2 ST3 : StoreTy}
    (h12 : STCellsLeBelow bound ST1 ST2) (h23 : STCellsLeBelow bound ST2 ST3) :
    STCellsLeBelow bound ST1 ST3 :=
  fun j hj => cellListLe_trans (h12 j hj) (h23 j hj)

theorem stCellsLeBelow_mono {bound bound' : Nat} {ST ST' : StoreTy} (hbb : bound ≤ bound')
    (h : STCellsLeBelow bound' ST ST') : STCellsLeBelow bound ST ST' :=
  fun j hj => h j (by omega)

theorem stCellsLe_of_below {ST ST' : StoreTy} (h : STCellsLeBelow ST.length ST ST')
    (hlen : ST.length = ST'.length) : STCellsLe ST ST' :=
  ⟨hlen, fun j hj => h j hj⟩

/-! ## 5. Appending one cell type -/

theorem storeTyAppendCell_getElem?_ne {ST : StoreTy} {r j : Nat} (hj : r ≠ j) (ty : RTy) :
    (storeTyAppendCell ST r ty)[j]? = ST[j]? := by
  unfold storeTyAppendCell
  split
  · next tys _ => exact List.getElem?_set_ne (a := RegTy.active (tys ++ [ty])) (by omega)
  · rfl

theorem storeTyAppendCell_getElem?_self {ST : StoreTy} {r : Nat} {tys : List RTy} {ty : RTy}
    (hst : ST[r]? = some (RegTy.active tys)) :
    (storeTyAppendCell ST r ty)[r]? = some (RegTy.active (tys ++ [ty])) := by
  have hlt : r < ST.length := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hst
    exact hlt
  unfold storeTyAppendCell
  rw [hst]
  exact List.getElem?_set_self hlt

theorem storeTyAppendCell_length (ST : StoreTy) (r : Nat) (ty : RTy) :
    (storeTyAppendCell ST r ty).length = ST.length := by
  unfold storeTyAppendCell
  split
  · next _ _ => exact List.length_set
  · rfl

theorem cellListLe_appendCell {r j : Nat} {ty : RTy} (ST : StoreTy) :
    CellListLe ST[j]? (storeTyAppendCell ST r ty)[j]? := by
  cases hlt : ST[r]? with
  | none =>
      rw [show storeTyAppendCell ST r ty = ST from by simp only [storeTyAppendCell, hlt]]
      exact cellListLe_refl _
  | some rt =>
      cases rt with
      | freed =>
          rw [show storeTyAppendCell ST r ty = ST from by simp only [storeTyAppendCell, hlt]]
          exact cellListLe_refl _
      | active tys =>
          by_cases hjr : j = r
          · subst hjr
            have hred : storeTyAppendCell ST j ty = ST.set j (RegTy.active (tys ++ [ty])) := by
              simp only [storeTyAppendCell, hlt]
            have hjb : j < ST.length := by
              obtain ⟨hjb, -⟩ := List.getElem?_eq_some_iff.mp hlt
              exact hjb
            rw [hred, hlt, List.getElem?_set_self (a := RegTy.active (tys ++ [ty])) hjb]
            refine ⟨by rw [List.length_append]; omega, ?_⟩
            intro i hi
            exact List.getElem?_append_left (l₂ := [ty]) hi
          · rw [storeTyAppendCell_getElem?_ne (by omega)]
            exact cellListLe_refl _

theorem stCellsLe_appendCell (ST : StoreTy) (r : Nat) (ty : RTy) :
    STCellsLe ST (storeTyAppendCell ST r ty) := by
  refine ⟨?_, fun j _ => cellListLe_appendCell ST⟩
  cases hlt : ST[r]? with
  | none => simp only [storeTyAppendCell, hlt]
  | some rt =>
      cases rt with
      | freed => simp only [storeTyAppendCell, hlt]
      | active tys =>
          rw [show storeTyAppendCell ST r ty = ST.set r (RegTy.active (tys ++ [ty])) from by
            simp only [storeTyAppendCell, hlt]]
          simp only [List.length_set]

end Proofs
end Irinquia
