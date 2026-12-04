import Init.Omega
import Proofs.TypingModMorph

namespace Irinquia.Proofs

/-! ## Closed-form lattice invariant & `Val` transport for `TypingSubst` -/

/-- Exhaustive list of the 6 modalities for fast `List.all` checks. -/
def allMods : List Modality :=
  [Modality.zero, Modality.aff, Modality.any, Modality.dep, Modality.lin, Modality.rel]

theorem modality_mem_allMods (m : Modality) : m ∈ allMods := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> simp [allMods, Modality.zero, Modality.aff, Modality.any,
    Modality.dep, Modality.lin, Modality.rel]

theorem forall_mod {P : Modality → Bool} (h : allMods.all P = true) : ∀ m, P m = true :=
  fun m => List.all_eq_true.mp h m (modality_mem_allMods m)

/-- Closed-form 6-element lattice invariant for an outer slot `z : Fin n` in `SubstInvBase`:
    `zFree = hasFreeVar z v`, `(mi0, mm0)` = base `(in, mid)` modalities, `(mi, mm)` = current
    `(in, mid)` modalities, `mg` = current gap modality. -/
def substModInv (zFree : Bool) (mi0 mm0 mi mm mg : Modality) : Bool :=
  Upper.le mi.upper mi0.upper &&
  Upper.le mm.upper mm0.upper &&
  (!(mm0.lower == .l0 && mm0.upper != .uomega) || mm.lower == .l0) &&
  (mg.upper != .uomega || mm0.upper == mi0.upper) &&
  if !zFree && Modality.le mi0 mm0 then
    Modality.le mi mm
  else
    (mi0.lower != .l0 || mi.lower == .l0) &&
    if mg == Modality.zero then
      Modality.le mi mm
    else if Modality.le mi0 mm0 then
      if mg.upper == .u0 then
        Modality.le mi mm
      else
        Modality.le mi mm &&
        (mi0.upper != .uomega || mi.upper == .uomega) &&
        (!(mi0 == ⟨.l0, .u1⟩ && mm0 == ⟨.l0, .u0⟩) || mi == ⟨.l0, .u1⟩)
    else if mi0 == ⟨.l1, .u1⟩ then
      mm0 == ⟨.l0, .u0⟩ && mm == ⟨.l0, .u0⟩ && mi == ⟨.l1, .u1⟩ && mg.lower == .l1
    else if mi0 == ⟨.l1, .uomega⟩ then
      if mm.lower == .l0 && mg.lower == .l0 then
        mi == ⟨.l0, .uomega⟩
      else
        mi == ⟨.l0, .uomega⟩ || mi == ⟨.l1, .uomega⟩
    else
      false

/-- Exact `Val`-reachable relation on modalities `(a, b)`. -/
def valReachMod (zFree : Bool) (a b : Modality) : Bool :=
  (!zFree || (a.upper != .u0 && (a.upper != .u1 || b == ⟨.l0, .u0⟩))) &&
  (Modality.le a b ||
   (a == ⟨.l1, .u1⟩ && b == ⟨.l0, .u0⟩) ||
   (a == ⟨.l1, .uomega⟩ && b.lower == .l0))

/-- Explicit join witness for two branch input modalities at the same `(mm, mg)`. -/
def substJoinWit (a b mm : Modality) : Modality :=
  if Modality.le a b then b else if Modality.le b a then a else mm

/-- Explicit `(bBodyIn, bOut)` modality witness for `vLam` on outer slot `z`. -/
def substLamPick (zFree : Bool) (mi0 mm0 mi _mm _mg mC bBIm bOm bBIg bOg : Modality) :
    Modality × Modality :=
  let wfOk := fun bBIi : Modality =>
    !(bBIi != Modality.zero && bBIm == Modality.zero) || (zFree || !Modality.le mi0 mm0)
  let okPair := fun bBIi bOi =>
    wfOk bBIi && substModInv zFree mi0 mm0 bBIi bBIm bBIg && substModInv zFree mi0 mm0 bOi bOm bOg
  if okPair Modality.zero mi then
    (Modality.zero, mi)
  else if mC.upper != .u0 && mi.upper == .uomega && okPair ⟨.l0, .uomega⟩ mi then
    (⟨.l0, .uomega⟩, mi)
  else
    (closureArmIn mC mi, closureArmOut mC mi)

private theorem substModInv_upper_mono_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !substModInv zf mi0 mm0 mi mm mg || Upper.le mm.upper mi.upper) = true := by
  decide

theorem substModInv_upper_mono {zf : Bool} {mi0 mm0 mi mm mg : Modality}
    (h : substModInv zf mi0 mm0 mi mm mg = true) :
    Upper.le mm.upper mi.upper = true := by
  have h1 := List.all_eq_true.mp substModInv_upper_mono_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mi
  have h5 := forall_mod h4 mm
  have h6 := forall_mod h5 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | heq
  · exact absurd h (by rw [hc]; exact Bool.false_ne_true)
  · exact heq

private theorem substModInv_init_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mg0 =>
        !(valReachMod zf mi0 mm0 && (mg0.upper != .u0) &&
          (mg0.lower != .l0 || mi0.lower == mm0.lower) &&
          (mg0.upper != .uomega || mm0.upper == mi0.upper)) ||
        substModInv zf mi0 mm0 mi0 mm0 mg0) = true := by
  decide

theorem substModInv_init {zf : Bool} {mi0 mm0 mg0 : Modality}
    (hr : valReachMod zf mi0 mm0 = true)
    (hne : mg0.upper ≠ .u0)
    (hl : mg0.lower = .l0 → mi0.lower = mm0.lower)
    (hu : mg0.upper = .uomega → mm0.upper = mi0.upper) :
    substModInv zf mi0 mm0 mi0 mm0 mg0 = true := by
  have h1 := List.all_eq_true.mp substModInv_init_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mg0
  have hpre : (valReachMod zf mi0 mm0 && (mg0.upper != .u0) &&
      (mg0.lower != .l0 || mi0.lower == mm0.lower) &&
      (mg0.upper != .uomega || mm0.upper == mi0.upper)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨hr, ?_⟩, ?_⟩, ?_⟩
    · cases hmu : mg0.upper
      · exact absurd hmu hne
      · rfl
      · rfl
    · cases hml : mg0.lower
      · right; rw [hl hml]; cases mm0.lower <;> rfl
      · left; rfl
    · cases hmu : mg0.upper
      · left; rfl
      · left; rfl
      · right; rw [hu hmu]; cases mi0.upper <;> rfl
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h4
  rcases h4 with hc | heq
  · exact absurd hpre (by rw [hc]; exact Bool.false_ne_true)
  · exact heq

private theorem substModInv_discharged_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !(substModInv zf mi0 mm0 mi mm mg && (mg.lower == .l0)) || Modality.le mi mm) = true := by
  decide

theorem substModInv_discharged {zf : Bool} {mi0 mm0 mi mm mg : Modality}
    (h : substModInv zf mi0 mm0 mi mm mg = true) (hd : mg.lower = .l0) :
    Modality.le mi mm = true := by
  have h1 := List.all_eq_true.mp substModInv_discharged_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mi
  have h5 := forall_mod h4 mm
  have h6 := forall_mod h5 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | heq
  · have hd' : (mg.lower == .l0) = true := by rw [hd]; rfl
    rw [h, hd'] at hc
    cases hc
  · exact heq

private theorem substModInv_use_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !substModInv zf mi0 mm0 mi mm mg ||
        match Modality.use mm with
        | none => true
        | some mm' =>
            match Modality.use mi with
            | none => false
            | some mi' => substModInv zf mi0 mm0 mi' mm' mg) = true := by
  decide

theorem substModInv_use {zf : Bool} {mi0 mm0 mi mm mg mm' : Modality}
    (h : substModInv zf mi0 mm0 mi mm mg = true) (hu : Modality.use mm = some mm') :
    ∃ mi', Modality.use mi = some mi' ∧ substModInv zf mi0 mm0 mi' mm' mg = true := by
  have h1 := List.all_eq_true.mp substModInv_use_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mi
  have h5 := forall_mod h4 mm
  have h6 := forall_mod h5 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | hm
  · exact absurd h (by rw [hc]; exact Bool.false_ne_true)
  · rw [hu] at hm
    dsimp only at hm
    cases hi : Modality.use mi with
    | none => rw [hi] at hm; exact absurd hm Bool.false_ne_true
    | some mi' => rw [hi] at hm; exact ⟨mi', rfl, hm⟩

private theorem substModInv_tSub_check_l0_false (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      allMods.all fun mm2 => allMods.all fun mg2 =>
        !(substModInv false ⟨.l0, ui⟩ mm0 mi mm mg && Modality.le mm mm2 && Modality.le mg mg2) ||
          substModInv false ⟨.l0, ui⟩ mm0 mi mm2 mg2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substModInv_tSub_check_l1_false (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      allMods.all fun mm2 => allMods.all fun mg2 =>
        !(substModInv false ⟨.l1, ui⟩ mm0 mi mm mg && Modality.le mm mm2 && Modality.le mg mg2) ||
          substModInv false ⟨.l1, ui⟩ mm0 mi mm2 mg2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substModInv_tSub_check_l0_true (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      allMods.all fun mm2 => allMods.all fun mg2 =>
        !(substModInv true ⟨.l0, ui⟩ mm0 mi mm mg && Modality.le mm mm2 && Modality.le mg mg2) ||
          substModInv true ⟨.l0, ui⟩ mm0 mi mm2 mg2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substModInv_tSub_check_l1_true (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      allMods.all fun mm2 => allMods.all fun mg2 =>
        !(substModInv true ⟨.l1, ui⟩ mm0 mi mm mg && Modality.le mm mm2 && Modality.le mg mg2) ||
          substModInv true ⟨.l1, ui⟩ mm0 mi mm2 mg2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substModInv_tSub_check (zf : Bool) (mi0 mm0 : Modality) :
    (allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      allMods.all fun mm2 => allMods.all fun mg2 =>
        !(substModInv zf mi0 mm0 mi mm mg && Modality.le mm mm2 && Modality.le mg mg2) ||
          substModInv zf mi0 mm0 mi mm2 mg2) = true := by
  obtain ⟨li, ui⟩ := mi0
  cases zf <;> cases li
  · exact substModInv_tSub_check_l0_false ui mm0
  · exact substModInv_tSub_check_l1_false ui mm0
  · exact substModInv_tSub_check_l0_true ui mm0
  · exact substModInv_tSub_check_l1_true ui mm0

theorem substModInv_tSub {zf : Bool} {mi0 mm0 mi mm mg mm2 mg2 : Modality}
    (h : substModInv zf mi0 mm0 mi mm mg = true)
    (hleM : Modality.le mm mm2 = true) (hleG : Modality.le mg mg2 = true) :
    substModInv zf mi0 mm0 mi mm2 mg2 = true := by
  have h1 := substModInv_tSub_check zf mi0 mm0
  have h2 := forall_mod h1 mi
  have h3 := forall_mod h2 mm
  have h4 := forall_mod h3 mg
  have h5 := forall_mod h4 mm2
  have h6 := forall_mod h5 mg2
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | heq
  · rw [h, hleM, hleG] at hc; cases hc
  · exact heq

private theorem substModInv_join_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mm => allMods.all fun mg =>
        allMods.all fun a => allMods.all fun b =>
          !(substModInv zf mi0 mm0 a mm mg && substModInv zf mi0 mm0 b mm mg) ||
            (Modality.le a (substJoinWit a b mm) &&
             Modality.le b (substJoinWit a b mm) &&
             substModInv zf mi0 mm0 (substJoinWit a b mm) mm mg)) = true := by
  decide

theorem substModInv_join {zf : Bool} {mi0 mm0 a b mm mg : Modality}
    (ha : substModInv zf mi0 mm0 a mm mg = true)
    (hb : substModInv zf mi0 mm0 b mm mg = true) :
    Modality.le a (substJoinWit a b mm) = true ∧
    Modality.le b (substJoinWit a b mm) = true ∧
    substModInv zf mi0 mm0 (substJoinWit a b mm) mm mg = true := by
  have h1 := List.all_eq_true.mp substModInv_join_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mm
  have h5 := forall_mod h4 mg
  have h6 := forall_mod h5 a
  have h7 := forall_mod h6 b
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h7
  rcases h7 with hc | hrest
  · rw [ha, hb] at hc; cases hc
  · simp only [Bool.and_eq_true] at hrest
    exact ⟨hrest.1.1, hrest.1.2, hrest.2⟩

private theorem substModInv_gap_use_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !(substModInv zf mi0 mm0 mi mm mg && valReachMod zf mi0 mm0) ||
        match Modality.use mg with
        | none => true
        | some mg' =>
            let mi_out :=
              if !zf && Modality.le mi0 mm0 then mi
              else if mi == ⟨.l0, .uomega⟩ then ⟨.l0, .uomega⟩
              else mm0
            substModInv zf mi0 mm0 mi_out mm mg') = true := by
  decide

theorem substModInv_gap_use {zf : Bool} {mi0 mm0 mi mm mg mg' : Modality}
    (h : substModInv zf mi0 mm0 mi mm mg = true) (hr : valReachMod zf mi0 mm0 = true)
    (hu : Modality.use mg = some mg') :
    substModInv zf mi0 mm0
      (if !zf && Modality.le mi0 mm0 then mi
       else if mi == ⟨.l0, .uomega⟩ then ⟨.l0, .uomega⟩
       else mm0)
      mm mg' = true := by
  have h1 := List.all_eq_true.mp substModInv_gap_use_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mi
  have h5 := forall_mod h4 mm
  have h6 := forall_mod h5 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | hm
  · rw [h, hr] at hc; cases hc
  · rw [hu] at hm; exact hm

private theorem substModInv_free_compat_check :
    (allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !(substModInv true mi0 mm0 mi mm mg && valReachMod true mi0 mm0 && (mg.upper != .u0)) ||
        (mi == mi0 || (mi0 == ⟨.l1, .uomega⟩ && mi == ⟨.l0, .uomega⟩))) = true := by
  decide

theorem substModInv_free_compat {mi0 mm0 mi mm mg : Modality}
    (h : substModInv true mi0 mm0 mi mm mg = true) (hr : valReachMod true mi0 mm0 = true)
    (hne : mg.upper ≠ .u0) :
    mi = mi0 ∨ (mi0 = ⟨.l1, .uomega⟩ ∧ mi = ⟨.l0, .uomega⟩) := by
  have h1 := forall_mod substModInv_free_compat_check mi0
  have h2 := forall_mod h1 mm0
  have h3 := forall_mod h2 mi
  have h4 := forall_mod h3 mm
  have h5 := forall_mod h4 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h5
  rcases h5 with hc | hok
  · have hne' : (mg.upper != .u0) = true := by
      cases hmu : mg.upper <;> simp [hmu] at hne <;> rfl
    rw [h, hr, hne'] at hc
    cases hc
  · simp only [Bool.and_eq_true] at hok
    rcases hok with hok | hok
    · left
      revert hok
      cases mi with | mk li ui =>
      cases mi0 with | mk li0 ui0 =>
      cases li <;> cases ui <;> cases li0 <;> cases ui0 <;> decide
    · right
      refine ⟨?_, ?_⟩
      · have h_ : (mi0 == ⟨.l1, .uomega⟩) = true := hok.1
        revert h_
        cases mi0 with | mk li0 ui0 =>
        cases li0 <;> cases ui0 <;> decide
      · have h_ : (mi == ⟨.l0, .uomega⟩) = true := hok.2
        revert h_
        cases mi with | mk li ui =>
        cases li <;> cases ui <;> decide

private theorem substModInv_input_compat_check :
    ([false, true].all fun zf =>
      allMods.all fun mi0 => allMods.all fun mm0 => allMods.all fun mi =>
      allMods.all fun mm => allMods.all fun mg =>
        !((zf || !Modality.le mi0 mm0) && (mg.upper != .u0) &&
          valReachMod zf mi0 mm0 && substModInv zf mi0 mm0 mi mm mg) ||
        ((if mi == ⟨.l0, .uomega⟩ then ⟨.l0, .uomega⟩ else mi0) == mi)) = true := by
  decide

theorem substModInv_input_compat {zf : Bool} {mi0 mm0 mi mm mg : Modality}
    (hused : (zf || !Modality.le mi0 mm0) = true)
    (hne : mg.upper ≠ .u0)
    (hr : valReachMod zf mi0 mm0 = true)
    (h : substModInv zf mi0 mm0 mi mm mg = true) :
    (if mi == ⟨.l0, .uomega⟩ then ⟨.l0, .uomega⟩ else mi0) = mi := by
  have h1 := List.all_eq_true.mp substModInv_input_compat_check zf (by cases zf <;> simp)
  have h2 := forall_mod h1 mi0
  have h3 := forall_mod h2 mm0
  have h4 := forall_mod h3 mi
  have h5 := forall_mod h4 mm
  have h6 := forall_mod h5 mg
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h6
  rcases h6 with hc | heq
  · have hne' : (mg.upper != .u0) = true := by
      cases hmu : mg.upper <;> simp [hmu] at hne <;> rfl
    rw [hused, hne', hr, h] at hc
    cases hc
  · have hmbeq : ∀ a b : Modality, (a == b) = true → a = b := by
      rintro ⟨la, ua⟩ ⟨lb, ub⟩ h
      cases la <;> cases ua <;> cases lb <;> cases ub <;> first | rfl | exact absurd h (by decide)
    exact hmbeq _ _ heq

/-- Computable `ClosureEntry` compatibility check on modality tuples for `substLamPick`. -/
def clEntryModOk (mC bIn bBodyIn bOut : Modality) : Bool :=
  (bBodyIn == Modality.zero && bOut == bIn) ||
  (mC.upper != .u0 &&
   match mC.upper, mC.lower, bIn with
   | .uomega, .l0, ⟨l, .uomega⟩ =>
       bBodyIn == ⟨.l0, .uomega⟩ && bOut == ⟨l, .uomega⟩
   | .uomega, .l1, ⟨l, .uomega⟩ =>
       (bBodyIn == ⟨l, .uomega⟩ && bOut == ⟨.l0, .uomega⟩) ||
       (bBodyIn == ⟨.l0, .uomega⟩ && bOut == ⟨l, .uomega⟩)
   | .u1, .l0, ⟨.l0, .u1⟩ =>
       bBodyIn == ⟨.l0, .u1⟩ && bOut == ⟨.l0, .u0⟩
   | .u1, .l0, ⟨l, .uomega⟩ =>
       bBodyIn == ⟨.l0, .uomega⟩ && bOut == ⟨l, .uomega⟩
   | .u1, .l1, ⟨_, .u1⟩ =>
       bBodyIn == bIn && bOut == ⟨.l0, .u0⟩
   | .u1, .l1, ⟨l, .uomega⟩ =>
       (bBodyIn == bIn && bOut == ⟨.l0, .uomega⟩) ||
       (bBodyIn == ⟨.l0, .uomega⟩ && bOut == ⟨l, .uomega⟩)
   | _, _, _ => false)

theorem closureEntry_to_modOk {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (h : ClosureEntry r mC bIn bBodyIn bBodyOut bOut) :
    clEntryModOk mC bIn.mod bBodyIn.mod bOut.mod = true := by
  obtain ⟨-, -, -, -, -, -, -, hcase⟩ := h
  rcases hcase with ⟨hb, ho⟩ | ⟨_, hmu, hm⟩
  · have hb' : (bBodyIn.mod == Modality.zero) = true := by rw [hb]; rfl
    have ho' : (bOut.mod == bIn.mod) = true := by
      rw [ho]
      cases bIn.mod with | mk li ui => cases li <;> cases ui <;> rfl
    simp [clEntryModOk, hb', ho']
  · simp only [clEntryModOk, Bool.or_eq_true, Bool.and_eq_true]
    right
    refine ⟨by cases hmuc : mC.upper <;> simp [hmuc] at hmu <;> rfl, ?_⟩
    cases hmC : mC with
    | mk ml mu =>
      cases hbi : bIn.mod with
      | mk li ui =>
        rw [hmC, hbi] at hm
        dsimp only at hm
        cases mu <;> cases ml <;> cases li <;> cases ui <;>
          first
          | exact absurd hm False.elim
          | (rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (rw [h1, h2]; decide))
          | (rw [hm.1, hm.2]; decide)

theorem closureEntry_of_modOk {tv d : Nat} {r : Reg d} {mC : Modality}
    {bIn bBodyIn bBodyOut bOut : CtxEntry tv d}
    (hbty : bBodyIn.ty = bIn.ty) (hBOty : bBodyOut.ty = bIn.ty) (hoty : bOut.ty = bIn.ty)
    (hblo : bBodyIn.loans = bIn.loans) (hBOlo : bBodyOut.loans = bIn.loans)
    (holo : bOut.loans = bIn.loans) (hBOdis : bBodyOut.mod.discharged = true)
    (hwf : bBodyIn.mod ≠ Modality.zero → bIn.ty.wfAt r = true)
    (hok : clEntryModOk mC bIn.mod bBodyIn.mod bOut.mod = true) :
    ClosureEntry r mC bIn bBodyIn bBodyOut bOut := by
  refine ⟨hbty, hBOty, hoty, hblo, hBOlo, holo, hBOdis, ?_⟩
  by_cases hzero : bBodyIn.mod = Modality.zero
  · have hm : bBodyIn.mod = Modality.zero ∧ bOut.mod = bIn.mod := by
      revert hzero hok
      obtain ⟨ml, mu⟩ := mC
      obtain ⟨li, ui⟩ := bIn.mod
      obtain ⟨lbi, ubi⟩ := bBodyIn.mod
      obtain ⟨lo, uo⟩ := bOut.mod
      cases ml <;> cases mu <;> cases li <;> cases ui <;> cases lbi <;> cases ubi <;>
        cases lo <;> cases uo <;> decide
    exact Or.inl hm
  · have hwf' := hwf hzero
    refine Or.inr ⟨hwf', ?_⟩
    revert hzero hok
    obtain ⟨ml, mu⟩ := mC
    obtain ⟨li, ui⟩ := bIn.mod
    obtain ⟨lbi, ubi⟩ := bBodyIn.mod
    obtain ⟨lo, uo⟩ := bOut.mod
    cases ml <;> cases mu <;> cases li <;> cases ui <;> cases lbi <;> cases ubi <;>
      cases lo <;> cases uo <;> decide

def clEntryPairs (mC bIn : Modality) : List (Modality × Modality) :=
  let base := [(Modality.zero, bIn)]
  let rest :=
    if mC.upper == .u0 then []
    else match mC.upper, mC.lower, bIn with
      | .uomega, .l0, ⟨l, .uomega⟩ => [(⟨.l0, .uomega⟩, ⟨l, .uomega⟩)]
      | .uomega, .l1, ⟨l, .uomega⟩ => [(⟨l, .uomega⟩, ⟨.l0, .uomega⟩), (⟨.l0, .uomega⟩, ⟨l, .uomega⟩)]
      | .u1, .l0, ⟨.l0, .u1⟩ => [(⟨.l0, .u1⟩, ⟨.l0, .u0⟩)]
      | .u1, .l0, ⟨l, .uomega⟩ => [(⟨.l0, .uomega⟩, ⟨l, .uomega⟩)]
      | .u1, .l1, ⟨_, .u1⟩ => [(bIn, ⟨.l0, .u0⟩)]
      | .u1, .l1, ⟨l, .uomega⟩ => [(bIn, ⟨.l0, .uomega⟩), (⟨.l0, .uomega⟩, ⟨l, .uomega⟩)]
      | _, _, _ => []
  base ++ rest

private def pairInList (p : Modality × Modality) (l : List (Modality × Modality)) : Bool :=
  l.any (fun q => p.1 == q.1 && p.2 == q.2)

private theorem modality_beq_eq (a b : Modality) (h : (a == b) = true) : a = b := by
  obtain ⟨la, ua⟩ := a
  obtain ⟨lb, ub⟩ := b
  revert h
  cases la <;> cases ua <;> cases lb <;> cases ub <;> decide

private theorem pairInList_mem {p : Modality × Modality} {l : List (Modality × Modality)}
    (h : pairInList p l = true) : p ∈ l := by
  simp only [pairInList, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨q, hmem, h1, h2⟩
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have h1' : p1 = q1 := modality_beq_eq p1 q1 h1
  have h2' : p2 = q2 := modality_beq_eq p2 q2 h2
  subst h1'; subst h2'; exact hmem

private theorem clEntryPairs_complete_check :
    (allMods.all fun mC => allMods.all fun bIn =>
      allMods.all fun bBI => allMods.all fun bO =>
        !clEntryModOk mC bIn bBI bO || pairInList (bBI, bO) (clEntryPairs mC bIn)) = true := by
  decide

private theorem clEntryPairs_complete {mC bIn bBI bO : Modality}
    (h : clEntryModOk mC bIn bBI bO = true) :
    (bBI, bO) ∈ clEntryPairs mC bIn := by
  have h1 := forall_mod clEntryPairs_complete_check mC
  have h2 := forall_mod h1 bIn
  have h3 := forall_mod h2 bBI
  have h4 := forall_mod h3 bO
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h4
  rcases h4 with hc | hmem
  · rw [h] at hc; cases hc
  · exact pairInList_mem hmem

private theorem substLamPick_ok_check_l0_false (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv false ⟨.l0, ui⟩ mm0 mi mm mg ||
        let p := substLamPick false ⟨.l0, ui⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv false ⟨.l0, ui⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv false ⟨.l0, ui⟩ mm0 p.2 pM.2 pG.2 &&
        (!(p.1 != Modality.zero && pM.1 == Modality.zero) || !Modality.le ⟨.l0, ui⟩ mm0)) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substLamPick_ok_check_l1_false (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv false ⟨.l1, ui⟩ mm0 mi mm mg ||
        let p := substLamPick false ⟨.l1, ui⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv false ⟨.l1, ui⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv false ⟨.l1, ui⟩ mm0 p.2 pM.2 pG.2 &&
        (!(p.1 != Modality.zero && pM.1 == Modality.zero) || !Modality.le ⟨.l1, ui⟩ mm0)) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases ui <;> cases lm <;> cases um <;> decide

private theorem substLamPick_ok_check_l0_true_l0 (ui : Upper) (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l0, ui⟩ ⟨.l0, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l0, ui⟩ ⟨.l0, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l0, ui⟩ ⟨.l0, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l0, ui⟩ ⟨.l0, um⟩ p.2 pM.2 pG.2) = true := by
  cases ui <;> cases um <;> decide

private theorem substLamPick_ok_check_l0_true_l1 (ui : Upper) (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l0, ui⟩ ⟨.l1, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l0, ui⟩ ⟨.l1, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l0, ui⟩ ⟨.l1, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l0, ui⟩ ⟨.l1, um⟩ p.2 pM.2 pG.2) = true := by
  cases ui <;> cases um <;> decide

private theorem substLamPick_ok_check_l1_true_l0 (ui : Upper) (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, ui⟩ ⟨.l0, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, ui⟩ ⟨.l0, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, ui⟩ ⟨.l0, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, ui⟩ ⟨.l0, um⟩ p.2 pM.2 pG.2) = true := by
  cases ui <;> cases um <;> decide

private theorem substLamPick_ok_check_l1_true_l1_u0 (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .u0⟩ ⟨.l1, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .u0⟩ ⟨.l1, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .u0⟩ ⟨.l1, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .u0⟩ ⟨.l1, um⟩ p.2 pM.2 pG.2) = true := by
  cases um <;> decide

private theorem substLamPick_ok_check_l1_true_l1_u1 (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .u1⟩ ⟨.l1, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .u1⟩ ⟨.l1, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .u1⟩ ⟨.l1, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .u1⟩ ⟨.l1, um⟩ p.2 pM.2 pG.2) = true := by
  cases um <;> decide

private theorem substLamPick_ok_check_l1_true_l1_uomega_u0 :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u0⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .uomega⟩ ⟨.l1, .u0⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u0⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u0⟩ p.2 pM.2 pG.2) = true := by
  decide

private theorem substLamPick_ok_check_l1_true_l1_uomega_u1 :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u1⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .uomega⟩ ⟨.l1, .u1⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u1⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .u1⟩ p.2 pM.2 pG.2) = true := by
  decide

private theorem substLamPick_ok_check_l1_true_l1_uomega_uomega :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .uomega⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .uomega⟩ ⟨.l1, .uomega⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .uomega⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, .uomega⟩ p.2 pM.2 pG.2) = true := by
  decide

private theorem substLamPick_ok_check_l1_true_l1_uomega (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, .uomega⟩ ⟨.l1, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, .uomega⟩ ⟨.l1, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, .uomega⟩ ⟨.l1, um⟩ p.2 pM.2 pG.2) = true := by
  cases um
  · exact substLamPick_ok_check_l1_true_l1_uomega_u0
  · exact substLamPick_ok_check_l1_true_l1_uomega_u1
  · exact substLamPick_ok_check_l1_true_l1_uomega_uomega

private theorem substLamPick_ok_check_l1_true_l1 (ui : Upper) (um : Upper) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, ui⟩ ⟨.l1, um⟩ mi mm mg ||
        let p := substLamPick true ⟨.l1, ui⟩ ⟨.l1, um⟩ mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, ui⟩ ⟨.l1, um⟩ p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, ui⟩ ⟨.l1, um⟩ p.2 pM.2 pG.2) = true := by
  cases ui
  · exact substLamPick_ok_check_l1_true_l1_u0 um
  · exact substLamPick_ok_check_l1_true_l1_u1 um
  · exact substLamPick_ok_check_l1_true_l1_uomega um

private theorem substLamPick_ok_check_l0_true (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l0, ui⟩ mm0 mi mm mg ||
        let p := substLamPick true ⟨.l0, ui⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l0, ui⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv true ⟨.l0, ui⟩ mm0 p.2 pM.2 pG.2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases lm
  · exact substLamPick_ok_check_l0_true_l0 ui um
  · exact substLamPick_ok_check_l0_true_l1 ui um

private theorem substLamPick_ok_check_l1_true (ui : Upper) (mm0 : Modality) :
    (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨.l1, ui⟩ mm0 mi mm mg ||
        let p := substLamPick true ⟨.l1, ui⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨.l1, ui⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv true ⟨.l1, ui⟩ mm0 p.2 pM.2 pG.2) = true := by
  obtain ⟨lm, um⟩ := mm0
  cases lm
  · exact substLamPick_ok_check_l1_true_l0 ui um
  · exact substLamPick_ok_check_l1_true_l1 ui um

private theorem substModInv_vLam_false_case {li0 : Lower} {ui0 : Upper}
    {mm0 mi mm mg mC bBIm bOm bBIg bOg : Modality}
    (h1 : (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv false ⟨li0, ui0⟩ mm0 mi mm mg ||
        let p := substLamPick false ⟨li0, ui0⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv false ⟨li0, ui0⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv false ⟨li0, ui0⟩ mm0 p.2 pM.2 pG.2 &&
        (!(p.1 != Modality.zero && pM.1 == Modality.zero) || !Modality.le ⟨li0, ui0⟩ mm0)) = true)
    (hinv : substModInv false ⟨li0, ui0⟩ mm0 mi mm mg = true)
    (hm : clEntryModOk mC mm bBIm bOm = true)
    (hg : clEntryModOk mC mg bBIg bOg = true) :
    let p := substLamPick false ⟨li0, ui0⟩ mm0 mi mm mg mC bBIm bOm bBIg bOg
    clEntryModOk mC mi p.1 p.2 = true ∧
    substModInv false ⟨li0, ui0⟩ mm0 p.1 bBIm bBIg = true ∧
    substModInv false ⟨li0, ui0⟩ mm0 p.2 bOm bOg = true ∧
    (p.1 ≠ Modality.zero → bBIm = Modality.zero → false = true ∨ Modality.le ⟨li0, ui0⟩ mm0 = false) := by
  have h2 := forall_mod h1 mC
  have h3 := forall_mod h2 mi
  have h4 := forall_mod h3 mm
  have h5 := forall_mod h4 mg
  have h6 := List.all_eq_true.mp h5 (bBIm, bOm) (clEntryPairs_complete hm)
  have h7 := List.all_eq_true.mp h6 (bBIg, bOg) (clEntryPairs_complete hg)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h7
  rcases h7 with hc | hrest
  · rw [hinv] at hc; cases hc
  · simp only [Bool.and_eq_true] at hrest
    refine ⟨hrest.1.1.1, hrest.1.1.2, hrest.1.2, fun hnz hbz => ?_⟩
    subst hbz
    cases hle : Modality.le ⟨li0, ui0⟩ mm0
    · exact Or.inr rfl
    · exfalso
      have h4' := hrest.2
      rw [hle] at h4'
      cases hp : (substLamPick false ⟨li0, ui0⟩ mm0 mi mm mg mC Modality.zero bOm bBIg bOg).1 with
      | mk l u =>
          rw [hp] at hnz h4'
          cases l <;> cases u <;> simp [Modality.zero] at hnz h4' <;>
            first | exact hnz | exact absurd h4' (by decide)

private theorem substModInv_vLam_true_case {li0 : Lower} {ui0 : Upper}
    {mm0 mi mm mg mC bBIm bOm bBIg bOg : Modality}
    (h1 : (allMods.all fun mC => allMods.all fun mi => allMods.all fun mm => allMods.all fun mg =>
      (clEntryPairs mC mm).all fun pM =>
      (clEntryPairs mC mg).all fun pG =>
        !substModInv true ⟨li0, ui0⟩ mm0 mi mm mg ||
        let p := substLamPick true ⟨li0, ui0⟩ mm0 mi mm mg mC pM.1 pM.2 pG.1 pG.2
        clEntryModOk mC mi p.1 p.2 &&
        substModInv true ⟨li0, ui0⟩ mm0 p.1 pM.1 pG.1 &&
        substModInv true ⟨li0, ui0⟩ mm0 p.2 pM.2 pG.2) = true)
    (hinv : substModInv true ⟨li0, ui0⟩ mm0 mi mm mg = true)
    (hm : clEntryModOk mC mm bBIm bOm = true)
    (hg : clEntryModOk mC mg bBIg bOg = true) :
    let p := substLamPick true ⟨li0, ui0⟩ mm0 mi mm mg mC bBIm bOm bBIg bOg
    clEntryModOk mC mi p.1 p.2 = true ∧
    substModInv true ⟨li0, ui0⟩ mm0 p.1 bBIm bBIg = true ∧
    substModInv true ⟨li0, ui0⟩ mm0 p.2 bOm bOg = true ∧
    (p.1 ≠ Modality.zero → bBIm = Modality.zero → true = true ∨ Modality.le ⟨li0, ui0⟩ mm0 = false) := by
  have h2 := forall_mod h1 mC
  have h3 := forall_mod h2 mi
  have h4 := forall_mod h3 mm
  have h5 := forall_mod h4 mg
  have h6 := List.all_eq_true.mp h5 (bBIm, bOm) (clEntryPairs_complete hm)
  have h7 := List.all_eq_true.mp h6 (bBIg, bOg) (clEntryPairs_complete hg)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h7
  rcases h7 with hc | hrest
  · rw [hinv] at hc; cases hc
  · simp only [Bool.and_eq_true] at hrest
    exact ⟨hrest.1.1, hrest.1.2, hrest.2, fun _ _ => Or.inl rfl⟩

theorem substModInv_vLam {zf : Bool} {mi0 mm0 mi mm mg mC bBIm bOm bBIg bOg : Modality}
    (hinv : substModInv zf mi0 mm0 mi mm mg = true)
    (hm : clEntryModOk mC mm bBIm bOm = true)
    (hg : clEntryModOk mC mg bBIg bOg = true) :
    let p := substLamPick zf mi0 mm0 mi mm mg mC bBIm bOm bBIg bOg
    clEntryModOk mC mi p.1 p.2 = true ∧
    substModInv zf mi0 mm0 p.1 bBIm bBIg = true ∧
    substModInv zf mi0 mm0 p.2 bOm bOg = true ∧
    (p.1 ≠ Modality.zero → bBIm = Modality.zero → zf = true ∨ Modality.le mi0 mm0 = false) := by
  cases hmi0 : mi0 with | mk li0 ui0 =>
  subst hmi0
  cases zf <;> cases li0
  · exact substModInv_vLam_false_case (substLamPick_ok_check_l0_false ui0 mm0) hinv hm hg
  · exact substModInv_vLam_false_case (substLamPick_ok_check_l1_false ui0 mm0) hinv hm hg
  · exact substModInv_vLam_true_case (substLamPick_ok_check_l0_true ui0 mm0) hinv hm hg
  · exact substModInv_vLam_true_case (substLamPick_ok_check_l1_true ui0 mm0) hinv hm hg

private theorem clEntryModOk_zero_in_check :
    (allMods.all fun mC => allMods.all fun bIn => allMods.all fun bO =>
      !clEntryModOk mC bIn Modality.zero bO || (bO == bIn)) = true := by
  decide

private theorem clEntryModOk_zero_out {mC bIn bO : Modality}
    (h : clEntryModOk mC bIn Modality.zero bO = true) : bO = bIn := by
  have h1 := forall_mod clEntryModOk_zero_in_check mC
  have h2 := forall_mod h1 bIn
  have h3 := forall_mod h2 bO
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
  rcases h3 with hc | heq
  · rw [h] at hc; cases hc
  · have hmbeq : ∀ a b : Modality, (a == b) = true → a = b := by
      rintro ⟨la, ua⟩ ⟨lb, ub⟩ h
      cases la <;> cases ua <;> cases lb <;> cases ub <;> first | rfl | exact absurd h (by decide)
    exact hmbeq _ _ heq

private theorem substModInv_zero_refl_check :
    ([false, true].all fun zf => allMods.all fun mi0 => allMods.all fun mm0 =>
      substModInv zf mi0 mm0 Modality.zero Modality.zero Modality.zero) = true := by
  decide

theorem substLamPick_both_zero {zf : Bool} {mi0 mm0 mi mm mg mC bOm bOg : Modality}
    (hinv : substModInv zf mi0 mm0 mi mm mg = true)
    (hm : clEntryModOk mC mm Modality.zero bOm = true)
    (hg : clEntryModOk mC mg Modality.zero bOg = true) :
    (substLamPick zf mi0 mm0 mi mm mg mC Modality.zero bOm Modality.zero bOg).1 = Modality.zero := by
  have hbm := clEntryModOk_zero_out hm
  have hbg := clEntryModOk_zero_out hg
  subst hbm; subst hbg
  have hz := List.all_eq_true.mp substModInv_zero_refl_check zf (by cases zf <;> simp)
  have hz1 := forall_mod hz mi0
  have hz2 := forall_mod hz1 mm0
  simp only [substLamPick]
  have hwf0 : (!(Modality.zero != Modality.zero && Modality.zero == Modality.zero) ||
      (zf || !Modality.le mi0 mm0)) = true := by
    have hneq : (Modality.zero != Modality.zero) = false := rfl
    rw [hneq, Bool.false_and, Bool.not_false, Bool.true_or]
  have hcond : ((!(Modality.zero != Modality.zero && Modality.zero == Modality.zero) ||
        (zf || !Modality.le mi0 mm0)) &&
      substModInv zf mi0 mm0 Modality.zero Modality.zero Modality.zero &&
      substModInv zf mi0 mm0 mi bOm bOg) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨hwf0, hz2⟩, hinv⟩
  rw [hcond]; rfl


/-! ## Pure `Typing` transport lemmas for `v` (arbitrary `TermSort`, even with `tAbsurd`) -/

theorem upper_le_eq_u0 {a b : Upper} (h1 : Upper.le a b = true) (h2 : b = .u0) : a = .u0 := by
  subst h2; cases a <;> simp [Upper.le] at h1 ⊢

theorem upper_le_neq_u0 {a b : Upper} (h1 : Upper.le a b = true) (h2 : a ≠ .u0) : b ≠ .u0 :=
  fun hb => h2 (upper_le_eq_u0 h1 hb)

private theorem ctx_addLoan_get_mod {tv d n : Nat} (Γ : Ctx tv d n) (x : Fin n)
    (l : Loan d) (z : Fin n) :
    ((Ctx.addLoan Γ x l).get z).mod = (Γ.get z).mod := by
  by_cases hxz : x = z
  · subst hxz; rw [ctx_addLoan_get_self]
  · rw [ctx_addLoan_get_ne _ _ hxz]

private theorem canBorrow_upper_ne {d : Nat} {bk : BorrowKind} {m : Modality} {ls : List (Loan d)}
    (h : canBorrow bk m ls = true) : m.upper ≠ .u0 := by
  intro hu
  cases bk <;> simp [canBorrow, hu] at h <;> cases h.1

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr h

private theorem beq_false_of_canBorrow_u0 {tv d n : Nat} {Γ : Ctx tv d n} {x z : Fin n}
    {bk : BorrowKind} (hcan : canBorrow bk (Γ.get x).mod (Γ.get x).loans = true)
    (hz : (Γ.get z).mod.upper = .u0) : (x.val == z.val) = false := by
  by_cases hxz : x.val = z.val
  · have : x = z := Fin.ext hxz
    subst this
    exact absurd hz (canBorrow_upper_ne hcan)
  · exact beq_false_of_ne hxz

private theorem mod_le_upper {m1 m2 : Modality} (h : Modality.le m1 m2 = true) :
    Upper.le m2.upper m1.upper = true := by
  obtain ⟨la, ua⟩ := m1
  obtain ⟨lb, ub⟩ := m2
  cases la <;> cases ua <;> cases lb <;> cases ub <;> simp [Modality.le, Upper.le] at h ⊢

/-- Every well-typed term never raises any variable's `.upper` permission bound (including `tAbsurd`). -/
theorem typing_upper_mono {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out →
      ∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_in.get z).mod.upper = true := by
  intro s d n Γ_in Γ_out t a ht
  induction ht with
  | vVar hl hu =>
      rename_i d0 n0 Γ x m'
      intro z
      by_cases hxz : x = z
      · subst hxz; rw [ctx_setMod_get_self]; exact use_upper_le hu
      · rw [ctx_setMod_get_ne _ _ hxz]; exact upper_le_refl _
  | vUnit => intro _; exact upper_le_refl _
  | vAlgAct _ => intro _; exact upper_le_refl _
  | vAlgPass => intro _; exact upper_le_refl _
  | vPair _ _ ih1 ih2 => intro z; exact upper_le_trans _ _ _ (ih2 z) (ih1 z)
  | vInl _ _ ih => intro z; exact ih z
  | vInr _ _ ih => intro z; exact ih z
  | vRoll _ ih => intro z; exact ih z
  | vLam _ hcl _ _ _ _ _ => intro z; exact closureEntry_out_upper_le (hcl z)
  | tVal _ ih => intro z; exact ih z
  | tFix _ ih => intro z; exact ih z
  | tApp _ _ _ ih1 ih2 => intro z; exact upper_le_trans _ _ _ (ih2 z) (ih1 z)
  | tLet _ _ _ _ _ _ ih1 ih2 =>
      intro z
      simp only [ctx_popLocal_get, entryPop]
      have h2 := ih2 z.succ
      simp only [ctx_get_succ, ctx_shiftR_get] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tSplit _ _ _ _ ih1 ih2 =>
      intro z
      have h2 := ih2 z.succ.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tCase _ _ _ _ _ ih1 ih2 _ =>
      intro z
      have h2 := ih2 z.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tAbsurd _ _ hu ih => intro z; exact upper_le_trans _ _ _ (hu z) (ih z)
  | tBorrowLocal _ _ _ _ _ ih =>
      intro z
      simp only [ctx_popLocal_get, entryPop]
      have h2 := ih z.succ
      simp only [ctx_get_succ, ctx_addLoan_get_mod, ctx_shiftR_get] at h2
      exact h2
  | tBorrowOuter _ _ _ _ ih =>
      intro z
      have h2 := ih z.succ
      simp only [ctx_get_succ, ctx_addLoan_get_mod] at h2
      exact h2
  | tNew _ _ _ _ ih => intro z; exact ih z
  | tGet _ _ _ _ ih => intro z; exact ih z
  | tReplace _ _ _ ih1 ih2 => intro z; exact upper_le_trans _ _ _ (ih2 z) (ih1 z)
  | tReborrow _ _ _ _ _ ih => intro z; exact ih z
  | tReborrowNested _ _ _ _ _ _ _ ih => intro z; exact ih z
  | tToDyn _ ih => intro z; exact ih z
  | tProjRefFst _ ih => intro z; exact ih z
  | tProjRefSnd _ ih => intro z; exact ih z
  | tSplitRef _ _ _ _ ih1 ih2 =>
      intro z
      have h2 := ih2 z.succ.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tCaseRef _ _ _ _ _ ih1 ih2 _ =>
      intro z
      have h2 := ih2 z.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tWithAlgPass _ _ _ _ ih1 ih2 =>
      intro z
      have h2 := ih2 z.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tWithAlgAct _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro z
      simp only [ctx_popLocal_get, entryPop]
      have h2 := ih2 z.succ
      simp only [ctx_get_succ, ctx_shiftR_get] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tUnroll _ _ _ ih1 ih2 =>
      intro z
      have h2 := ih2 z.succ
      simp only [ctx_get_succ] at h2
      exact upper_le_trans _ _ _ h2 (ih1 z)
  | tResume _ _ _ _ _ _ _ ih1 ih2 => intro z; exact upper_le_trans _ _ _ (ih2 z) (ih1 z)
  | tSub _ hle ih => intro z; exact upper_le_trans _ _ _ (mod_le_upper (hle z).2.2) (ih z)

/-- A binding with `.upper = .u0` never appears free in any well-typed term (even with `tAbsurd`). -/
theorem typing_u0_not_free {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out →
      ∀ z : Fin n, (Γ_in.get z).mod.upper = .u0 → hasFreeVar z t = false := by
  intro s d n Γ_in Γ_out t a ht
  induction ht with
  | vVar hl hu =>
      rename_i d0 n0 Γ x m'
      intro z hz
      simp only [hasFreeVar]
      by_cases hxz : x = z
      · subst hxz
        cases hmod : (Γ.get x).mod with
        | mk l u =>
            rw [hmod] at hu hz
            dsimp at hz
            subst hz
            simp [Modality.use] at hu
      · simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => hxz (Fin.ext h)
  | vUnit => intro _ _; rfl
  | vAlgAct _ => intro _ _; rfl
  | vAlgPass => intro _ _; rfl
  | vPair h1 _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨ih1 z hz, ih2 z (upper_le_eq_u0 (typing_upper_mono h1 z) hz)⟩
  | vInl _ _ ih => intro z hz; exact ih z hz
  | vInr _ _ ih => intro z hz; exact ih z hz
  | vRoll _ ih => intro z hz; exact ih z hz
  | vLam _ hcl _ _ _ _ ih =>
      intro z hz
      simp only [hasFreeVar]
      have hz' := upper_le_eq_u0 (closureEntry_bodyIn_upper_le (hcl z)) hz
      exact ih z.succ (by rw [ctx_get_succ]; exact hz')
  | tVal _ ih => intro z hz; exact ih z hz
  | tFix _ ih => intro z hz; exact ih z hz
  | tApp h1 _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨ih1 z hz, ih2 z (upper_le_eq_u0 (typing_upper_mono h1 z) hz)⟩
  | tLet h1 _ _ _ _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      refine ⟨ih1 z hz, ?_⟩
      exact ih2 z.succ (by simp only [ctx_get_succ, ctx_shiftR_get]; exact h1u)
  | tSplit h1 _ _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨ih1 z hz, ih2 z.succ.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tCase h1 _ _ _ _ ih1 ih2 ih3 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨⟨ih1 z hz, ih2 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩,
        ih3 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tAbsurd _ _ _ ih => intro z hz; exact ih z hz
  | tBorrowLocal hcan _ _ _ _ ih =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨beq_false_of_canBorrow_u0 hcan hz,
        ih z.succ (by simp only [ctx_get_succ, ctx_addLoan_get_mod, ctx_shiftR_get]; exact hz)⟩
  | tBorrowOuter _ hcan _ _ ih =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨beq_false_of_canBorrow_u0 hcan hz,
        ih z.succ (by simp only [ctx_get_succ, ctx_addLoan_get_mod]; exact hz)⟩
  | tNew _ _ _ _ ih => intro z hz; exact ih z hz
  | tGet _ _ _ _ ih => intro z hz; exact ih z hz
  | tReplace _ h1 _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨ih1 z hz, ih2 z (upper_le_eq_u0 (typing_upper_mono h1 z) hz)⟩
  | tReborrow _ _ _ _ _ ih => intro z hz; exact ih z hz
  | tReborrowNested _ _ _ _ _ _ _ ih => intro z hz; exact ih z hz
  | tToDyn _ ih => intro z hz; exact ih z hz
  | tProjRefFst _ ih => intro z hz; exact ih z hz
  | tProjRefSnd _ ih => intro z hz; exact ih z hz
  | tSplitRef h1 _ _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨ih1 z hz, ih2 z.succ.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tCaseRef h1 _ _ _ _ ih1 ih2 ih3 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨⟨ih1 z hz, ih2 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩,
        ih3 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tWithAlgPass h1 _ _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨ih1 z hz, ih2 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tWithAlgAct _ h1 _ _ _ _ _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨ih1 z hz, ih2 z.succ (by simp only [ctx_get_succ, ctx_shiftR_get]; exact h1u)⟩
  | tUnroll h1 _ _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      have h1u := upper_le_eq_u0 (typing_upper_mono h1 z) hz
      exact ⟨ih1 z hz, ih2 z.succ (by simp only [ctx_get_succ]; exact h1u)⟩
  | tResume _ _ _ _ _ hvK _ ih1 ih2 =>
      intro z hz
      simp only [hasFreeVar, Bool.or_eq_false_iff]
      exact ⟨ih1 z hz, ih2 z (upper_le_eq_u0 (typing_upper_mono hvK z) hz)⟩
  | tSub _ _ ih => intro z hz; exact ih z hz

private theorem valReachMod_use_true (mi mo : Modality) (hu : Modality.use mi = some mo) :
    valReachMod true mi mo = true := by
  obtain ⟨li, ui⟩ := mi
  obtain ⟨lo, uo⟩ := mo
  revert hu
  cases li <;> cases ui <;> cases lo <;> cases uo <;> decide

private theorem valReachMod_refl (m : Modality) : valReachMod false m m = true := by
  obtain ⟨l, u⟩ := m
  cases l <;> cases u <;> decide

private theorem valReachMod_pair_check :
    ([false, true].all fun zf1 => [false, true].all fun zf2 =>
      allMods.all fun mi => allMods.all fun mm => allMods.all fun mo =>
        !(valReachMod zf1 mi mm && valReachMod zf2 mm mo && !(zf2 && (mm.upper == .u0))) ||
        valReachMod (zf1 || zf2) mi mo) = true := by
  decide

private theorem valReachMod_pair {zf1 zf2 : Bool} {mi mm mo : Modality}
    (h1 : valReachMod zf1 mi mm = true) (h2 : valReachMod zf2 mm mo = true)
    (hne : zf2 = true → mm.upper ≠ .u0) :
    valReachMod (zf1 || zf2) mi mo = true := by
  have h_1 := List.all_eq_true.mp valReachMod_pair_check zf1 (by cases zf1 <;> simp)
  have h_2 := List.all_eq_true.mp h_1 zf2 (by cases zf2 <;> simp)
  have h_3 := forall_mod h_2 mi
  have h_4 := forall_mod h_3 mm
  have h_5 := forall_mod h_4 mo
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h_5
  rcases h_5 with hc | hok
  · have hn : (!(zf2 && (mm.upper == .u0))) = true := by
      cases hzf2 : zf2
      · rfl
      · cases hu : mm.upper
        · exact absurd hu (hne hzf2)
        · rfl
        · rfl
    rw [h1, h2, hn] at hc
    cases hc
  · exact hok

private theorem valReachMod_lam_check :
    ([false, true].all fun zf =>
      allMods.all fun mC => allMods.all fun mi => allMods.all fun bBI => allMods.all fun bO =>
        !(clEntryModOk mC mi bBI bO && !(zf && (bBI.upper == .u0))) ||
        valReachMod zf mi bO) = true := by
  decide

private theorem valReachMod_lam {zf : Bool} {mC mi bBI bO : Modality}
    (hok : clEntryModOk mC mi bBI bO = true) (hne : zf = true → bBI.upper ≠ .u0) :
    valReachMod zf mi bO = true := by
  have h_1 := List.all_eq_true.mp valReachMod_lam_check zf (by cases zf <;> simp)
  have h_2 := forall_mod h_1 mC
  have h_3 := forall_mod h_2 mi
  have h_4 := forall_mod h_3 bBI
  have h_5 := forall_mod h_4 bO
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h_5
  rcases h_5 with hc | hok2
  · have hn : (!(zf && (bBI.upper == .u0))) = true := by
      cases hzf : zf
      · rfl
      · cases hu : bBI.upper
        · exact absurd hu (hne hzf)
        · rfl
        · rfl
    rw [hok, hn] at hc
    cases hc
  · exact hok2

private theorem valReachMod_tSub_check :
    ([false, true].all fun zf =>
      allMods.all fun mi => allMods.all fun mm => allMods.all fun mo =>
        !(valReachMod zf mi mm && Modality.le mm mo) || valReachMod zf mi mo) = true := by
  decide

private theorem valReachMod_tSub {zf : Bool} {mi mm mo : Modality}
    (h1 : valReachMod zf mi mm = true) (h2 : Modality.le mm mo = true) :
    valReachMod zf mi mo = true := by
  have h_1 := List.all_eq_true.mp valReachMod_tSub_check zf (by cases zf <;> simp)
  have h_2 := forall_mod h_1 mi
  have h_3 := forall_mod h_2 mm
  have h_4 := forall_mod h_3 mo
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h_4
  rcases h_4 with hc | hok
  · rw [h1, h2] at hc; cases hc
  · exact hok

private theorem typing_valReach_aux {tv : Nat} {Δ : TyEnv tv}
    {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (hs : s = .val) (ht : Typing Δ Γ_in t a Γ_out) :
    ∀ z : Fin n, valReachMod (hasFreeVar z t) (Γ_in.get z).mod (Γ_out.get z).mod = true :=
  match ht with
  | .vVar (x := x) _ hu => fun z => by
      simp only [hasFreeVar]
      by_cases hxz : x = z
      · subst hxz
        have hb : (x.val == x.val) = true := decide_eq_true rfl
        rw [hb, ctx_setMod_get_self]
        exact valReachMod_use_true _ _ hu
      · have hb : (x.val == z.val) = false := beq_false_of_ne (fun h => hxz (Fin.ext h))
        rw [hb, ctx_setMod_get_ne _ _ hxz]
        exact valReachMod_refl _
  | .vUnit => fun z => by simp only [hasFreeVar]; exact valReachMod_refl _
  | .vAlgAct _ => fun z => by simp only [hasFreeVar]; exact valReachMod_refl _
  | .vAlgPass => fun z => by simp only [hasFreeVar]; exact valReachMod_refl _
  | .vPair h1 h2 => fun z => by
      simp only [hasFreeVar]
      exact valReachMod_pair (typing_valReach_aux rfl h1 z) (typing_valReach_aux rfl h2 z) fun hfree h0 =>
        absurd hfree (by rw [typing_u0_not_free h2 z h0]; exact Bool.false_ne_true)
  | .vInl h1 _ => fun z => typing_valReach_aux (t := _) (a := _) rfl h1 z
  | .vInr h1 _ => fun z => typing_valReach_aux (t := _) (a := _) rfl h1 z
  | .vRoll h1 => fun z => typing_valReach_aux (t := _) (a := _) rfl h1 z
  | .vLam _ hcl hb _ _ _ => fun z => by
      simp only [hasFreeVar]
      exact valReachMod_lam (closureEntry_to_modOk (hcl z)) fun hfree h0 =>
        absurd hfree (by
          rw [typing_u0_not_free hb z.succ (by simp only [ctx_get_succ]; exact h0)]
          exact Bool.false_ne_true)
  | .tSub h1 hle => fun z => valReachMod_tSub (typing_valReach_aux hs h1 z) (hle z).2.2
  | .tVal _ | .tApp _ _ _ | .tLet _ _ _ _ _ _ | .tSplit _ _ _ _ | .tCase _ _ _ _ _
  | .tFix _ | .tAbsurd _ _ _ | .tBorrowLocal _ _ _ _ _ | .tBorrowOuter _ _ _ _
  | .tNew _ _ _ _ | .tGet _ _ _ _ | .tReplace _ _ _ | .tReborrow _ _ _ _ _
  | .tReborrowNested _ _ _ _ _ _ _ | .tToDyn _ | .tProjRefFst _ | .tProjRefSnd _
  | .tSplitRef _ _ _ _ | .tCaseRef _ _ _ _ _ | .tWithAlgPass _ _ _ _
  | .tWithAlgAct _ _ _ _ _ _ _ _ | .tUnroll _ _ _ | .tResume _ _ _ _ _ _ _ => by cases hs

/-- Every `Val` typing satisfies `valReachMod` pointwise. -/
theorem typing_valReach {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {v : Val tv d n} {a : Ty tv d}
    (hv : Typing Δ Γ_in v a Γ_out) (z : Fin n) :
    valReachMod (hasFreeVar z v) (Γ_in.get z).mod (Γ_out.get z).mod = true :=
  typing_valReach_aux rfl hv z

/-! ### `Ty.wfAt` monotonicity along `Reg.le` and `Val`-type extraction for `vLam` -/

theorem ty_wfAt_mono {tv d : Nat} {r1 r2 : Reg d} (hle : Reg.le r2 r1 = true)
    (a : Ty tv d) (ha : a.wfAt r1 = true) : a.wfAt r2 = true :=
  match a with
  | .var _ => rfl
  | .unit => rfl
  | .bot => rfl
  | .prod x y => by
      simp only [Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ty_wfAt_mono hle x ha.1, ty_wfAt_mono hle y ha.2⟩
  | .sum x y => by
      simp only [Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ty_wfAt_mono hle x ha.1, ty_wfAt_mono hle y ha.2⟩
  | .mu body => ty_wfAt_mono hle body ha
  | .arrow _ _ x y => by
      simp only [Ty.wfAt, Reg.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨⟨reg_le_trans _ _ _ hle ha.1.1, ty_wfAt_mono hle x ha.1.2⟩, ty_wfAt_mono hle y ha.2⟩
  | .forallTy _ body => ty_wfAt_mono hle body ha
  | .forallReg _ _ _ body => by
      simp only [Ty.wfAt, Reg.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨⟨reg_le_trans _ _ _ hle ha.1.1, reg_le_trans _ _ _ hle ha.1.2⟩,
        ty_wfAt_mono hle body ha.2⟩
  | .forallMod _ _ body => ty_wfAt_mono hle body ha
  | .forallSig _ body => ty_wfAt_mono hle body ha
  | .algPass _ _ _ _ => reg_le_trans _ _ _ hle ha
  | .algAct _ _ _ b _ => by
      simp only [Ty.wfAt, Reg.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨reg_le_trans _ _ _ hle ha.1, ty_wfAt_mono hle b ha.2⟩
  | .dyn _ b => ty_wfAt_mono hle b ha
  | .ref _ _ x => by
      simp only [Ty.wfAt, Reg.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨reg_le_trans _ _ _ hle ha.1, ty_wfAt_mono hle x ha.2⟩
  | .contP _ _ _ _ => reg_le_trans _ _ _ hle ha
  | .contD _ _ _ _ b => by
      simp only [Ty.wfAt, Reg.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨reg_le_trans _ _ _ hle ha.1, ty_wfAt_mono hle b ha.2⟩

theorem ty_wfAt_shiftTV {tv d : Nat} (r : Reg d) :
    ∀ (a : Ty tv d), a.shiftTV.wfAt r = a.wfAt r := by
  intro a
  induction a with
  | var _ => rfl
  | unit => rfl
  | bot => rfl
  | prod _ _ ih1 ih2 => simp only [Ty.shiftTV, Ty.wfAt, ih1, ih2]
  | sum _ _ ih1 ih2 => simp only [Ty.shiftTV, Ty.wfAt, ih1, ih2]
  | mu _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | arrow _ _ _ _ ih1 ih2 => simp only [Ty.shiftTV, Ty.wfAt, ih1, ih2]
  | forallTy _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | forallReg _ _ _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | forallMod _ _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | forallSig _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | algPass _ _ _ _ => rfl
  | algAct _ _ _ _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | dyn _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | ref _ _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]
  | contP _ _ _ _ => rfl
  | contD _ _ _ _ _ ih => simp only [Ty.shiftTV, Ty.wfAt, ih]

theorem ty_wfAt_substTV {d : Nat} (r : Reg d) {tv' tv : Nat} (ρ : Fin tv' → Ty tv d) (a : Ty tv' d)
    (ha : a.wfAt r = true) (hρ : ∀ i : Fin tv', (ρ i).wfAt r = true) :
    (a.substTV ρ).wfAt r = true :=
  match a with
  | .var i => hρ i
  | .unit => rfl
  | .bot => rfl
  | .prod x y => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ty_wfAt_substTV r ρ x ha.1 hρ, ty_wfAt_substTV r ρ y ha.2 hρ⟩
  | .sum x y => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ty_wfAt_substTV r ρ x ha.1 hρ, ty_wfAt_substTV r ρ y ha.2 hρ⟩
  | .mu body => by
      simp only [Ty.substTV, Ty.wfAt] at ha ⊢
      refine ty_wfAt_substTV r _ body ha fun i => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (ty_wfAt_shiftTV r _).trans (hρ j)
  | .arrow _ _ x y => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨⟨ha.1.1, ty_wfAt_substTV r ρ x ha.1.2 hρ⟩, ty_wfAt_substTV r ρ y ha.2 hρ⟩
  | .forallTy _ body => by
      simp only [Ty.substTV, Ty.wfAt] at ha ⊢
      refine ty_wfAt_substTV r _ body ha fun i => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (ty_wfAt_shiftTV r _).trans (hρ j)
  | .forallReg _ _ _ body => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ty_wfAt_substTV r ρ body ha.2 hρ⟩
  | .forallMod _ _ body => ty_wfAt_substTV r ρ body ha hρ
  | .forallSig _ body => ty_wfAt_substTV r ρ body ha hρ
  | .algPass _ _ _ _ => ha
  | .algAct _ _ _ b _ => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ty_wfAt_substTV r ρ b ha.2 hρ⟩
  | .dyn _ b => ty_wfAt_substTV r ρ b ha hρ
  | .ref _ _ x => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ty_wfAt_substTV r ρ x ha.2 hρ⟩
  | .contP _ _ _ _ => ha
  | .contD _ _ _ _ b => by
      simp only [Ty.substTV, Ty.wfAt, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ty_wfAt_substTV r ρ b ha.2 hρ⟩

theorem ty_wfAt_instTV {tv d : Nat} (r : Reg d) (body : Ty (tv + 1) d) (s : Ty tv d)
    (hb : body.wfAt r = true) (hs : s.wfAt r = true) :
    (body.instTV s).wfAt r = true := by
  refine ty_wfAt_substTV r _ body hb fun i => ?_
  cases i using Fin.cases with
  | zero => exact hs
  | succ _ => rfl

/-- If a value typing drops `z`'s modality outside `Modality.le` (even with `hasFreeVar z v = false`),
    it must have captured `z` in some `vLam`, whose region is exposed in `v`'s type `a`. -/
theorem typing_val_drop_wfAt {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      s = .val → Typing Δ Γ_in t a Γ_out →
      ∀ (r : Reg d) (z : Fin n),
        a.wfAt r = true → Modality.le (Γ_in.get z).mod (Γ_out.get z).mod = false →
        (Γ_in.get z).ty.wfAt r = true := by
  intro s d n Γ_in Γ_out t a hs ht
  induction ht with
  | vVar hl hu =>
      rename_i d0 n0 Γ x m'
      intro r z hwf hnot
      by_cases hxz : x = z
      · subst hxz
        rw [ctx_setMod_get_self] at hnot
        -- wait: if x = z, vVar drops l1 -> l0, so z WAS free! Actually here a = (Γ.get z).ty!
        exact hwf
      · rw [ctx_setMod_get_ne _ _ hxz, mod_le_refl] at hnot
        exact absurd hnot (by decide)
  | vUnit => intro r z _ hnot; rw [mod_le_refl] at hnot; exact absurd hnot (by decide)
  | vAlgAct _ => intro r z _ hnot; rw [mod_le_refl] at hnot; exact absurd hnot (by decide)
  | vAlgPass => intro r z _ hnot; rw [mod_le_refl] at hnot; exact absurd hnot (by decide)
  | vPair h1 h2 ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ v1 v2 a1 b1
      intro r z hwf hnot
      simp only [Ty.wfAt, Bool.and_eq_true] at hwf
      by_cases hle1 : Modality.le (Γ₀.get z).mod (Γ₁.get z).mod = true
      · have hnot2 : Modality.le (Γ₁.get z).mod (Γ₂.get z).mod = false := by
          cases h : Modality.le (Γ₁.get z).mod (Γ₂.get z).mod
          · rfl
          · exact absurd (modality_le_trans _ _ _ hle1 h) (by rw [hnot]; exact Bool.false_ne_true)
        rw [← typing_out_ty h1]
        exact ih2 rfl r z hwf.2 hnot2
      · exact ih1 rfl r z hwf.1 (Bool.eq_false_iff.mpr hle1)
  | vInl _ _ ih =>
      intro r z hwf hnot
      simp only [Ty.wfAt, Bool.and_eq_true] at hwf
      exact ih hs r z hwf.1 hnot
  | vInr _ _ ih =>
      intro r z hwf hnot
      simp only [Ty.wfAt, Bool.and_eq_true] at hwf
      exact ih hs r z hwf.2 hnot
  | vRoll _ ih =>
      intro r z hwf hnot
      exact ih hs r z (ty_wfAt_instTV r _ _ hwf hwf) hnot
  | vLam _ hcl _ _ _ _ _ =>
      intro r z hwf hnot
      simp only [Ty.wfAt, Bool.and_eq_true] at hwf
      obtain ⟨-, -, -, -, -, -, -, hcase⟩ := hcl z
      rcases hcase with ⟨_, ho⟩ | ⟨hwf_in, _, _⟩
      · rw [ho, mod_le_refl] at hnot
        exact absurd hnot (by decide)
      · exact ty_wfAt_mono hwf.1.1 _ hwf_in
  | tSub _ hle ih =>
      intro r z hwf hnot
      exact ih hs r z hwf (Bool.eq_false_iff.mpr fun h =>
        absurd (modality_le_trans _ _ _ h (hle z).2.2) (by rw [hnot]; decide))
  | _ => cases hs

/-! ### `typing_unused_override` and `typing_set_l0_uomega` -/

/-- Context obtained from `Γ` by taking `Γ'` on unused slots (`U w = false`). -/
def ctxOverrideUnused {tv d n : Nat} (U : Fin n → Bool) (Γ Γ' : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun w => if U w then Γ.get w else Γ'.get w)

theorem ctxOverrideUnused_get {tv d n : Nat} (U : Fin n → Bool) (Γ Γ' : Ctx tv d n) (w : Fin n) :
    (ctxOverrideUnused U Γ Γ').get w = if U w then Γ.get w else Γ'.get w :=
  Ctx.ofFn_get n _ w

theorem ctxOverrideUnused_extend {tv d n : Nat} (U : Fin n → Bool)
    (b : CtxEntry tv d) (Γ Γ' : Ctx tv d n) :
    Ctx.extend b (ctxOverrideUnused U Γ Γ') =
      ctxOverrideUnused (Fin.cases true U) (Ctx.extend b Γ) (Ctx.extend b Γ') := by
  apply Ctx.ext
  intro w
  cases w using Fin.cases with
  | zero =>
      have h0 : Fin.cases true U 0 = true := rfl
      simp [ctxOverrideUnused_get, h0]; rfl
  | succ k =>
      have hs : Fin.cases true U k.succ = U k := rfl
      simp [ctxOverrideUnused_get, hs, ctx_get_succ]

theorem ctxOverrideUnused_extend2 {tv d n : Nat} (U : Fin n → Bool)
    (b1 b2 : CtxEntry tv d) (Γ Γ' : Ctx tv d n) :
    ctxOverrideUnused (Fin.cases true U) (Ctx.extend b1 Γ) (Ctx.extend b2 Γ') =
      Ctx.extend b1 (ctxOverrideUnused U Γ Γ') := by
  apply Ctx.ext
  intro w
  cases w using Fin.cases with
  | zero =>
      have h0 : Fin.cases true U 0 = true := rfl
      simp [ctxOverrideUnused_get, h0]; rfl
  | succ k =>
      have hs : Fin.cases true U k.succ = U k := rfl
      simp [ctxOverrideUnused_get, hs, ctx_get_succ]

theorem ctxOverrideUnused_shiftR {tv d n : Nat} (U : Fin n → Bool) (Γ Γ' : Ctx tv d n) :
    Ctx.shiftR (ctxOverrideUnused U Γ Γ') =
      ctxOverrideUnused U (Ctx.shiftR Γ) (Ctx.shiftR Γ') := by
  apply Ctx.ext
  intro w
  simp only [ctx_shiftR_get, ctxOverrideUnused_get]
  cases U w <;> rfl

theorem ctxOverrideUnused_popLocal {tv d n : Nat} (U : Fin n → Bool) (Γ Γ' : Ctx tv (d + 1) n) :
    Ctx.popLocal (ctxOverrideUnused U Γ Γ') =
      ctxOverrideUnused U (Ctx.popLocal Γ) (Ctx.popLocal Γ') := by
  apply Ctx.ext
  intro w
  simp only [ctx_popLocal_get, ctxOverrideUnused_get]
  cases U w <;> rfl

private theorem closureCtx_override_unused {tv d n : Nat} {r : Reg d} {m : Modality}
    {Γ_in0 Γ_bodyIn Γ_bodyOut Γ_out0 Γ_un : Ctx tv d n}
    (hcl : ClosureCtx r m Γ_in0 Γ_bodyIn Γ_bodyOut Γ_out0)
    (U : Fin n → Bool)
    (_hty : ∀ w : Fin n, U w = false → (Γ_un.get w).ty = (Γ_in0.get w).ty) :
    ClosureCtx r m (ctxOverrideUnused U Γ_in0 Γ_un)
      (ctxOverrideUnused U Γ_bodyIn (Ctx.ofFn n (fun w => ⟨(Γ_un.get w).ty, Modality.zero, (Γ_un.get w).loans⟩)))
      (ctxOverrideUnused U Γ_bodyOut (Ctx.ofFn n (fun w => ⟨(Γ_un.get w).ty, Modality.zero, (Γ_un.get w).loans⟩)))
      (ctxOverrideUnused U Γ_out0 Γ_un) := by
  intro w
  cases hw : U w
  · simp only [ctxOverrideUnused_get, Ctx.ofFn_get, hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [ctxOverrideUnused_get, hw, ↓reduceIte]
    exact hcl w

/-- Overriding unused slots (`U w = false`) with arbitrary `(mod, loans)` preserves any `Typing`
    derivation (all `TermSort`, even with `tAbsurd`), leaving unused slots literally untouched. -/
theorem typing_unused_override {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out →
      ∀ (U : Fin n → Bool) (Γ_un : Ctx tv d n),
        (∀ w : Fin n, U w = false → hasFreeVar w t = false) →
        (∀ w : Fin n, U w = false → (Γ_un.get w).ty = (Γ_in.get w).ty) →
        Typing Δ (ctxOverrideUnused U Γ_in Γ_un) t a (ctxOverrideUnused U Γ_out Γ_un) := by
  intro s d n Γ_in Γ_out t a ht
  induction ht with
  | vVar hl hu =>
      rename_i d0 n0 Γ x m'
      intro U Γ_un hU hty
      have hx : U x = true := by
        cases hx' : U x
        · have hf := hU x hx'
          have hxx : (x.val == x.val) = true := decide_eq_true rfl
          simp only [hasFreeVar, hxx] at hf
          cases hf
        · rfl
      have hsub : ctxOverrideUnused U (Γ.setMod x m') Γ_un =
          (ctxOverrideUnused U Γ Γ_un).setMod x m' := by
        apply Ctx.ext
        intro w
        by_cases hxw : x = w
        · subst hxw; simp [ctx_setMod_get_self, ctxOverrideUnused_get, hx]
        · simp [ctx_setMod_get_ne _ _ hxw, ctxOverrideUnused_get]
      rw [hsub]
      have hty_eq : (Γ.get x).ty = ((ctxOverrideUnused U Γ Γ_un).get x).ty := by
        simp [ctxOverrideUnused_get, hx]
      rw [hty_eq]
      refine Typing.vVar ?_ ?_
      · rw [ctxOverrideUnused_get, hx]; exact hl
      · rw [ctxOverrideUnused_get, hx]; exact hu
  | vUnit => intro _ _ _ _; exact Typing.vUnit
  | vAlgAct hk => intro _ _ _ _; exact Typing.vAlgAct hk
  | vAlgPass => intro _ _ _ _; exact Typing.vAlgPass
  | vPair h1 h2 ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ v1 v2 a1 b1
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have hU2 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.2
      have hty1 : ∀ w, U w = false → (Γ_un.get w).ty = (Γ₁.get w).ty := fun w hw => by
        rw [typing_out_ty h1 w]; exact hty w hw
      exact Typing.vPair (ih1 U Γ_un hU1 hty) (ih2 U Γ_un hU2 hty1)
  | vInl _ hk ih => intro U Γ_un hU hty; exact Typing.vInl (ih U Γ_un hU hty) hk
  | vInr _ hk ih => intro U Γ_un hU hty; exact Typing.vInr (ih U Γ_un hU hty) hk
  | vRoll _ ih => intro U Γ_un hU hty; exact Typing.vRoll (ih U Γ_un hU hty)
  | vLam hk hcl _ hdis hwa hwb ih =>
      intro U Γ_un hU hty
      refine Typing.vLam hk (closureCtx_override_unused hcl U hty) ?_ hdis hwa hwb
      rw [ctxOverrideUnused_extend, ctxOverrideUnused_extend]
      refine ih (Fin.cases true U) _ ?_ ?_
      · intro w hw
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => exact hU k hw
      · intro w hw
        cases w using Fin.cases with
        | zero => cases hw
        | succ k =>
            obtain ⟨hBty, -, -, -, -, -, -, -⟩ := hcl k
            simp only [ctx_get_succ, Ctx.ofFn_get]
            exact (hty k hw).trans hBty.symm
  | tVal _ ih => intro U Γ_un hU hty; exact Typing.tVal (ih U Γ_un hU hty)
  | tFix _ ih => intro U Γ_un hU hty; exact Typing.tFix (ih U Γ_un hU hty)
  | tApp h1 h2 hle ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ v1 v2 r0 m0 a0 b0
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have hU2 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.2
      have hty1 : ∀ w, U w = false → (Γ_un.get w).ty = (Γ₁.get w).ty := fun w hw => by
        rw [typing_out_ty h1 w]; exact hty w hw
      exact Typing.tApp (ih1 U Γ_un hU1 hty) (ih2 U Γ_un hU2 hty1) hle
  | tLet h1 hk h2 hdis hls hstr ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ e1 e2 a0 bBody b0 m_xo ls_xo
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have hty2 : ∀ w : Fin (_ + 1), Fin.cases true U w = false →
          ((Ctx.extend ⟨a0.shiftR, tyMod Δ a0, []⟩ (Ctx.shiftR Γ_un)).get w).ty =
          ((Ctx.extend ⟨a0.shiftR, tyMod Δ a0, []⟩ (Ctx.shiftR Γ₁)).get w).ty := by
        intro w hw
        cases w using Fin.cases with
        | zero => cases hw
        | succ k =>
            simp only [ctx_get_succ, ctx_shiftR_get, entryShiftR]
            exact congrArg Ty.shiftR ((hty k hw).trans (typing_out_ty h1 k).symm)
      have h2' := ih2 (Fin.cases true U) _ (fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2) hty2
      rw [ctxOverrideUnused_extend2, ← ctxOverrideUnused_shiftR,
        ctxOverrideUnused_extend2] at h2'
      have hres := Typing.tLet h1' hk h2' hdis hls hstr
      rw [ctxOverrideUnused_popLocal, ctx_shiftR_popLocal] at hres
      exact hres
  | tSplit h1 _ hdis2 hdis1 ih1 ih2 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true (Fin.cases true U))
        (Ctx.extend ⟨.unit, Modality.zero, []⟩ (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un))
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2,
        ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2'
      exact Typing.tSplit h1' h2' hdis2 hdis1
  | tCase h1 _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.1.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      have h3' := ih3 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2' h3'
      exact Typing.tCase h1' h2' h3' hdis1 hdis2
  | tAbsurd h1 hs hu ih =>
      intro U Γ_un hU hty
      have h1' := ih U Γ_un hU hty
      refine Typing.tAbsurd h1' ?_ ?_
      · intro z
        simp only [ctxOverrideUnused_get]
        cases hz : U z
        · rfl
        · exact hs z
      · intro z
        simp only [ctxOverrideUnused_get]
        cases hz : U z
        · exact upper_le_refl _
        · exact hu z
  | tBorrowLocal hcan h1 hdis hls hstr ih =>
      rename_i d0 n0 Γ_in0 Γ_mid0 x bk _ _ _ _ _
      intro U Γ_un hU hty
      have hx : U x = true := by
        cases hx' : U x
        · have hf := hU x hx'
          have hxx : (x.val == x.val) = true := decide_eq_true rfl
          simp only [hasFreeVar, hxx, Bool.true_or] at hf
          cases hf
        · rfl
      let Γ_un' := Ctx.addLoan (Ctx.shiftR Γ_un) x ⟨.local 0, bk⟩
      have hadd : ctxOverrideUnused U (Ctx.addLoan (Ctx.shiftR Γ_in0) x ⟨.local 0, bk⟩) Γ_un' =
          Ctx.addLoan (Ctx.shiftR (ctxOverrideUnused U Γ_in0 Γ_un)) x ⟨.local 0, bk⟩ := by
        apply Ctx.ext
        intro w
        by_cases hxw : x = w
        · subst hxw
          simp [ctx_addLoan_get_self, ctxOverrideUnused_get, hx, ctx_shiftR_get]
        · simp [ctx_addLoan_get_ne _ _ hxw, ctxOverrideUnused_get, ctx_shiftR_get, Γ_un']
          cases U w <;> rfl
      have hty2 : ∀ w : Fin (n0 + 1), Fin.cases true U w = false →
          ((Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in0.get x).ty.shiftR, bk.toRefMod, []⟩ Γ_un').get w).ty =
          ((Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in0.get x).ty.shiftR, bk.toRefMod, []⟩
              (Ctx.addLoan (Ctx.shiftR Γ_in0) x ⟨.local 0, bk⟩)).get w).ty := by
        intro w hw
        cases w using Fin.cases with
        | zero => cases hw
        | succ k =>
            simp only [Γ_un', ctx_get_succ, addLoan_ty, ctx_shiftR_get, entryShiftR]
            exact congrArg Ty.shiftR (hty k hw)
      have h1' := ih (Fin.cases true U) _
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        hty2
      rw [ctxOverrideUnused_extend2, hadd, ctxOverrideUnused_extend2] at h1'
      have hcan' : canBorrow bk ((ctxOverrideUnused U Γ_in0 Γ_un).get x).mod
          ((ctxOverrideUnused U Γ_in0 Γ_un).get x).loans = true := by
        rw [ctxOverrideUnused_get, hx]; exact hcan
      have hty_eq : (Γ_in0.get x).ty = ((ctxOverrideUnused U Γ_in0 Γ_un).get x).ty := by
        simp [ctxOverrideUnused_get, hx]
      rw [hty_eq] at h1'
      have hres := Typing.tBorrowLocal hcan' h1' hdis hls hstr
      rw [ctxOverrideUnused_popLocal, ctx_addLoan_shiftR_popLocal] at hres
      exact hres
  | tBorrowOuter hwf hcan h1 hdis ih =>
      rename_i d0 n0 Γ_in0 Γ_out0 r x bk _ _ _
      intro U Γ_un hU hty
      have hx : U x = true := by
        cases hx' : U x
        · have hf := hU x hx'
          have hxx : (x.val == x.val) = true := decide_eq_true rfl
          simp only [hasFreeVar, hxx, Bool.true_or] at hf
          cases hf
        · rfl
      let Γ_un' := Ctx.addLoan Γ_un x ⟨.local r, bk⟩
      have hadd : ctxOverrideUnused U (Ctx.addLoan Γ_in0 x ⟨.local r, bk⟩) Γ_un' =
          Ctx.addLoan (ctxOverrideUnused U Γ_in0 Γ_un) x ⟨.local r, bk⟩ := by
        apply Ctx.ext
        intro w
        by_cases hxw : x = w
        · subst hxw; simp [ctxOverrideUnused_get, hx, ctx_addLoan_get_self]
        · simp [ctxOverrideUnused_get, Γ_un', ctx_addLoan_get_ne _ _ hxw]
      have hty2 : ∀ w : Fin (n0 + 1), Fin.cases true U w = false →
          ((Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in0.get x).ty, bk.toRefMod, []⟩ Γ_un').get w).ty =
          ((Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in0.get x).ty, bk.toRefMod, []⟩
              (Ctx.addLoan Γ_in0 x ⟨.local r, bk⟩)).get w).ty := by
        intro w hw
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => simp only [Γ_un', ctx_get_succ, addLoan_ty]; exact hty k hw
      have h1' := ih (Fin.cases true U) _
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        hty2
      rw [ctxOverrideUnused_extend2, hadd, ctxOverrideUnused_extend2] at h1'
      have hwf' : ((ctxOverrideUnused U Γ_in0 Γ_un).get x).ty.wfAt (.local r) = true := by
        rw [ctxOverrideUnused_get, hx]; exact hwf
      have hcan' : canBorrow bk ((ctxOverrideUnused U Γ_in0 Γ_un).get x).mod
          ((ctxOverrideUnused U Γ_in0 Γ_un).get x).loans = true := by
        rw [ctxOverrideUnused_get, hx]; exact hcan
      have hty_eq : (Γ_in0.get x).ty = ((ctxOverrideUnused U Γ_in0 Γ_un).get x).ty := by
        simp [ctxOverrideUnused_get, hx]
      rw [hty_eq] at h1'
      have hres := Typing.tBorrowOuter hwf' hcan' h1' hdis
      have hpop : ctxOverrideUnused U Γ_out0 Γ_un' = ctxOverrideUnused U Γ_out0 Γ_un := by
        apply Ctx.ext
        intro w
        simp only [ctxOverrideUnused_get]
        cases hw : U w
        · have hxw : x ≠ w := fun hc => by subst hc; rw [hx] at hw; cases hw
          simp [Γ_un', ctx_addLoan_get_ne _ _ hxw]
        · rfl
      rwa [hpop] at hres
  | tNew hlow hk hwa _ ih => intro U Γ_un hU hty; exact Typing.tNew hlow hk hwa (ih U Γ_un hU hty)
  | tGet h1 h2 hk _ ih => intro U Γ_un hU hty; exact Typing.tGet h1 h2 hk (ih U Γ_un hU hty)
  | tReplace hk h1 h2 ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ r0 v1 v2 a0
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have hU2 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.2
      have hty1 : ∀ w, U w = false → (Γ_un.get w).ty = (Γ₁.get w).ty := fun w hw => by
        rw [typing_out_ty h1 w]; exact hty w hw
      exact Typing.tReplace hk (ih1 U Γ_un hU1 hty) (ih2 U Γ_un hU2 hty1)
  | tReborrow h1 h2 h3 hk _ ih =>
      intro U Γ_un hU hty; exact Typing.tReborrow h1 h2 h3 hk (ih U Γ_un hU hty)
  | tReborrowNested h1 h2 h3 h4 hsat hk _ ih =>
      intro U Γ_un hU hty; exact Typing.tReborrowNested h1 h2 h3 h4 hsat hk (ih U Γ_un hU hty)
  | tToDyn _ ih => intro U Γ_un hU hty; exact Typing.tToDyn (ih U Γ_un hU hty)
  | tProjRefFst _ ih => intro U Γ_un hU hty; exact Typing.tProjRefFst (ih U Γ_un hU hty)
  | tProjRefSnd _ ih => intro U Γ_un hU hty; exact Typing.tProjRefSnd (ih U Γ_un hU hty)
  | tSplitRef h1 _ hdis2 hdis1 ih1 ih2 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true (Fin.cases true U))
        (Ctx.extend ⟨.unit, Modality.zero, []⟩ (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un))
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2,
        ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2'
      exact Typing.tSplitRef h1' h2' hdis2 hdis1
  | tCaseRef h1 _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.1.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      have h3' := ih3 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2' h3'
      exact Typing.tCaseRef h1' h2' h3' hdis1 hdis2
  | tWithAlgPass h1 hle _ hdis ih1 ih2 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2'
      exact Typing.tWithAlgPass h1' hle h2' hdis
  | tWithAlgAct hproto h1 hle hup _ hdis hls hstr ih1 ih2 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ (Ctx.shiftR Γ_un))
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k =>
              simp only [ctx_get_succ, ctx_shiftR_get, entryShiftR]
              exact congrArg Ty.shiftR ((hty k hw).trans (typing_out_ty h1 k).symm))
      rw [ctxOverrideUnused_extend2, ← ctxOverrideUnused_shiftR, ctxOverrideUnused_extend2] at h2'
      have hres := Typing.tWithAlgAct hproto h1' hle hup h2' hdis hls hstr
      rw [ctxOverrideUnused_popLocal, ctx_shiftR_popLocal] at hres
      exact hres
  | tUnroll h1 _ hdis ih1 ih2 =>
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h1' := ih1 U Γ_un hU1 hty
      have h2' := ih2 (Fin.cases true U) (Ctx.extend ⟨.unit, Modality.zero, []⟩ Γ_un)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2)
        (fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => simp only [ctx_get_succ]; exact (hty k hw).trans (typing_out_ty h1 k).symm)
      rw [ctxOverrideUnused_extend2, ctxOverrideUnused_extend2] at h2'
      exact Typing.tUnroll h1' h2' hdis
  | tResume hproto hres hdelta hobl hup hvK hv ih1 ih2 =>
      rename_i d0 n0 Γ₀ Γ₁ Γ₂ r0 g proto qD beta qP mK vK v0 bRet
      intro U Γ_un hU hty
      have hU1 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have hU2 : ∀ w, U w = false → hasFreeVar w _ = false := fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.2
      have hty1 : ∀ w, U w = false → (Γ_un.get w).ty = (Γ₁.get w).ty := fun w hw => by
        rw [typing_out_ty hvK w]; exact hty w hw
      exact Typing.tResume hproto hres hdelta hobl hup (ih1 U Γ_un hU1 hty) (ih2 U Γ_un hU2 hty1)
  | tSub h1 hle ih =>
      intro U Γ_un hU hty
      refine Typing.tSub (ih U Γ_un hU hty) ?_
      intro w
      simp only [ctxOverrideUnused_get]
      cases U w
      · exact ⟨rfl, rfl, mod_le_refl _⟩
      · exact hle w

/-- Context replacing ONLY `.loans` with `L w` on slots where `U w = false`, keeping `(ty, mod)`
    everywhere and keeping `U w = true` entries completely untouched. -/
def ctxOverrideLoans {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (Γ : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun w => if U w then Γ.get w else ⟨(Γ.get w).ty, (Γ.get w).mod, L w⟩)

theorem ctxOverrideLoans_get {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (Γ : Ctx tv d n) (w : Fin n) :
    (ctxOverrideLoans U L Γ).get w =
      if U w then Γ.get w else ⟨(Γ.get w).ty, (Γ.get w).mod, L w⟩ :=
  Ctx.ofFn_get n _ w

theorem ctxOverrideLoans_extend {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (b : CtxEntry tv d) (Γ : Ctx tv d n) :
    Ctx.extend b (ctxOverrideLoans U L Γ) =
      ctxOverrideLoans (Fin.cases true U) (Fin.cases [] L) (Ctx.extend b Γ) := by
  apply Ctx.ext; intro w
  cases w using Fin.cases with
  | zero => have h0 : Fin.cases true U 0 = true := rfl; simp [ctxOverrideLoans_get, h0]; rfl
  | succ k =>
      have hs : Fin.cases true U k.succ = U k := rfl
      have hl : Fin.cases [] L k.succ = L k := rfl
      simp [ctxOverrideLoans_get, hs, hl, ctx_get_succ]

theorem ctxOverrideLoans_shiftR {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (Γ : Ctx tv d n) :
    Ctx.shiftR (ctxOverrideLoans U L Γ) =
      ctxOverrideLoans U (fun w => (L w).map Loan.shiftR) (Ctx.shiftR Γ) := by
  apply Ctx.ext; intro w
  simp only [ctx_shiftR_get, ctxOverrideLoans_get, entryShiftR]
  cases U w <;> rfl

theorem ctxOverrideLoans_popLocal {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (Γ : Ctx tv (d + 1) n) :
    Ctx.popLocal (ctxOverrideLoans U (fun w => (L w).map Loan.shiftR) Γ) =
      ctxOverrideLoans U L (Ctx.popLocal Γ) := by
  apply Ctx.ext; intro w
  cases hw : U w
  · simp only [ctx_popLocal_get, ctxOverrideLoans_get, entryPop, hw, Bool.false_eq_true, ↓reduceIte,
      filterMap_strengthen_map_shiftR]
  · simp only [ctx_popLocal_get, ctxOverrideLoans_get, entryPop, hw, ↓reduceIte]

theorem ctxOverrideLoans_addLoan {tv d n : Nat} (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (Γ : Ctx tv d n) (x : Fin n) (l : Loan d) (hx : U x = true) :
    Ctx.addLoan (ctxOverrideLoans U L Γ) x l = ctxOverrideLoans U L (Ctx.addLoan Γ x l) := by
  apply Ctx.ext; intro w
  by_cases hxw : x = w
  · subst hxw; simp [ctx_addLoan_get_self, ctxOverrideLoans_get, hx]
  · simp [ctx_addLoan_get_ne _ _ hxw, ctxOverrideLoans_get]

private theorem closureCtx_override_loans {tv d n : Nat} {r : Reg d} {m : Modality}
    {Γ_i Γ_bi Γ_bo Γ_o : Ctx tv d n} (hcl : ClosureCtx r m Γ_i Γ_bi Γ_bo Γ_o)
    (U : Fin n → Bool) (L : Fin n → List (Loan d)) :
    ClosureCtx r m (ctxOverrideLoans U L Γ_i) (ctxOverrideLoans U L Γ_bi)
      (ctxOverrideLoans U L Γ_bo) (ctxOverrideLoans U L Γ_o) := by
  intro w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcl w
  simp only [ctxOverrideLoans_get]
  cases U w
  · exact ⟨h1, h2, h3, rfl, rfl, rfl, h7, h8⟩
  · exact hcl w

/-- Overriding active `.loans` with `L w` on unused slots (`U w = false`) preserves any `Typing`
    derivation (all `TermSort`, even with `tAbsurd`), carrying `L` identically to the output. -/
theorem typing_override_loans {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (U : Fin n → Bool) (L : Fin n → List (Loan d))
    (hU : ∀ w : Fin n, U w = false → hasFreeVar w t = false) :
    Typing Δ (ctxOverrideLoans U L Γ_in) t a (ctxOverrideLoans U L Γ_out) :=
  match ht with
  | .vVar (x := x) (m' := m') hl hu => by
      have hx : U x = true := by
        cases hx' : U x with
        | false =>
            have hf := hU x hx'
            have hxx : (x.val == x.val) = true := decide_eq_true rfl
            simp only [hasFreeVar, hxx] at hf
            cases hf
        | true => rfl
      have hsub : ctxOverrideLoans U L (Γ_in.setMod x m') = (ctxOverrideLoans U L Γ_in).setMod x m' := by
        apply Ctx.ext; intro w
        by_cases hxw : x = w
        · subst hxw; simp [ctx_setMod_get_self, ctxOverrideLoans_get, hx]
        · simp [ctx_setMod_get_ne _ _ hxw, ctxOverrideLoans_get]
      rw [hsub]
      have hty_eq : (Γ_in.get x).ty = ((ctxOverrideLoans U L Γ_in).get x).ty := by
        simp [ctxOverrideLoans_get, hx]
      rw [hty_eq]
      refine Typing.vVar ?_ ?_
      · rw [ctxOverrideLoans_get, hx]; exact hl
      · rw [ctxOverrideLoans_get, hx]; exact hu
  | .vUnit => Typing.vUnit
  | .vAlgAct hk => Typing.vAlgAct hk
  | .vAlgPass => Typing.vAlgPass
  | .vPair h1 h2 =>
      Typing.vPair
        (typing_override_loans h1 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.1)
        (typing_override_loans h2 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.2)
  | .vInl h1 hk => Typing.vInl (typing_override_loans h1 U L hU) hk
  | .vInr h1 hk => Typing.vInr (typing_override_loans h1 U L hU) hk
  | .vRoll h1 => Typing.vRoll (typing_override_loans h1 U L hU)
  | .vLam hk hcl hb hdis hwa hwb => by
      refine Typing.vLam hk (closureCtx_override_loans hcl U L) ?_ hdis hwa hwb
      rw [ctxOverrideLoans_extend, ctxOverrideLoans_extend]
      exact typing_override_loans hb (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => exact hU k hw
  | .tVal h1 => Typing.tVal (typing_override_loans h1 U L hU)
  | .tFix h1 => Typing.tFix (typing_override_loans h1 U L hU)
  | .tApp h1 h2 hle =>
      Typing.tApp
        (typing_override_loans h1 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.1)
        (typing_override_loans h2 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.2)
        hle
  | .tLet h1 hk h2 hdis hls hstr => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] (fun w => (L w).map Loan.shiftR))
        fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_shiftR, ← ctxOverrideLoans_extend] at h2'
      have hres := Typing.tLet h1' hk h2' hdis hls hstr
      rw [ctxOverrideLoans_popLocal] at hres
      exact hres
  | .tSplit h1 h2 hdis2 hdis1 => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true (Fin.cases true U)) (Fin.cases [] (Fin.cases [] L))
        fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend,
        ← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2'
      exact Typing.tSplit h1' h2' hdis2 hdis1
  | .tCase h1 h2 h3 hdis1 hdis2 => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.1.2
      have h3' := typing_override_loans h3 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2' h3'
      exact Typing.tCase h1' h2' h3' hdis1 hdis2
  | .tAbsurd h1 hty hup => by
      refine Typing.tAbsurd (typing_override_loans h1 U L hU) ?_ ?_
      · intro w; simp only [ctxOverrideLoans_get]; cases U w <;> exact hty w
      · intro w; simp only [ctxOverrideLoans_get]; cases U w <;> exact hup w
  | .tBorrowLocal (x := x) hcan h1 hdis hls hstr => by
      have hx : U x = true := by
        cases hx' : U x with
        | false =>
            have h := hU x hx'
            have hxx : (x.val == x.val) = true := decide_eq_true rfl
            simp only [hasFreeVar, hxx, Bool.true_or] at h
            cases h
        | true => rfl
      rw [← ctxOverrideLoans_popLocal]
      refine Typing.tBorrowLocal ?_ ?_ hdis hls hstr
      · simp [ctxOverrideLoans_get, hx, hcan]
      · have h1' := typing_override_loans h1 (Fin.cases true U)
          (Fin.cases [] (fun w => (L w).map Loan.shiftR)) fun w hw => by
            cases w using Fin.cases with
            | zero => cases hw
            | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
        rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_addLoan U _ _ x _ hx,
          ← ctxOverrideLoans_shiftR] at h1'
        have hty_eq : ((ctxOverrideLoans U L Γ_in).get x).ty = (Γ_in.get x).ty := by
          simp [ctxOverrideLoans_get, hx]
        simp only [hty_eq]
        exact h1'
  | .tBorrowOuter (x := x) hwf hcan h1 hdis => by
      have hx : U x = true := by
        cases hx' : U x with
        | false =>
            have h := hU x hx'
            have hxx : (x.val == x.val) = true := decide_eq_true rfl
            simp only [hasFreeVar, hxx, Bool.true_or] at h
            cases h
        | true => rfl
      refine Typing.tBorrowOuter ?_ ?_ ?_ hdis
      · simp [ctxOverrideLoans_get, hx, hwf]
      · simp [ctxOverrideLoans_get, hx, hcan]
      · have h1' := typing_override_loans h1 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
        rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_addLoan U _ _ x _ hx] at h1'
        have hty_eq : ((ctxOverrideLoans U L Γ_in).get x).ty = (Γ_in.get x).ty := by
          simp [ctxOverrideLoans_get, hx]
        simp only [hty_eq]
        exact h1'
  | .tNew hlow hk hwa h1 => Typing.tNew hlow hk hwa (typing_override_loans h1 U L hU)
  | .tGet h1 h2 hk h3 => Typing.tGet h1 h2 hk (typing_override_loans h3 U L hU)
  | .tReplace hk h1 h2 =>
      Typing.tReplace hk
        (typing_override_loans h1 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.1)
        (typing_override_loans h2 U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.2)
  | .tReborrow h1 h2 h3 hk h4 => Typing.tReborrow h1 h2 h3 hk (typing_override_loans h4 U L hU)
  | .tReborrowNested h1 h2 h3 h4 hsat hk h5 =>
      Typing.tReborrowNested h1 h2 h3 h4 hsat hk (typing_override_loans h5 U L hU)
  | .tToDyn h1 => Typing.tToDyn (typing_override_loans h1 U L hU)
  | .tProjRefFst h1 => Typing.tProjRefFst (typing_override_loans h1 U L hU)
  | .tProjRefSnd h1 => Typing.tProjRefSnd (typing_override_loans h1 U L hU)
  | .tSplitRef h1 h2 hdis2 hdis1 => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true (Fin.cases true U)) (Fin.cases [] (Fin.cases [] L))
        fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ w1 =>
              cases w1 using Fin.cases with
              | zero => cases hw
              | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend,
        ← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2'
      exact Typing.tSplitRef h1' h2' hdis2 hdis1
  | .tCaseRef h1 h2 h3 hdis1 hdis2 => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.1.2
      have h3' := typing_override_loans h3 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2' h3'
      exact Typing.tCaseRef h1' h2' h3' hdis1 hdis2
  | .tWithAlgPass h1 hle h2 hdis => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2'
      exact Typing.tWithAlgPass h1' hle h2' hdis
  | .tWithAlgAct hproto h1 hle hup h2 hdis hls hstr => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] (fun w => (L w).map Loan.shiftR))
        fun w hw => by
          cases w using Fin.cases with
          | zero => cases hw
          | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_shiftR, ← ctxOverrideLoans_extend] at h2'
      have hres := Typing.tWithAlgAct hproto h1' hle hup h2' hdis hls hstr
      rw [ctxOverrideLoans_popLocal] at hres
      exact hres
  | .tUnroll h1 h2 hdis => by
      have h1' := typing_override_loans h1 U L fun w hw => by
        have h := hU w hw; simp [hasFreeVar] at h; exact h.1
      have h2' := typing_override_loans h2 (Fin.cases true U) (Fin.cases [] L) fun w hw => by
        cases w using Fin.cases with
        | zero => cases hw
        | succ k => have h := hU k hw; simp [hasFreeVar] at h; exact h.2
      rw [← ctxOverrideLoans_extend, ← ctxOverrideLoans_extend] at h2'
      exact Typing.tUnroll h1' h2' hdis
  | .tResume hproto hres hdelta hobl hup hvK hv =>
      Typing.tResume hproto hres hdelta hobl hup
        (typing_override_loans hvK U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.1)
        (typing_override_loans hv U L fun w hw => by have h := hU w hw; simp [hasFreeVar] at h; exact h.2)
  | .tSub h1 hle => by
      refine Typing.tSub (typing_override_loans h1 U L hU) ?_
      intro w
      simp only [ctxOverrideLoans_get]
      cases U w
      · exact ⟨(hle w).1, rfl, (hle w).2.2⟩
      · exact hle w

/-- Context obtained from `Γ` by replacing the modality on `S`-marked slots with `⟨l0, uomega⟩`. -/
def ctxSetL0Uomega {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n) : Ctx tv d n :=
  Ctx.ofFn n (fun w => if S w then ⟨(Γ.get w).ty, ⟨.l0, .uomega⟩, (Γ.get w).loans⟩ else Γ.get w)

theorem ctxSetL0Uomega_get {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n) (w : Fin n) :
    (ctxSetL0Uomega S Γ).get w =
      if S w then ⟨(Γ.get w).ty, ⟨.l0, .uomega⟩, (Γ.get w).loans⟩ else Γ.get w :=
  Ctx.ofFn_get n _ w

theorem ctxSetL0Uomega_extend {tv d n : Nat} (S : Fin n → Bool)
    (b : CtxEntry tv d) (Γ : Ctx tv d n) :
    Ctx.extend b (ctxSetL0Uomega S Γ) =
      ctxSetL0Uomega (Fin.cases false S) (Ctx.extend b Γ) := by
  apply Ctx.ext
  intro w
  cases w using Fin.cases with
  | zero =>
      have h0 : Fin.cases false S 0 = false := rfl
      simp [ctxSetL0Uomega_get, h0]; rfl
  | succ k =>
      have hs : Fin.cases false S k.succ = S k := rfl
      simp [ctxSetL0Uomega_get, hs, ctx_get_succ]

theorem ctxSetL0Uomega_shiftR {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n) :
    Ctx.shiftR (ctxSetL0Uomega S Γ) = ctxSetL0Uomega S (Ctx.shiftR Γ) := by
  apply Ctx.ext
  intro w
  simp only [ctx_shiftR_get, ctxSetL0Uomega_get, entryShiftR]
  cases S w <;> rfl

theorem ctxSetL0Uomega_popLocal {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv (d + 1) n) :
    Ctx.popLocal (ctxSetL0Uomega S Γ) = ctxSetL0Uomega S (Ctx.popLocal Γ) := by
  apply Ctx.ext
  intro w
  simp only [ctx_popLocal_get, ctxSetL0Uomega_get, entryPop]
  cases S w <;> rfl

theorem ctxSetL0Uomega_addLoan {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n)
    (x : Fin n) (l : Loan d) :
    Ctx.addLoan (ctxSetL0Uomega S Γ) x l = ctxSetL0Uomega S (Ctx.addLoan Γ x l) := by
  apply Ctx.ext
  intro w
  by_cases hxw : x = w
  · subst hxw; simp [ctx_addLoan_get_self, ctxSetL0Uomega_get]; cases S x <;> rfl
  · simp [ctx_addLoan_get_ne _ _ hxw, ctxSetL0Uomega_get]

private theorem closureCtx_set_l0_uomega {tv d n : Nat} {r : Reg d} {m : Modality}
    {Γ_i Γ_bi Γ_bo Γ_o : Ctx tv d n} (hcl : ClosureCtx r m Γ_i Γ_bi Γ_bo Γ_o)
    (S : Fin n → Bool) :
    let S_body : Fin n → Bool := fun w => S w && !((Γ_bi.get w).mod == Modality.zero)
    ClosureCtx r m (ctxSetL0Uomega S Γ_i) (ctxSetL0Uomega S_body Γ_bi)
      (ctxSetL0Uomega S_body Γ_bo) (ctxSetL0Uomega S Γ_o) := by
  intro S_body w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcl w
  by_cases hSw : S w = true
  · by_cases hzero : (Γ_bi.get w).mod = Modality.zero
    · have hSbw : S_body w = false := by
        have hb : ((Γ_bi.get w).mod == Modality.zero) = true := by rw [hzero]; rfl
        simp [S_body, hSw, hb]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · simp [ctxSetL0Uomega_get, hSw, hSbw, h1]
      · simp [ctxSetL0Uomega_get, hSw, hSbw, h2]
      · simp [ctxSetL0Uomega_get, hSw, h3]
      · simp [ctxSetL0Uomega_get, hSw, hSbw, h4]
      · simp [ctxSetL0Uomega_get, hSw, hSbw, h5]
      · simp [ctxSetL0Uomega_get, hSw, h6]
      · simp [ctxSetL0Uomega_get, hSbw, h7]
      · simp [ctxSetL0Uomega_get, hSbw, hzero]
      · simp [ctxSetL0Uomega_get, hSw]
    · have hb_false : ((Γ_bi.get w).mod == Modality.zero) = false := by
        cases hm_bi : (Γ_bi.get w).mod with | mk lb ub =>
        cases lb <;> cases ub
        · exact absurd hm_bi hzero
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      have hSbw : S_body w = true := by simp [S_body, hSw, hb_false]
      rcases h8 with ⟨hbz, _⟩ | ⟨hwf, hmne, hmatch⟩
      · exact absurd hbz hzero
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, hmne, ?_⟩⟩
        · simp [ctxSetL0Uomega_get, hSw, hSbw, h1]
        · simp [ctxSetL0Uomega_get, hSw, hSbw, h2]
        · simp [ctxSetL0Uomega_get, hSw, h3]
        · simp [ctxSetL0Uomega_get, hSw, hSbw, h4]
        · simp [ctxSetL0Uomega_get, hSw, hSbw, h5]
        · simp [ctxSetL0Uomega_get, hSw, h6]
        · simp [ctxSetL0Uomega_get, hSbw]; rfl
        · simp [ctxSetL0Uomega_get, hSw, hwf]
        · simp only [ctxSetL0Uomega_get, hSw, hSbw, ↓reduceIte]
          cases hm : m with | mk ml mu =>
          subst hm
          cases mu <;> cases ml
          · exact absurd rfl hmne
          · exact absurd rfl hmne
          · simp
          · left; simp
          · simp
          · left; simp
  · have hSwf : S w = false := Bool.eq_false_iff.mpr hSw
    have hSbwf : S_body w = false := by simp [S_body, hSwf]
    simp only [ClosureEntry, ctxSetL0Uomega_get, hSwf, hSbwf, Bool.false_eq_true, ↓reduceIte]
    exact hcl w

private theorem canBorrow_setL0Uomega {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n)
    (x : Fin n) (bk : BorrowKind)
    (hcan : canBorrow bk (Γ.get x).mod (Γ.get x).loans = true) :
    canBorrow bk ((ctxSetL0Uomega S Γ).get x).mod ((ctxSetL0Uomega S Γ).get x).loans = true := by
  simp only [ctxSetL0Uomega_get]
  cases hSx : S x
  · exact hcan
  · simp [canBorrow] at hcan ⊢
    refine ⟨by decide, ?_⟩
    cases bk <;> exact hcan.2

private theorem wfAt_setL0Uomega {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n)
    (x : Fin n) {r : Reg d} (hwf : (Γ.get x).ty.wfAt r = true) :
    ((ctxSetL0Uomega S Γ).get x).ty.wfAt r = true := by
  simp only [ctxSetL0Uomega_get]; cases S x <;> exact hwf

private theorem ty_setL0Uomega {tv d n : Nat} (S : Fin n → Bool) (Γ : Ctx tv d n) (x : Fin n) :
    (Γ.get x).ty = ((ctxSetL0Uomega S Γ).get x).ty := by
  simp only [ctxSetL0Uomega_get]; cases S x <;> rfl

/-- Replacing any `S`-marked subset of entries with `⟨l0, uomega⟩` preserves any `Typing`
    derivation, keeping `⟨l0, uomega⟩` identically through the output context. -/
theorem typing_set_l0_uomega {tv : Nat} {Δ : TyEnv tv} :
    ∀ {s : TermSort} {d n : Nat} {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d},
      Typing Δ Γ_in t a Γ_out →
      ∀ S : Fin n → Bool,
        Typing Δ (ctxSetL0Uomega S Γ_in) t a (ctxSetL0Uomega S Γ_out) := by
  intro s d n Γ_in Γ_out t a ht
  induction ht with
  | vVar hl hu =>
      rename_i d0 n0 Γ x m'
      intro S
      by_cases hSx : S x = true
      · have heq : ctxSetL0Uomega S (Γ.setMod x m') =
            (ctxSetL0Uomega S Γ).setMod x ⟨.l0, .uomega⟩ := by
          apply Ctx.ext
          intro w
          by_cases hxw : x = w
          · subst hxw; simp [ctx_setMod_get_self, ctxSetL0Uomega_get, hSx]
          · simp [ctx_setMod_get_ne _ _ hxw, ctxSetL0Uomega_get]
        rw [heq]
        have hty_eq : (Γ.get x).ty = ((ctxSetL0Uomega S Γ).get x).ty := by
          simp [ctxSetL0Uomega_get, hSx]
        rw [hty_eq]
        refine Typing.vVar ?_ ?_
        · simp [ctxSetL0Uomega_get, hSx]; exact hl
        · simp [ctxSetL0Uomega_get, hSx]; rfl
      · have hxf : S x = false := Bool.eq_false_iff.mpr hSx
        have heq : ctxSetL0Uomega S (Γ.setMod x m') =
            (ctxSetL0Uomega S Γ).setMod x m' := by
          apply Ctx.ext
          intro w
          by_cases hxw : x = w
          · subst hxw; simp [ctx_setMod_get_self, ctxSetL0Uomega_get, hxf]
          · simp [ctx_setMod_get_ne _ _ hxw, ctxSetL0Uomega_get]
        rw [heq]
        have hty_eq : (Γ.get x).ty = ((ctxSetL0Uomega S Γ).get x).ty := by
          simp [ctxSetL0Uomega_get, hxf]
        rw [hty_eq]
        refine Typing.vVar ?_ ?_
        · simp [ctxSetL0Uomega_get, hxf]; exact hl
        · simp [ctxSetL0Uomega_get, hxf]; exact hu
  | vUnit => intro _; exact Typing.vUnit
  | vAlgAct hk => intro _; exact Typing.vAlgAct hk
  | vAlgPass => intro _; exact Typing.vAlgPass
  | vPair _ _ ih1 ih2 => intro S; exact Typing.vPair (ih1 S) (ih2 S)
  | vInl _ hk ih => intro S; exact Typing.vInl (ih S) hk
  | vInr _ hk ih => intro S; exact Typing.vInr (ih S) hk
  | vRoll _ ih => intro S; exact Typing.vRoll (ih S)
  | vLam hk hcl _ hdis hwa hwb ih =>
      intro S
      refine Typing.vLam hk (closureCtx_set_l0_uomega hcl S) ?_ hdis hwa hwb
      rw [ctxSetL0Uomega_extend, ctxSetL0Uomega_extend]
      exact ih (Fin.cases false _)
  | tVal _ ih => intro S; exact Typing.tVal (ih S)
  | tApp _ _ hup ih1 ih2 => intro S; exact Typing.tApp (ih1 S) (ih2 S) hup
  | tLet _ hk _ hdis hls hstr ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_shiftR, ← ctxSetL0Uomega_extend] at h2'
      have hres := Typing.tLet (ih1 S) hk h2' hdis hls hstr
      rw [ctxSetL0Uomega_popLocal] at hres
      exact hres
  | tSplit _ _ hdis2 hdis1 ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false (Fin.cases false S))
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2'
      exact Typing.tSplit (ih1 S) h2' hdis2 hdis1
  | tCase _ _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      have h3' := ih3 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2' h3'
      exact Typing.tCase (ih1 S) h2' h3' hdis1 hdis2
  | tFix _ ih => intro S; exact Typing.tFix (ih S)
  | tAbsurd _ hty hup ih =>
      intro S
      refine Typing.tAbsurd (ih S) ?_ ?_
      · intro w; cases hSw : S w <;> simp [ctxSetL0Uomega_get, hSw, hty w]
      · intro w; cases hSw : S w <;> simp [ctxSetL0Uomega_get, hSw]; exact hup w; rfl
  | tBorrowLocal hcan _ hdis hls hstr ih =>
      intro S
      rw [← ctxSetL0Uomega_popLocal]
      refine Typing.tBorrowLocal (canBorrow_setL0Uomega S _ _ _ hcan) ?_ hdis hls hstr
      rw [ctxSetL0Uomega_shiftR, ctxSetL0Uomega_addLoan, ctxSetL0Uomega_extend,
        ctxSetL0Uomega_extend, ← ty_setL0Uomega S _ _]
      exact ih (Fin.cases false S)
  | tBorrowOuter hwf hcan _ hdis ih =>
      intro S
      refine Typing.tBorrowOuter (wfAt_setL0Uomega S _ _ hwf)
        (canBorrow_setL0Uomega S _ _ _ hcan) ?_ hdis
      rw [ctxSetL0Uomega_addLoan, ctxSetL0Uomega_extend, ctxSetL0Uomega_extend,
        ← ty_setL0Uomega S _ _]
      exact ih (Fin.cases false S)
  | tNew hlow hk hw _ ih => intro S; exact Typing.tNew hlow hk hw (ih S)
  | tGet hup1 hup2 hk _ ih => intro S; exact Typing.tGet hup1 hup2 hk (ih S)
  | tReplace hk _ _ ih1 ih2 => intro S; exact Typing.tReplace hk (ih1 S) (ih2 S)
  | tReborrow hreg hsat hup hk _ ih => intro S; exact Typing.tReborrow hreg hsat hup hk (ih S)
  | tReborrowNested h1 h2 h3 h4 h5 hk _ ih => intro S; exact Typing.tReborrowNested h1 h2 h3 h4 h5 hk (ih S)
  | tToDyn _ ih => intro S; exact Typing.tToDyn (ih S)
  | tProjRefFst _ ih => intro S; exact Typing.tProjRefFst (ih S)
  | tProjRefSnd _ ih => intro S; exact Typing.tProjRefSnd (ih S)
  | tSplitRef _ _ hdis2 hdis1 ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false (Fin.cases false S))
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2'
      exact Typing.tSplitRef (ih1 S) h2' hdis2 hdis1
  | tCaseRef _ _ _ hdis1 hdis2 ih1 ih2 ih3 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      have h3' := ih3 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2' h3'
      exact Typing.tCaseRef (ih1 S) h2' h3' hdis1 hdis2
  | tWithAlgPass _ hle _ hdis ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2'
      exact Typing.tWithAlgPass (ih1 S) hle h2' hdis
  | tWithAlgAct hproto _ hle hup _ hdis hls hstr ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_shiftR, ← ctxSetL0Uomega_extend] at h2'
      have hres := Typing.tWithAlgAct hproto (ih1 S) hle hup h2' hdis hls hstr
      rw [ctxSetL0Uomega_popLocal] at hres
      exact hres
  | tUnroll _ _ hdis ih1 ih2 =>
      intro S
      have h2' := ih2 (Fin.cases false S)
      rw [← ctxSetL0Uomega_extend, ← ctxSetL0Uomega_extend] at h2'
      exact Typing.tUnroll (ih1 S) h2' hdis
  | tResume hproto hres hdelta hobl hup _ _ ih1 ih2 =>
      intro S; exact Typing.tResume hproto hres hdelta hobl hup (ih1 S) (ih2 S)
  | tSub _ hle ih =>
      intro S
      refine Typing.tSub (ih S) ?_
      intro w
      cases hSw : S w
      · simp [ctxSetL0Uomega_get, hSw]; exact hle w
      · simp [ctxSetL0Uomega_get, hSw]; exact ⟨(hle w).1, (hle w).2.1, mod_le_refl _⟩

end Irinquia.Proofs
