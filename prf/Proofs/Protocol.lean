import ProtocolSpec

/-!
# Bipartite protocol metatheory

`ProtocolSpec.lean` fixes the operational reading of a bipartite protocol schema: polarities
(`Side`), configurations (`PState`), steps and runs (`ProtoStep`/`ProtoRun`), the nested
`with-alg` configuration machine (`ProtoCfg`/`CfgStep`/`CfgRun`), the run-length parity
(`parity`) and the branch merge (`Branch`/`mergeTwo`/`mergeAll`).

This file proves the metatheory of that specification and defines nothing new:

* **Polarity alternation** — the single transition `fire` moves to the opposite side by
  construction, so along any run the side is determined by the parity of the run length
  (`run_side_parity`), a configuration never steps to itself (`no_self_fire`), and every
  cycle has even length (`cycle_parity`).
* **Progress / deadlock freedom** — a configuration has a successor exactly when it has a
  *continuing* action (`step_iff_exists_fire`); a configuration whose actions all abort is
  terminal.  Consequently every non-`abort-only` state is progressive
  (`exists_succ_of_continuing`), and runs are deterministic.
* **Nested `with-alg` deprivation and restoration** — entering then leaving restores the
  enclosing configuration (`leave_enter`), entries are LIFO, and the suspended row is
  *frozen*: no number of steps of the active instance can change it (`run_row_frozen`).
* **Cleanup obligations travel with the state** and are restored verbatim by `leave`
  (`leave_enter_oblig`): a nested scope cannot launder the enclosing obligation.
* **Branch merge with `Bot`** — a `bot` branch is *ignored* (`mergeAll_bot_cons`), and a live
  result can only name a state that some live branch already named (`mergeAll_sound`), so
  merging never fabricates a continuation.
-/

namespace Irinquia.Proofs

/-! ### Polarity basics -/

theorem flip_flip (s : Side) : s.flip.flip = s := by cases s <;> rfl

theorem flip_ne (s : Side) : s.flip ≠ s := by cases s <;> intro h <;> cases h


variable {proto : ProtoSchema T}


/-! ## 2. Polarity alternation -/

theorem fire_side (s : PState proto) (a : PState.Action s) (s' : PState proto)
    (h : PState.fire s a = some s') : s'.side = s.side.flip := by
  cases a with
  | primal a =>
      simp only [PState.fire] at h
      split at h
      · cases h; rfl
      · cases h
  | dual b =>
      simp only [PState.fire] at h
      split at h
      · cases h; rfl
      · cases h


/-- Every protocol step flips the polarity. -/
theorem step_side {s s' : PState proto} (h : ProtoStep proto s s') :
    s'.side = s.side.flip := by
  cases h with
  | mk hfire => exact fire_side _ _ _ hfire


/-- No configuration steps to itself. -/
theorem no_self_fire (s : PState proto) (a : PState.Action s) :
    PState.fire s a ≠ some s := by
  intro h
  exact flip_ne s.side (fire_side s a s h).symm


theorem no_self_step (s : PState proto) : ¬ ProtoStep proto s s := by
  intro h
  have hflip := step_side h
  exact flip_ne s.side hflip.symm


theorem parity_succ (k : Nat) : parity (k + 1) = !parity k := rfl


theorem parity_succ_succ (k : Nat) : parity (k + 2) = parity k := by
  rw [show k + 2 = k + 1 + 1 from rfl, parity_succ, parity_succ]
  cases parity k <;> rfl


/-- **Polarity alternation invariant**: the side reached by a run of length `k` is the initial
    side flipped exactly when `k` is odd. -/
theorem run_side_parity {k : Nat} {s t : PState proto} (h : ProtoRun proto k s t) :
    t.side = if parity k then s.side.flip else s.side := by
  induction h with
  | zero => simp [parity]
  | succ hstep _ ih =>
      rw [ih, parity_succ, step_side hstep]
      cases parity _ <;> simp [flip_flip]


/-- Two runs of the same length from the same configuration have the same side. -/
theorem run_side_det {k : Nat} {s t u : PState proto}
    (h1 : ProtoRun proto k s t) (h2 : ProtoRun proto k s u) : t.side = u.side := by
  rw [run_side_parity h1, run_side_parity h2]


/-- **Every cycle has even length**: a configuration can only return to its own side after an
    even number of steps, and in particular cannot return to itself in one step. -/
theorem cycle_parity {k : Nat} {s : PState proto} (h : ProtoRun proto k s s) :
    parity k = false := by
  have hside := run_side_parity h
  cases hpar : parity k with
  | false => rfl
  | true =>
      simp only [hpar] at hside
      exact absurd hside.symm (flip_ne s.side)


/-! ## 3. Progress, deadlock freedom and determinism -/

theorem step_iff_exists_fire {s s' : PState proto} :
    ProtoStep proto s s' ↔ ∃ a : PState.Action s, PState.fire s a = some s' :=
  ⟨fun h => by cases h with | mk hf => exact ⟨_, hf⟩, fun ⟨a, ha⟩ => .mk ha⟩


theorem exists_step_iff_hasStep (s : PState proto) :
    (∃ s', ProtoStep proto s s') ↔ PState.HasStep s := by
  constructor
  · rintro ⟨s', h⟩
    rw [step_iff_exists_fire] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [ha]; rfl⟩
  · rintro ⟨a, ha⟩
    cases hf : PState.fire s a with
    | none => rw [hf] at ha; cases ha
    | some s' => exact ⟨s', .mk hf⟩


/-- A stuck configuration has no continuing action. -/
theorem abortOnly_of_no_step {s : PState proto} (h : ¬ ∃ s', ProtoStep proto s s') :
    PState.AbortOnly s := by
  intro a
  cases hf : PState.fire s a with
  | none => rfl
  | some s' => exact absurd ⟨s', .mk hf⟩ h


/-- A configuration with a continuing action is progressive. -/
theorem exists_succ_of_continuing {s : PState proto} (h : PState.HasStep s) :
    ∃ s', ProtoStep proto s s' :=
  (exists_step_iff_hasStep s).mpr h


/-- **Deadlock freedom**: a configuration is stuck exactly when all of its actions abort. -/
theorem terminal_iff_abortOnly (s : PState proto) :
    (¬ ∃ s', ProtoStep proto s s') ↔ PState.AbortOnly s :=
  ⟨abortOnly_of_no_step, fun h => by
    rintro ⟨s', hstep⟩
    obtain ⟨a, ha⟩ := step_iff_exists_fire.mp hstep
    rw [h a] at ha
    cases ha⟩


/-- **Transition determinism**: the successor is a function of the fired action. -/
theorem fire_det {s : PState proto} {a : PState.Action s} {s' s'' : PState proto}
    (h1 : PState.fire s a = some s') (h2 : PState.fire s a = some s'') : s' = s'' := by
  rw [h1] at h2
  cases h2
  rfl


/-- Appending a step to a run. -/
theorem run_snoc {k : Nat} {s t u : PState proto} (h : ProtoRun proto k s t)
    (hstep : ProtoStep proto t u) : ProtoRun proto (k + 1) s u := by
  induction h with
  | zero => exact .succ hstep .zero
  | succ h0 _ ih => exact .succ h0 (ih hstep)


/-- The *restoration law*: entering and then leaving a nested scope returns the exact enclosing
    configuration. -/
theorem leave_enter (c : ProtoCfg proto) (s0 : PState proto) :
    leave (enter c s0) = some c := rfl


/-- Two nested entries are restored in LIFO order. -/
theorem leave_enter_enter (c : ProtoCfg proto) (s0 s1 : PState proto) :
    leave (enter (enter c s0) s1) = some (enter c s0) := rfl


/-- A configuration with an empty row cannot be left. -/
theorem leave_none_iff (c : ProtoCfg proto) : leave c = none ↔ c.row = [] := by
  cases c with
  | mk cur row =>
      cases row with
      | nil => simp [leave]
      | cons s rest => simp [leave]


theorem row_enter (c : ProtoCfg proto) (s0 : PState proto) :
    (enter c s0).row = c.cur :: c.row := rfl


theorem row_length_enter (c : ProtoCfg proto) (s0 : PState proto) :
    (enter c s0).row.length = c.row.length + 1 := rfl


/-- **Deprivation is total**: while a nested instance is active, the suspended configurations
    cannot step — every step is a step of the active instance. -/
theorem cfgStep_row {c c' : ProtoCfg proto} (h : CfgStep proto c c') : c'.row = c.row := by
  cases h with | mk _ => rfl


/-- **The suspension stack is frozen under any number of steps** — this is what makes nested
    `with-alg` scopes *deprive* their enclosing protocol instances of any transition. -/
theorem run_row_frozen {k : Nat} {c c' : ProtoCfg proto} (h : CfgRun proto k c c') :
    c'.row = c.row := by
  induction h with
  | zero => rfl
  | succ hstep _ ih => rw [ih, cfgStep_row hstep]


/-- The active instance keeps alternating polarity inside a nested scope. -/
theorem cfgStep_side_cur {c c' : ProtoCfg proto} (h : CfgStep proto c c') :
    c'.cur.side = c.cur.side.flip := by
  cases h with | mk hf => exact fire_side _ _ _ hf


/-- Cleanup obligations travel with the active configuration across a step. -/
theorem cfgStep_oblig {c c' : ProtoCfg proto} (h : CfgStep proto c c') :
    ∃ a : PState.Action c.cur, PState.fire c.cur a = some c'.cur := by
  cases h with | mk hf => exact ⟨_, hf⟩


/-- **Restoration keeps the obligation**: leaving a nested scope restores the enclosing
    configuration together with its cleanup obligation, so a nested `with-alg` can neither
    launder nor duplicate it. -/
theorem leave_enter_oblig (c : ProtoCfg proto) (s0 : PState proto) :
    (leave (enter c s0)).map (fun c' => c'.cur.oblig) = some c.cur.oblig := rfl


theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  induction a generalizing b with
  | zero => cases b with
    | zero => rfl
    | succ b => rfl
  | succ a ih =>
      cases b with
      | zero => rfl
      | succ b => exact ih b


theorem sameState_comm (s t : PState proto) : sameState s t = sameState t s := by
  cases s <;> cases t <;> simp only [sameState] <;> exact nat_beq_comm _ _


theorem sameState_refl : ∀ (s : PState proto), sameState s s = true
  | .primal _ => Nat.beq_eq.mpr rfl
  | .dual _ => Nat.beq_eq.mpr rfl


theorem sameState_eq {s t : PState proto} (h : sameState s t = true) : s = t := by
  cases s with
  | primal q =>
      cases t with
      | primal q' =>
          have hv : q.val = q'.val := Nat.beq_eq.mp h
          exact congrArg _ (Fin.ext hv)
      | dual q' => cases h
  | dual q =>
      cases t with
      | primal q' => cases h
      | dual q' =>
          have hv : q.val = q'.val := Nat.beq_eq.mp h
          exact congrArg _ (Fin.ext hv)


theorem mergeTwo_bot_left (b : Branch proto) : mergeTwo .bot b = some b := by cases b <;> rfl


theorem mergeTwo_bot_right (b : Branch proto) : mergeTwo b .bot = some b := by
  cases b <;> rfl


theorem mergeTwo_live_true {s t : PState proto} (h : sameState s t = true) :
    mergeTwo (.live s) (.live t) = some (.live s) := by
  simp only [mergeTwo, h]


theorem mergeTwo_live_false {s t : PState proto} (h : sameState s t = false) :
    mergeTwo (.live s) (.live t) = none := by
  simp only [mergeTwo, h]


/-- **A `Bot` branch is ignored by the merge.** -/
theorem mergeAll_bot_cons (l : List (Branch proto)) :
    mergeAll (.bot :: l) = mergeAll l := by
  cases h : mergeAll l with
  | none => simp only [mergeAll, h, Option.bind]
  | some c => cases c <;> simp only [mergeAll, h, Option.bind, mergeTwo_bot_left]


theorem mergeAll_nil : mergeAll ([] : List (Branch proto)) = some .bot := rfl


theorem mergeAll_singleton (b : Branch proto) : mergeAll [b] = some b := by
  cases b with
  | bot => rfl
  | live s =>
      show mergeTwo (.live s) .bot = some (.live s)
      exact mergeTwo_bot_right _


/-- A merge that yields `bot` has only `bot` branches. -/
theorem mergeAll_bot_all {l : List (Branch proto)}
    (h : mergeAll l = some .bot) : ∀ b ∈ l, b = .bot := by
  induction l with
  | nil => intro b hb; simp at hb
  | cons b rest ih =>
      cases b with
      | bot =>
          rw [mergeAll_bot_cons] at h
          intro b' hb
          rcases List.mem_cons.mp hb with rfl | hmem
          · rfl
          · exact ih h b' hmem
      | live t =>
          intro b' hb
          cases hr : mergeAll rest with
          | none => rw [mergeAll, hr] at h; cases h
          | some c =>
              cases c with
              | bot =>
                  rw [mergeAll, hr] at h
                  rw [Option.bind_some, mergeTwo_bot_right] at h
                  cases h
              | live u =>
                  rw [mergeAll, hr] at h
                  rw [Option.bind_some] at h
                  cases hs : sameState t u with
                  | true => rw [mergeTwo_live_true hs] at h; cases h
                  | false => rw [mergeTwo_live_false hs] at h; cases h


/-- **Merging never fabricates a continuation**: a live result can only name a configuration
    that some live branch already named. -/
theorem mergeAll_sound {l : List (Branch proto)} {s : PState proto}
    (h : mergeAll l = some (.live s)) : ∀ b ∈ l, b = .bot ∨ b = .live s := by
  induction l with
  | nil => simp only [mergeAll, Option.some.injEq] at h; cases h
  | cons b rest ih =>
      intro b' hb
      cases b with
      | bot =>
          rw [mergeAll_bot_cons] at h
          rcases List.mem_cons.mp hb with rfl | hmem
          · exact Or.inl rfl
          · exact ih h b' hmem
      | live t =>
          cases hr : mergeAll rest with
          | none => rw [mergeAll, hr] at h; cases h
          | some c =>
              cases c with
              | bot =>
                  simp only [mergeAll, hr, Option.bind_some, mergeTwo_bot_right,
                    Option.some.injEq] at h
                  cases h
                  rcases List.mem_cons.mp hb with rfl | hmem
                  · exact Or.inr rfl
                  · rw [mergeAll_bot_all hr b' hmem]
                    exact Or.inl rfl
              | live u =>
                  rw [mergeAll, hr] at h
                  rw [Option.bind_some] at h
                  cases hs : sameState t u with
                  | true =>
                      rw [mergeTwo_live_true hs] at h
                      have hts : s = t := by cases h; rfl
                      have hu : u = t := (sameState_eq hs).symm
                      rw [hu] at hr
                      rw [hts] at ih ⊢
                      rcases List.mem_cons.mp hb with rfl | hmem
                      · exact Or.inr rfl
                      · exact ih hr b' hmem
                  | false => rw [mergeTwo_live_false hs] at h; cases h


/-- A live merge keeps the rejoining configuration of the live branch it came from. -/
theorem mergeTwo_live_bot (s : PState proto) :
    mergeTwo (.live s) .bot = some (.live s) := rfl


theorem mergeTwo_agree {b1 b2 : Branch proto} {s : PState proto}
    (h : mergeTwo b1 b2 = some (.live s)) :
    (b1 = .bot ∧ b2 = .live s) ∨ (b1 = .live s ∧ b2 = .bot) ∨
      (b1 = .live s ∧ b2 = .live s) := by
  cases b1 with
  | bot =>
      rw [mergeTwo_bot_left] at h
      cases h
      exact Or.inl ⟨rfl, rfl⟩
  | live t =>
      cases b2 with
      | bot =>
          rw [mergeTwo_bot_right] at h
          cases h
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | live u =>
          cases hs : sameState t u with
          | true =>
              rw [mergeTwo_live_true hs] at h
              have hts : s = t := by cases h; rfl
              have hu : u = t := (sameState_eq hs).symm
              rw [hts, hu]
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | false =>
              rw [mergeTwo_live_false hs] at h
              cases h

end Irinquia.Proofs
