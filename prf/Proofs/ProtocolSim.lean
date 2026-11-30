/-
  Protocol simulation: every CEK machine step preserves the `ConfigMatchesProto` relation
  between a `ProtoCfg` (`ProtocolSpec`) and a running machine state (`Semantics` /
  `ConfigTypingLinCov`).

  The module is proof-only.  It provides

  * the *state polymorphism* of values in `TermProtoOk` together with its closure under
    renaming and substitution (this is what makes the substituted control expressions of
    `letBind`, `appBeta`, `caseInl`, … replay),
  * the stack composition and prompt-shape lemmas for `StackProtoOk`,
  * the store lemmas for `storeFree` / `storeUpdate` / store append, and
  * the single-step simulation `step_simulates_proto` with its reflexive-transitive closure
    `stepStar_simulates_proto`.
-/
import Semantics
import LinearSpec
import Proofs.MainSoundness
import Proofs.Protocol

set_option linter.unusedVariables false

namespace Irinquia.Proofs

/-! ## 1. State polymorphism of values

`TermProtoOk proto s v (.live s)` says that the value `v` is protocol-neutral when run from
the active state `s`.  Values carry no active `capture`/`resume`, so the statement is really
independent of `s`: this is what lets a value produced under one protocol state be used under
another (continuation resume, prompt return, …). -/

theorem termProtoOk_val_poly {proto : ProtoSchema (Ty 0 0)} :
    ∀ {n : Nat} (v : EVal n) (st : PState proto),
      TermProtoOk proto st v (.live st) → ∀ st' : PState proto, TermProtoOk proto st' v (.live st')
  | _, .var _, _, _, st' => .var
  | n, .unit, _, _, st' => .unit (n := n)
  | n, .loc _, _, _, st' => .loc (n := n)
  | n, .algPass, _, _, st' => .algPass (n := n)
  | n, .algAct, _, _, st' => .algAct (n := n)
  | n, .contP _, _, _, st' => .contP (n := n)
  | n, .contD _, _, _, st' => .contD (n := n)
  | n, .lam _, _, h, st' => by cases h with | lam hb => exact .lam (n := n) hb
  | n, .recLam _, _, h, st' => by cases h with | recLam hb => exact .recLam (n := n) hb
  | n, .pair v1 v2, st, h, st' => by
      cases h with
      | pair h1 h2 =>
          exact .pair (n := n) (termProtoOk_val_poly v1 st h1 st')
            (termProtoOk_val_poly v2 st h2 st')
  | n, .inl v, st, h, st' => by
      cases h with | inl h1 => exact .inl (n := n) (termProtoOk_val_poly v st h1 st')
  | n, .inr v, st, h, st' => by
      cases h with | inr h1 => exact .inr (n := n) (termProtoOk_val_poly v st h1 st')
  | n, .roll v, st, h, st' => by
      cases h with | roll h1 => exact .roll (n := n) (termProtoOk_val_poly v st h1 st')

/-! ## 2. Renaming and substitution

Both are structural on the term.  A binder body is substituted under `liftSub`, which maps
the bound variable to `.var 0` and every other index to a `Fin.succ`-renaming of the
substituted value, so the substitution needs the renaming lemma for *polymorphic* terms. -/

theorem termProtoOk_ren {proto : ProtoSchema (Ty 0 0)} :
    ∀ {n k : Nat} (ρ : Fin n → Fin k) {s : TermSort} (t : ETerm s n) {st : PState proto}
      {b : Branch proto},
      TermProtoOk proto st t b → TermProtoOk proto st (renETerm ρ t) b
  | _, k, ρ, _, .var idx, _, _, h => by cases h with | var => exact .var (x := ρ idx)
  | _, k, _, _, .unit, _, _, h => by cases h with | unit => exact .unit (n := k)
  | _, k, _, _, .loc _, _, _, h => by cases h with | loc => exact .loc (n := k)
  | _, k, _, _, .algPass, _, _, h => by cases h with | algPass => exact .algPass (n := k)
  | _, k, _, _, .algAct, _, _, h => by cases h with | algAct => exact .algAct (n := k)
  | _, k, _, _, .contP _, _, _, h => by cases h with | contP => exact .contP (n := k)
  | _, k, _, _, .contD _, _, _, h => by cases h with | contD => exact .contD (n := k)
  | _, k, _, _, .allocLin _, _, _, h => by cases h with | allocLin => exact .allocLin (n := k)
  | _, k, _, _, .capture, _, _, h => by cases h with | capture hfire => exact .capture (n := k) hfire
  | _, k, ρ, _, .lam e, _, _, h => by
      cases h with
      | lam hb => exact .lam (n := k) (fun s' => termProtoOk_ren (liftRen ρ) e (hb s'))
  | _, k, ρ, _, .recLam e, _, _, h => by
      cases h with
      | recLam hb => exact .recLam (n := k) (fun s' => termProtoOk_ren (liftRen ρ) e (hb s'))
  | _, k, ρ, _, .pair v1 v2, _, _, h => by
      cases h with
      | pair h1 h2 =>
          exact .pair (n := k) (termProtoOk_ren ρ v1 h1) (termProtoOk_ren ρ v2 h2)
  | _, k, ρ, _, .inl v, _, _, h => by
      cases h with | inl h1 => exact .inl (n := k) (termProtoOk_ren ρ v h1)
  | _, k, ρ, _, .inr v, _, _, h => by
      cases h with | inr h1 => exact .inr (n := k) (termProtoOk_ren ρ v h1)
  | _, k, ρ, _, .roll v, _, _, h => by
      cases h with | roll h1 => exact .roll (n := k) (termProtoOk_ren ρ v h1)
  | _, k, ρ, _, .val v, _, _, h => by
      cases h with | val h1 => exact .val (n := k) (termProtoOk_ren ρ v h1)
  | _, k, ρ, _, .app v1 v2, _, _, h => by
      cases h with
      | app h1 h2 => exact .app (n := k) (termProtoOk_ren ρ v1 h1) (termProtoOk_ren ρ v2 h2)
  | _, k, ρ, _, .letReg e1 e2, _, _, h => by
      cases h with
      | letRegLive h1 h2 =>
          exact .letRegLive (n := k) (termProtoOk_ren ρ e1 h1) (termProtoOk_ren (liftRen ρ) e2 h2)
      | letRegBot h1 => exact .letRegBot (n := k) (termProtoOk_ren ρ e1 h1)
  | _, k, ρ, _, .split v e, _, _, h => by
      cases h with
      | split hv he =>
          exact .split (n := k) (termProtoOk_ren ρ v hv) (termProtoOk_ren (liftRen (liftRen ρ)) e he)
  | _, k, ρ, _, .case v e1 e2, _, _, h => by
      cases h with
      | case hv h1 h2 hm =>
          exact .case (n := k) (termProtoOk_ren ρ v hv) (termProtoOk_ren (liftRen ρ) e1 h1)
            (termProtoOk_ren (liftRen ρ) e2 h2) hm
  | _, k, ρ, _, .unroll v e, _, _, h => by
      cases h with
      | unroll hv he =>
          exact .unroll (n := k) (termProtoOk_ren ρ v hv) (termProtoOk_ren (liftRen ρ) e he)
  | _, k, ρ, _, .fix v, _, _, h => by
      cases h with | fix hv => exact .fix (n := k) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .absurd v, _, _, h => by
      cases h with | absurd hv => exact .absurd (n := k) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .borReg x e, _, _, h => by
      cases h with | borReg he => exact .borReg (n := k) (termProtoOk_ren (liftRen ρ) e he)
  | _, k, ρ, _, .refNew _ v, _, _, h => by
      cases h with | refNew hv => exact .refNew (n := k) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .get v, _, _, h => by
      cases h with | get hv => exact .get (n := k) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .replace v1 v2, _, _, h => by
      cases h with
      | replace h1 h2 => exact .replace (n := k) (termProtoOk_ren ρ v1 h1) (termProtoOk_ren ρ v2 h2)
  | _, k, ρ, _, .projRef _ v, _, _, h => by
      cases h with | projRef hv => exact .projRef (n := k) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .withAlgPass v e, _, _, h => by
      cases h with
      | withAlgPass hv he =>
          exact .withAlgPass (n := k) (termProtoOk_ren ρ v hv) (termProtoOk_ren (liftRen ρ) e he)
  | _, k, ρ, _, .withAlgAct v e, _, _, h => by
      cases h with
      | withAlgAct hv he =>
          exact .withAlgAct (n := k) (termProtoOk_ren ρ v hv) (termProtoOk_ren (liftRen ρ) e he)
  | _, k, ρ, _, .resume vK _ v, _, _, h => by
      cases h with
      | resume hres hfire hK hv =>
          exact .resume (n := k) hres hfire (termProtoOk_ren ρ vK hK) (termProtoOk_ren ρ v hv)
  | _, k, ρ, _, .consumeLin v, _, _, h => by
      cases h with | consumeLin hv => exact .consumeLin (n := k) (termProtoOk_ren ρ v hv)

theorem liftSub_poly {proto : ProtoSchema (Ty 0 0)} {n m : Nat} {τ : Fin n → EVal m}
    (hτ : ∀ (x : Fin n) (st : PState proto), TermProtoOk proto st (τ x) (.live st)) :
    ∀ (y : Fin (n + 1)) (st : PState proto), TermProtoOk proto st (liftSub τ y) (.live st) := by
  intro y st
  cases y using Fin.cases with
  | zero => exact .var
  | succ i => exact termProtoOk_ren Fin.succ (τ i) (hτ i st)

theorem termProtoOk_subETerm {proto : ProtoSchema (Ty 0 0)} :
    ∀ {n m : Nat} (τ : Fin n → EVal m),
      (∀ (x : Fin n) (st : PState proto), TermProtoOk proto st (τ x) (.live st)) →
      ∀ {s : TermSort} (t : ETerm s n) {st : PState proto} {b : Branch proto},
        TermProtoOk proto st t b → TermProtoOk proto st (subETerm τ t) b
  | _, _, τ, hτ, _, .var x, _, _, h => by cases h with | var => exact hτ x _
  | _, m, _, _, _, .unit, _, _, h => by cases h with | unit => exact .unit (n := m)
  | _, m, _, _, _, .loc _, _, _, h => by cases h with | loc => exact .loc (n := m)
  | _, m, _, _, _, .algPass, _, _, h => by cases h with | algPass => exact .algPass (n := m)
  | _, m, _, _, _, .algAct, _, _, h => by cases h with | algAct => exact .algAct (n := m)
  | _, m, _, _, _, .contP _, _, _, h => by cases h with | contP => exact .contP (n := m)
  | _, m, _, _, _, .contD _, _, _, h => by cases h with | contD => exact .contD (n := m)
  | _, m, _, _, _, .allocLin _, _, _, h => by cases h with | allocLin => exact .allocLin (n := m)
  | _, m, _, _, _, .capture, _, _, h => by cases h with | capture hfire => exact .capture (n := m) hfire
  | _, m, τ, hτ, _, .lam e, _, _, h => by
      cases h with
      | lam hb =>
          exact .lam (n := m)
            (fun st' => termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e (hb st'))
  | _, m, τ, hτ, _, .recLam e, _, _, h => by
      cases h with
      | recLam hb =>
          exact .recLam (n := m)
            (fun st' => termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e (hb st'))
  | _, m, τ, hτ, _, .pair v1 v2, _, _, h => by
      cases h with
      | pair h1 h2 =>
          exact .pair (n := m) (termProtoOk_subETerm τ hτ v1 h1)
            (termProtoOk_subETerm τ hτ v2 h2)
  | _, m, τ, hτ, _, .inl v, _, _, h => by
      cases h with | inl h1 => exact .inl (n := m) (termProtoOk_subETerm τ hτ v h1)
  | _, m, τ, hτ, _, .inr v, _, _, h => by
      cases h with | inr h1 => exact .inr (n := m) (termProtoOk_subETerm τ hτ v h1)
  | _, m, τ, hτ, _, .roll v, _, _, h => by
      cases h with | roll h1 => exact .roll (n := m) (termProtoOk_subETerm τ hτ v h1)
  | _, m, τ, hτ, _, .val v, _, _, h => by
      cases h with | val h1 => exact .val (n := m) (termProtoOk_subETerm τ hτ v h1)
  | _, m, τ, hτ, _, .app v1 v2, _, _, h => by
      cases h with
      | app h1 h2 =>
          exact .app (n := m) (termProtoOk_subETerm τ hτ v1 h1) (termProtoOk_subETerm τ hτ v2 h2)
  | _, m, τ, hτ, _, .letReg e1 e2, _, _, h => by
      cases h with
      | letRegLive h1 h2 =>
          exact .letRegLive (n := m) (termProtoOk_subETerm τ hτ e1 h1)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e2 h2)
      | letRegBot h1 =>
          exact .letRegBot (n := m) (termProtoOk_subETerm τ hτ e1 h1)
  | _, m, τ, hτ, _, .split v e, _, _, h => by
      cases h with
      | split hv he =>
          exact .split (n := m) (termProtoOk_subETerm τ hτ v hv)
            (termProtoOk_subETerm (liftSub (liftSub τ)) (liftSub_poly (liftSub_poly hτ)) e he)
  | _, m, τ, hτ, _, .case v e1 e2, _, _, h => by
      cases h with
      | case hv h1 h2 hm =>
          exact .case (n := m) (termProtoOk_subETerm τ hτ v hv)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e1 h1)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e2 h2) hm
  | _, m, τ, hτ, _, .unroll v e, _, _, h => by
      cases h with
      | unroll hv he =>
          exact .unroll (n := m) (termProtoOk_subETerm τ hτ v hv)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e he)
  | _, m, τ, hτ, _, .fix v, _, _, h => by
      cases h with | fix hv => exact .fix (n := m) (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .absurd v, _, _, h => by
      cases h with | absurd hv => exact .absurd (n := m) (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .borReg x e, _, _, h => by
      cases h with
      | borReg he =>
          exact .letRegLive (n := m) (.val (hτ x _))
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e he)
  | _, m, τ, hτ, _, .refNew _ v, _, _, h => by
      cases h with | refNew hv => exact .refNew (n := m) (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .get v, _, _, h => by
      cases h with | get hv => exact .get (n := m) (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .replace v1 v2, _, _, h => by
      cases h with
      | replace h1 h2 =>
          exact .replace (n := m) (termProtoOk_subETerm τ hτ v1 h1)
            (termProtoOk_subETerm τ hτ v2 h2)
  | _, m, τ, hτ, _, .projRef _ v, _, _, h => by
      cases h with | projRef hv => exact .projRef (n := m) (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .withAlgPass v e, _, _, h => by
      cases h with
      | withAlgPass hv he =>
          exact .withAlgPass (n := m) (termProtoOk_subETerm τ hτ v hv)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e he)
  | _, m, τ, hτ, _, .withAlgAct v e, _, _, h => by
      cases h with
      | withAlgAct hv he =>
          exact .withAlgAct (n := m) (termProtoOk_subETerm τ hτ v hv)
            (termProtoOk_subETerm (liftSub τ) (liftSub_poly hτ) e he)
  | _, m, τ, hτ, _, .resume vK _ v, _, _, h => by
      cases h with
      | resume hres hfire hK hv =>
          exact .resume (n := m) hres hfire (termProtoOk_subETerm τ hτ vK hK)
            (termProtoOk_subETerm τ hτ v hv)
  | _, m, τ, hτ, _, .consumeLin v, _, _, h => by
      cases h with | consumeLin hv => exact .consumeLin (n := m) (termProtoOk_subETerm τ hτ v hv)

/-- Closed one-variable substitution: the substituted value is polymorphic (it is a value). -/
theorem termProtoOk_subst0 {proto : ProtoSchema (Ty 0 0)} {v : EVal 0} {e : EExpr 1}
    {st : PState proto} {b : Branch proto}
    (hv : TermProtoOk proto st v (.live st)) (he : TermProtoOk proto st e b) :
    TermProtoOk proto st (subst0 v e) b := by
  refine termProtoOk_subETerm (Fin.cases v Fin.elim0) ?_ e he
  intro x st'
  cases x using Fin.cases with
  | zero => exact termProtoOk_val_poly _ _ hv st'
  | succ i => exact absurd i.isLt (Nat.not_lt_zero i.val)

/-- Closed two-variable substitution. -/
theorem termProtoOk_subst00 {proto : ProtoSchema (Ty 0 0)} {v1 v2 : EVal 0} {e : EExpr 2}
    {st : PState proto} {b : Branch proto}
    (hv1 : TermProtoOk proto st v1 (.live st)) (hv2 : TermProtoOk proto st v2 (.live st))
    (he : TermProtoOk proto st e b) :
    TermProtoOk proto st (subst00 v1 v2 e) b := by
  refine termProtoOk_subETerm (Fin.cases v2 (Fin.cases v1 Fin.elim0)) ?_ e he
  intro x st'
  cases x using Fin.cases with
  | zero => exact termProtoOk_val_poly _ _ hv2 st'
  | succ i =>
      cases i using Fin.cases with
      | zero => exact termProtoOk_val_poly _ _ hv1 st'
      | succ j => exact absurd j.isLt (Nat.not_lt_zero j.val)



/-! ## 3. Stack shape and composition for `StackProtoOk` -/

theorem promptFrames_append : ∀ (A B : List Frame),
    promptFrames (A ++ B) = promptFrames A ++ promptFrames B
  | [], _ => rfl
  | .letCont _ :: A, B => promptFrames_append A B
  | .letMark _ :: A, B => promptFrames_append A B
  | .prompt _ :: A, B => by simp only [List.cons_append, promptFrames, promptFrames_append A B]

theorem promptFrames_contSplit_snd : ∀ F : List Frame,
    promptFrames (contSplit F).2 = promptFrames F
  | [] => rfl
  | .prompt _ :: _ => rfl
  | .letCont _ :: F => promptFrames_contSplit_snd F
  | .letMark _ :: F => promptFrames_contSplit_snd F

/-- A stack whose protocol row is empty carries no prompt frames. -/
theorem stackProtoOk_noPrompt {proto : ProtoSchema (Ty 0 0)} :
    ∀ {F : List Frame} {st : PState proto} {row : Row proto} {b : Branch proto},
      StackProtoOk proto F st row b → row = [] →
      ∀ {s1 : PState proto}, b = .live s1 → promptFrames F = []
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .letContLive (F := F0) _ hrest, he, _, heq =>
      stackProtoOk_noPrompt (F := F0) hrest he heq
  | _, _, _, _, .letContBot _, _, _, heq => by cases heq
  | _, _, _, _, .letMark (F := F0) hrest, he, _, heq =>
      stackProtoOk_noPrompt (F := F0) hrest he heq
  | _, _, _, _, .prompt _, he, _, _ => by cases he

/-- **Stack composition.**  A slice that starts and ends at the same protocol state and
    suspends nothing (`row = []`) can be spliced in front of any stack. -/
theorem stackProtoOk_app {proto : ProtoSchema (Ty 0 0)} :
    ∀ {A : List Frame} {st : PState proto} {row : Row proto} {b : Branch proto},
      StackProtoOk proto A st row b → row = [] →
      ∀ (s1 : PState proto), b = .live s1 →
      ∀ {B : List Frame} {row' : Row proto} {bOut : Branch proto},
        StackProtoOk proto B s1 row' bOut → StackProtoOk proto (A ++ B) st row' bOut
  | _, _, _, _, .nil, _, s1, heq, _, _, _, hB => by
      cases heq
      exact hB
  | _, _, _, _, .letContLive (F := F0) hterm hrest, he, s1, heq, _, _, _, hB =>
      .letContLive hterm (stackProtoOk_app (A := F0) hrest he s1 heq hB)
  | _, _, _, _, .letContBot _, _, _, heq, _, _, _, _ => by cases heq
  | _, _, _, _, .letMark (F := F0) hrest, he, s1, heq, _, _, _, hB =>
      .letMark (stackProtoOk_app (A := F0) hrest he s1 heq hB)
  | _, _, _, _, .prompt _, he, _, _, _, _, _, _ => by cases he

/-! ## 4. Continuation-table transports -/

theorem contMarkUsed_get :
    ∀ (K : List ContCell) (k j : Nat) (cell : ContCell),
      (contMarkUsed K k)[j]? = some cell →
      ∃ cell0 : ContCell, K[j]? = some cell0 ∧ cell.slice = cell0.slice
  | [], _, _, _, h => by simp [contMarkUsed] at h
  | c :: rest, 0, 0, cell, h => by
      simp only [contMarkUsed, List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨c, rfl, by rw [← h]⟩
  | c :: rest, 0, j + 1, cell, h => by
      simp only [contMarkUsed, List.getElem?_cons_succ] at h
      exact ⟨cell, by simpa using h, rfl⟩
  | c :: rest, k + 1, 0, cell, h => by
      simp only [contMarkUsed, List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨c, rfl, by rw [← h]⟩
  | c :: rest, k + 1, j + 1, cell, h => by
      obtain ⟨cell0, h0, hs⟩ := contMarkUsed_get rest k j cell (by simpa [contMarkUsed] using h)
      exact ⟨cell0, by simpa using h0, hs⟩

theorem contTableProtoOk_contMarkUsed {proto : ProtoSchema (Ty 0 0)} {K : List ContCell}
    (h : ContTableProtoOk proto K) (k : ContId) :
    ContTableProtoOk proto (contMarkUsed K k) := by
  intro j cell hj s
  obtain ⟨cell0, h0, hs⟩ := contMarkUsed_get K k j cell hj
  rw [hs]
  exact h j cell0 h0 s

theorem contTableProtoOk_contAlloc {proto : ProtoSchema (Ty 0 0)} {K : List ContCell}
    {slice : List Frame} (hK : ContTableProtoOk proto K)
    (hs : ∀ s : PState proto, StackProtoOk proto slice s [] (.live s)) :
    ContTableProtoOk proto (contAlloc K slice) := by
  intro j cell hj s
  rw [contAlloc, List.getElem?_append] at hj
  split at hj
  · exact hK j cell hj s
  · rw [List.getElem?_singleton] at hj
    split at hj
    · injection hj with h1
      subst h1
      exact hs s
    · exact absurd hj (by simp)

/-! ## 5. Store lemmas

`StoreProtoOk S` says that every payload stored in `S` is protocol-neutral.  The transitions
that touch the store (`letBind`, `withAlgActEnter`, `letExit`, `promptReturn`, `replace`,
`refNew`, `allocLin`, `consumeLin`) each preserve it, with the newly written payload supplied
by the control expression's own protocol neutrality. -/

/-- Reading a stored payload: every payload of a protocol-neutral store is protocol-neutral. -/
theorem storeProtoOk_lookup {proto : ProtoSchema (Ty 0 0)} {S : Store}
    (hS : StoreProtoOk proto S) {l : Loc} {v : EVal 0} (hL : storeLookup S l = .ok v) :
    ∀ s : PState proto, TermProtoOk proto s v (.live s) := by
  obtain ⟨cells, cell, hs, hc, hv⟩ := storeLookup_ok_inv hL
  subst hv
  exact hS l.regId l.cellId cells cell hs hc

theorem storeProtoOk_storeFree {proto : ProtoSchema (Ty 0 0)} {S : Store}
    (h : StoreProtoOk proto S) (i : Nat) : StoreProtoOk proto (storeFree S i) := by
  intro j c cells cell hs hc
  by_cases heq : i = j
  · simp [storeFree, List.getElem?_set, heq] at hs
  · rw [storeFree_getElem?_ne heq] at hs
    exact h j c cells cell hs hc

theorem storeProtoOk_append_empty {proto : ProtoSchema (Ty 0 0)} {S : Store}
    (h : StoreProtoOk proto S) : StoreProtoOk proto (S ++ [.active []]) := by
  intro j c cells cell hs hc
  by_cases hlt : j < S.length
  · rw [List.getElem?_append_left hlt] at hs
    exact h j c cells cell hs hc
  · by_cases heq : j = S.length
    · rw [heq] at hs
      rw [List.getElem?_append_right (Nat.le_refl _)] at hs
      simp at hs
      subst hs
      simp at hc
    · have hgt : S.length < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      have hlen : ([RegionState.active ([] : List RCell)]).length = 1 := rfl
      rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hs
      rw [List.getElem?_eq_none (by omega)] at hs
      cases hs

theorem storeProtoOk_storeUpdate {proto : ProtoSchema (Ty 0 0)} {S : Store} {l : Loc}
    {v : EVal 0} (h : StoreProtoOk proto S)
    (hv : ∀ s : PState proto, TermProtoOk proto s v (.live s)) :
    StoreProtoOk proto (storeUpdate S l v) := by
  intro j c cells cell hs hc
  unfold storeUpdate at hs
  cases hst : S[l.regId]? with
  | none => simp [hst] at hs; exact h j c cells cell hs hc
  | some r =>
      cases r with
      | freed => simp [hst] at hs; exact h j c cells cell hs hc
      | active cells0 =>
          rw [hst] at hs
          by_cases hreg : j = l.regId
          · rw [hreg] at hs
            by_cases hlt : l.regId < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              cases hcv : cells0[l.cellId]? with
              | none =>
                  have hw : RCell.withVal cells0 l.cellId v = cells0 := by
                    simp [RCell.withVal, hcv]
                  rw [hw] at hc
                  exact h l.regId c cells0 cell hst hc
              | some c0 =>
                  have hw : RCell.withVal cells0 l.cellId v =
                      cells0.set l.cellId { c0 with val := v } := by
                    simp [RCell.withVal, hcv]
                  rw [hw] at hc
                  by_cases hp : c = l.cellId
                  · rw [hp] at hc
                    rw [List.getElem?_set_self (list_getElem?_some_lt hcv)] at hc
                    simp at hc
                    subst hc
                    exact hv
                  · rw [List.getElem?_set_ne (Ne.symm hp)] at hc
                    exact h l.regId c cells0 cell hst hc
            · have hge : S.length ≤ l.regId := Nat.le_of_not_lt hlt
              have hnone :
                  (S.set l.regId
                    (RegionState.active (RCell.withVal cells0 l.cellId v)))[l.regId]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h j c cells cell hs hc

theorem storeProtoOk_storeConsumeLinear {proto : ProtoSchema (Ty 0 0)} {S : Store} {l : Loc}
    (h : StoreProtoOk proto S) : StoreProtoOk proto (storeConsumeLinear S l) := by
  intro j c cells cell hs hc
  unfold storeConsumeLinear at hs
  cases hst : S[l.regId]? with
  | none => simp [hst] at hs; exact h j c cells cell hs hc
  | some r =>
      cases r with
      | freed => simp [hst] at hs; exact h j c cells cell hs hc
      | active cells0 =>
          cases hcv : cells0[l.cellId]? with
          | none => simp [hst, hcv] at hs; exact h j c cells cell hs hc
          | some c0 =>
              simp only [hst, hcv] at hs
              by_cases hreg : j = l.regId
              · rw [hreg] at hs
                by_cases hlt : l.regId < S.length
                · rw [List.getElem?_set_self hlt] at hs
                  simp at hs
                  subst hs
                  by_cases hp : c = l.cellId
                  · rw [hp] at hc
                    rw [List.getElem?_set_self (list_getElem?_some_lt hcv)] at hc
                    simp at hc
                    subst hc
                    exact h l.regId l.cellId cells0 c0 hst hcv
                  · rw [List.getElem?_set_ne (Ne.symm hp)] at hc
                    exact h l.regId c cells0 cell hst hc
                · have hge : S.length ≤ l.regId := Nat.le_of_not_lt hlt
                  have hnone :
                      (S.set l.regId
                        (RegionState.active
                          (cells0.set l.cellId { c0 with consumed := true })))[l.regId]? = none := by
                    rw [List.getElem?_set]
                    simp [hge]
                  rw [hnone] at hs
                  cases hs
              · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
                exact h j c cells cell hs hc

theorem storeProtoOk_storeAllocLinear {proto : ProtoSchema (Ty 0 0)} {S : Store} {r : Nat}
    (h : StoreProtoOk proto S) : StoreProtoOk proto (storeAllocLinear S r) := by
  intro j c cells cell hs hc
  unfold storeAllocLinear at hs
  cases hst : S[r]? with
  | none => rw [hst] at hs; exact h j c cells cell hs hc
  | some rr =>
      cases rr with
      | freed => rw [hst] at hs; exact h j c cells cell hs hc
      | active cells0 =>
          rw [hst] at hs
          by_cases hreg : j = r
          · rw [hreg] at hs
            by_cases hlt : r < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              have hs0 : S[r]? = some (.active cells0) := hst
              by_cases hci : c = cells0.length
              · rw [hci] at hc
                rw [list_getElem?_append_singleton_self] at hc
                simp at hc
                subst hc
                exact fun s => .unit (n := 0)
              · rcases Nat.lt_or_ge c cells0.length with hltc | hge
                · rw [List.getElem?_append_left hltc] at hc
                  exact h r c cells0 cell hs0 hc
                · have hlen : ([linCell]).length = 1 := rfl
                  rw [List.getElem?_append_right hge, List.getElem?_eq_none (by omega)] at hc
                  cases hc
            · have hge : S.length ≤ r := Nat.le_of_not_lt hlt
              have hnone : (S.set r (RegionState.active (cells0 ++ [linCell])))[r]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h j c cells cell hs hc

theorem storeProtoOk_storeAllocRef {proto : ProtoSchema (Ty 0 0)} {S : Store} {r : Nat}
    {v : EVal 0} (h : StoreProtoOk proto S)
    (hv : ∀ s : PState proto, TermProtoOk proto s v (.live s)) :
    StoreProtoOk proto (storeAllocRef S r v) := by
  intro j c cells cell hs hc
  unfold storeAllocRef at hs
  cases hst : S[r]? with
  | none => rw [hst] at hs; exact h j c cells cell hs hc
  | some rr =>
      cases rr with
      | freed => rw [hst] at hs; exact h j c cells cell hs hc
      | active cells0 =>
          rw [hst] at hs
          by_cases hreg : j = r
          · rw [hreg] at hs
            by_cases hlt : r < S.length
            · rw [List.getElem?_set_self hlt] at hs
              simp at hs
              subst hs
              have hs0 : S[r]? = some (.active cells0) := hst
              by_cases hci : c = cells0.length
              · rw [hci] at hc
                rw [list_getElem?_append_singleton_self] at hc
                simp at hc
                subst hc
                exact hv
              · rcases Nat.lt_or_ge c cells0.length with hltc | hge
                · rw [List.getElem?_append_left hltc] at hc
                  exact h r c cells0 cell hs0 hc
                · have hlen : ([(refCell v)]).length = 1 := rfl
                  rw [List.getElem?_append_right hge, List.getElem?_eq_none (by omega)] at hc
                  cases hc
            · have hge : S.length ≤ r := Nat.le_of_not_lt hlt
              have hnone : (S.set r (RegionState.active (cells0 ++ [(refCell v)])))[r]? = none := by
                rw [List.getElem?_set]
                simp [hge]
              rw [hnone] at hs
              cases hs
          · rw [List.getElem?_set_ne (Ne.symm hreg)] at hs
            exact h j c cells cell hs hc

/-! ## 6. Auxiliary inversions -/

/-- The configuration typing carried by a matched configuration. -/
theorem linCov_of_matches {proto : ProtoSchema (Ty 0 0)} {pcfg : ProtoCfg proto}
    {st : MachineState} {b : RTy} (h : ConfigMatchesProto proto pcfg st b) :
    ConfigTypingLinCov st b := by
  cases h with
  | mk he hlin _ _ _ _ _ => exact hlin
  | captureMk hlin _ _ _ _ _ _ _ => exact hlin

/-- Invert the covered configuration typing of a non-`capture` state. -/
theorem linCov_running_inv {e : EExpr 0} {F : List Frame} {S : Store} {K : List ContCell}
    {b : RTy} (h : ConfigTypingLinCov (.running e F S K) b) (he : e ≠ .capture) :
    ∃ (ST : StoreTy) (bound : Nat) (a : RTy),
      bound ≤ ST.length ∧ RTyping ST bound RCtx.empty e a ∧ StackTyping ST bound F a b := by
  cases h with
  | mk => exact ⟨_, _, _, by assumption, by assumption, by assumption⟩
  | captureMk => exact absurd rfl he

/-- No typable erased term is `capture`: `RTyping` has no rule for it. -/
theorem rtyping_ne_capture {ST : StoreTy} {bound : Nat} {n : Nat} {Γ : RCtx n}
    {t : EExpr n} {a : RTy} (h : RTyping ST bound Γ t a) : t ≠ .capture := by
  intro hc
  subst hc
  cases h

/-- Substituting a value never turns a non-`capture` expression into `capture`. -/
theorem subst0_ne_capture {v : EVal 0} {e : EExpr 1} (he : e ≠ .capture) :
    subst0 v e ≠ .capture := by
  intro h
  cases e with
  | capture => exact he rfl
  | _ =>
      simp only [subst0, subETerm] at h
      cases h

/-- Substituting two values never turns a non-`capture` expression into `capture`. -/
theorem subst00_ne_capture {v1 v2 : EVal 0} {e : EExpr 2} (he : e ≠ .capture) :
    subst00 v1 v2 e ≠ .capture := by
  intro h
  cases e with
  | capture => exact he rfl
  | _ =>
      simp only [subst00, subETerm] at h
      cases h

/-- Merging a live branch on the left keeps the branch. -/
theorem mergeTwo_live_left {proto : ProtoSchema (Ty 0 0)} {s : PState proto}
    {b c : Branch proto} (h : mergeTwo (.live s) b = some c) : c = .live s := by
  cases b with
  | bot =>
      have h' : (Branch.live s) = c := by simpa [mergeTwo] using h
      exact h'.symm
  | live t =>
      by_cases hs : sameState s t
      · simp only [mergeTwo, hs] at h
        injection h with hc
        exact hc.symm
      · simp only [mergeTwo, hs] at h
        cases h

/-- Merging a live branch on the right keeps the branch. -/
theorem mergeTwo_live_right {proto : ProtoSchema (Ty 0 0)} {s : PState proto}
    {b c : Branch proto} (h : mergeTwo b (.live s) = some c) : c = .live s := by
  cases b with
  | bot =>
      have h' : (Branch.live s) = c := by simpa [mergeTwo] using h
      exact h'.symm
  | live t =>
      by_cases hs : sameState t s
      · simp only [mergeTwo, hs] at h
        injection h with hc
        rw [← hc, sameState_eq hs]
      · simp only [mergeTwo, hs] at h
        cases h

/-! ## 7. Head-shape helpers for the `capture`-free control expressions -/

theorem val_ne_capture {n : Nat} (v : EVal n) : (ETerm.val v : EExpr n) ≠ .capture :=
  fun h => nomatch h

theorem letReg_ne_capture {n : Nat} (e1 : EExpr n) (e2 : EExpr (n + 1)) :
    (ETerm.letReg e1 e2 : EExpr n) ≠ .capture :=
  fun h => nomatch h

/-! ## 8. Named inversions of the matching relation

`ConfigMatchesProto` hides the output branches `bOut`/`bEnd` (and, for a capture state, the
protocol states and the fired action) in implicit constructor arguments.  The two lemmas
below surface them with usable names. -/

theorem matches_mk_inv {proto : ProtoSchema (Ty 0 0)} {pcfg : ProtoCfg proto} {e : EExpr 0}
    {F : List Frame} {S : Store} {K : List ContCell} {b : RTy}
    (h : ConfigMatchesProto proto pcfg (.running e F S K) b) (he : e ≠ .capture) :
    ∃ (bOut bEnd : Branch proto),
      TermProtoOk proto pcfg.cur e bOut ∧
      (∀ s : PState proto, bOut = .live s → StackProtoOk proto F s pcfg.row bEnd) ∧
      pcfg.row.length = (promptFrames F).length ∧ StoreProtoOk proto S ∧
      ContTableProtoOk proto K := by
  cases h with
  | mk he' hlin hlen hterm hstack hstore hcont => exact ⟨_, _, hterm, hstack, hlen, hstore, hcont⟩
  | captureMk => exact absurd rfl he

theorem matches_capture_inv {proto : ProtoSchema (Ty 0 0)} {pcfg : ProtoCfg proto}
    {F : List Frame} {S : Store} {K : List ContCell} {b : RTy}
    (h : ConfigMatchesProto proto pcfg (.running (.capture) F S K) b) :
    ∃ (qP : Fin proto.nP) (a : Fin (proto.nActP qP)) (qD : Fin proto.nD) (bEnd : Branch proto),
      pcfg.cur = .primal qP ∧
      PState.fire (.primal qP) (.primal a) = some (.dual qD) ∧
      pcfg.row.length = (promptFrames F).length ∧
      (∀ s : PState proto, StackProtoOk proto (contSplit F).1 s [] (.live s)) ∧
      StackProtoOk proto (contSplit F).2 (.dual qD) pcfg.row bEnd ∧
      StoreProtoOk proto S ∧ ContTableProtoOk proto K := by
  cases h with
  | mk hne _ _ _ _ _ _ => exact absurd rfl hne
  | captureMk hlin hcur hfire hlen hsplit1 hsplit2 hstore hcont =>
      exact ⟨_, _, _, _, hcur, hfire, hlen, hsplit1, hsplit2, hstore, hcont⟩

/-- The slice parked at handle `k` is the slice of the cell `k` names. -/
theorem contSliceOf_eq {K : List ContCell} {k : ContId} {cell : ContCell}
    (h : K[k]? = some cell) : contSliceOf K k = cell.slice := by
  simp only [contSliceOf, h]

/-- A parked slice is prompt-free, so splicing it back does not change the prompt stack. -/
theorem promptFrames_contSliceOf {proto : ProtoSchema (Ty 0 0)} {K : List ContCell} {k : ContId}
    {cell : ContCell} (hcont : ContTableProtoOk proto K) (h : K[k]? = some cell) :
    promptFrames (contSliceOf K k) = [] := by
  rw [contSliceOf_eq h]
  exact stackProtoOk_noPrompt (hcont _ _ h (.primal proto.q0)) rfl rfl

/-- Invert the protocol reading of `.resume`. -/
theorem termProtoOk_resume_inv {proto : ProtoSchema (Ty 0 0)} {n : Nat} {st : PState proto}
    {vK v : EVal n} {beta : ActionId} {bOut : Branch proto}
    (h : TermProtoOk proto st (.resume vK beta v) bOut) :
    ∃ (qD : Fin proto.nD) (beta' : Fin (proto.nActD qD)) (qP : Fin proto.nP),
      st = .dual qD ∧ beta = beta'.val ∧ bOut = .live (.primal qP) ∧
      PState.fire (.dual qD) (.dual beta') = some (.primal qP) ∧
      TermProtoOk proto (.dual qD) vK (.live (.dual qD)) ∧
      TermProtoOk proto (.dual qD) v (.live (.dual qD)) := by
  cases h with
  | resume hres hfire hK hv => exact ⟨_, _, _, rfl, rfl, rfl, hfire, hK, hv⟩

/-- Invert `StackProtoOk` at a prompt frame. -/
theorem stackProtoOk_prompt_inv {proto : ProtoSchema (Ty 0 0)} {p : PromptId}
    {F : List Frame} {s : PState proto} {row : Row proto} {bOut : Branch proto}
    (h : StackProtoOk proto (.prompt p :: F) s row bOut) :
    ∃ (sOuter : PState proto) (row' : Row proto),
      row = sOuter :: row' ∧ StackProtoOk proto F sOuter row' bOut := by
  cases h with
  | prompt hrest => exact ⟨_, _, rfl, hrest⟩

/-- A stack whose protocol row starts at `s0` also starts at any state equal to `s0`. -/
theorem stack_for_live {proto : ProtoSchema (Ty 0 0)} {F : List Frame} {s0 : PState proto}
    {row : Row proto} {bEnd : Branch proto} (h : StackProtoOk proto F s0 row bEnd) :
    ∀ s : PState proto, (.live s0 : Branch proto) = .live s → StackProtoOk proto F s row bEnd := by
  intro s hs
  injection hs with hs
  subst hs
  exact h

/-! ## 9. One CEK step is one protocol simulation step -/

theorem step_simulates_proto {proto : ProtoSchema (Ty 0 0)}
    {pcfg : ProtoCfg proto} {st st' : MachineState} {b : RTy}
    (hmatch : ConfigMatchesProto proto pcfg st b)
    (hstep : Step st st') :
    ∃ pcfg' : ProtoCfg proto,
      ProtoSimStep proto pcfg pcfg' ∧ ConfigMatchesProto proto pcfg' st' b := by
  cases hmatch with
  | mk he hlin hlen hterm hstack hstore hcont =>
    obtain ⟨bOut, bEnd, hterm, hstack, hlen, hstore, hcont⟩ :=
      matches_mk_inv (ConfigMatchesProto.mk he hlin hlen hterm hstack hstore hcont) he
    obtain ⟨pcur, prow⟩ := pcfg
    have hlin' : ConfigTypingLinCov st' b := step_preservation_lin_cov hlin hstep
    obtain ⟨ST, bound, a, hbnd, hty, hstk⟩ := linCov_running_inv hlin he
    cases hstep with
    | letPush =>
        cases hterm with
        | letRegLive h1 h2 =>
            cases bOut with
            | bot =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live _) (bEnd := .bot) ?_ hlin' hlen h1 ?_
                    hstore hcont⟩
                · cases hty with
                  | rLetReg h1' _ _ _ _ => exact rtyping_ne_capture h1'
                · intro s hs
                  injection hs with hs
                  subst hs
                  exact .letContBot h2
            | live sEnd =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live _) (bEnd := bEnd) ?_ hlin' hlen h1 ?_
                    hstore hcont⟩
                · cases hty with
                  | rLetReg h1' _ _ _ _ => exact rtyping_ne_capture h1'
                · intro s hs
                  injection hs with hs
                  subst hs
                  exact .letContLive h2 (hstack sEnd rfl)
        | letRegBot h1 =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .bot) (bEnd := bEnd) ?_ hlin' hlen h1 ?_ hstore hcont⟩
            · cases hty with
              | rLetReg h1' _ _ _ _ => exact rtyping_ne_capture h1'
            · intro s hs
              cases hs
    | letBind =>
        cases hterm with
        | val hv =>
            have hstk' := hstack pcur rfl
            cases hstk' with
            | letContLive h2 h3 =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live _) (bEnd := bEnd)
                    (subst0_ne_capture (by
                      cases hstk with
                      | sLetCont _ _ h3 _ _ => exact rtyping_ne_capture h3)) hlin' hlen
                    (termProtoOk_subst0 hv h2) ?_ (storeProtoOk_append_empty hstore) hcont⟩
                intro s hs
                injection hs with hs
                subst hs
                exact .letMark h3
            | letContBot h2 =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .bot) (bEnd := .bot)
                    (subst0_ne_capture (by
                      cases hstk with
                      | sLetCont _ _ h3 _ _ => exact rtyping_ne_capture h3)) hlin' hlen
                    (termProtoOk_subst0 hv h2) ?_ (storeProtoOk_append_empty hstore) hcont⟩
                intro s hs
                cases hs
    | letExit _ =>
        cases hterm with
        | val hv =>
            have hstk' := hstack pcur rfl
            cases hstk' with
            | letMark h3 =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _)
                    hlin' hlen (.val hv) (stack_for_live h3) (storeProtoOk_storeFree hstore _) hcont⟩
    | appBeta =>
        cases hterm with
        | app hlam hv =>
            cases hlam with
            | lam hbody =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst0 hv (hbody pcur)) (stack_for_live (hstack pcur rfl)) hstore hcont⟩
                cases hty with
                | rApp h1 _ =>
                    cases h1 with
                    | rLam _ _ _ hb _ => exact subst0_ne_capture (rtyping_ne_capture hb)
    | appRecBeta =>
        cases hterm with
        | app hrec hv =>
            cases hrec with
            | recLam hbody =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd)
                    (letReg_ne_capture _ _) hlin' hlen ?_ (stack_for_live (hstack pcur rfl))
                    hstore hcont⟩
                exact .letRegLive (termProtoOk_subst0 (.recLam hbody) (hbody pcur))
                  (.app (TermProtoOk.var (s := pcur)) (termProtoOk_ren Fin.succ _ hv))
    | splitPair =>
        cases hterm with
        | split hpair he' =>
            cases hpair with
            | pair h1 h2 =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst00 h1 h2 he') hstack hstore hcont⟩
                cases hty with
                | rSplit _ hb _ => exact subst00_ne_capture (rtyping_ne_capture hb)
    | caseInl =>
        cases hterm with
        | case hv h1 h2 hm =>
            cases hv with
            | inl hv' =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst0 hv' h1)
                    (fun s hs => hstack s (mergeTwo_live_left (b := _) (hs ▸ hm))) hstore hcont⟩
                cases hty with
                | rCase _ hb _ _ _ => exact subst0_ne_capture (rtyping_ne_capture hb)
    | caseInr =>
        cases hterm with
        | case hv h1 h2 hm =>
            cases hv with
            | inr hv' =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst0 hv' h2)
                    (fun s hs => hstack s (mergeTwo_live_right (b := _) (hs ▸ hm))) hstore hcont⟩
                cases hty with
                | rCase _ _ hb _ _ => exact subst0_ne_capture (rtyping_ne_capture hb)
    | unrollRoll =>
        cases hterm with
        | unroll hv he' =>
            cases hv with
            | roll hv' =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst0 hv' he') hstack hstore hcont⟩
                cases hty with
                | rUnroll _ _ hb _ => exact subst0_ne_capture (rtyping_ne_capture hb)
    | projRefFst hlook =>
        cases hterm with
        | projRef _ =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (by
                  have hp := storeProtoOk_lookup hstore hlook pcur
                  cases hp with | pair h1 _ => exact h1))
                (stack_for_live (hstack pcur rfl)) hstore hcont⟩
    | projRefSnd hlook =>
        cases hterm with
        | projRef _ =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (by
                  have hp := storeProtoOk_lookup hstore hlook pcur
                  cases hp with | pair _ h2 => exact h2))
                (stack_for_live (hstack pcur rfl)) hstore hcont⟩
    | resumeContD hKcell _ =>
        obtain ⟨qD, betaF, qP, rfl, rfl, rfl, hfire, _hK, hv⟩ := termProtoOk_resume_inv hterm
        refine ⟨⟨.primal qP, prow⟩,
          ProtoSimStep.step (CfgStep.mk (c := ⟨.dual qD, prow⟩) hfire), ?_⟩
        refine ConfigMatchesProto.mk (pcfg := ⟨.primal qP, prow⟩) (bOut := .live (.primal qP)) (bEnd := bEnd)
          (val_ne_capture _) hlin' ?_
          (.val (termProtoOk_val_poly _ (.dual qD) hv (.primal qP))) ?_ hstore
          (contTableProtoOk_contMarkUsed hcont _)
        · rw [promptFrames_append, promptFrames_contSliceOf hcont hKcell, List.nil_append]
          exact hlen
        · intro s hs
          injection hs with hs
          subst hs
          rw [contSliceOf_eq hKcell]
          exact stackProtoOk_app (hcont _ _ hKcell (.primal qP)) rfl _ rfl (hstack _ rfl)
    | resumeReentered _ _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | resumeDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | captureOk => exact absurd rfl he
    | getOk hlook =>
        cases hterm with
        | get _ =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (storeProtoOk_lookup hstore hlook pcur)) (stack_for_live (hstack pcur rfl)) hstore hcont⟩
    | getDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | replaceOk hlook =>
        cases hterm with
        | replace _ hvNew =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (storeProtoOk_lookup hstore hlook pcur)) (stack_for_live (hstack pcur rfl))
                (storeProtoOk_storeUpdate hstore (fun s => termProtoOk_val_poly _ pcur hvNew s)) hcont⟩
    | replaceDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | withAlgPassEnter =>
        cases hterm with
        | withAlgPass hvalg he' =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' hlen
                (termProtoOk_subst0 hvalg he') hstack hstore hcont⟩
            cases hty with
            | rWithAlgPass _ hb _ => exact subst0_ne_capture (rtyping_ne_capture hb)
    | withAlgActEnter =>
        cases hterm with
        | withAlgAct _ hbody =>
            refine ⟨⟨.primal proto.q0, pcur :: prow⟩, ProtoSimStep.enter (c := ⟨pcur, prow⟩), ?_⟩
            refine ConfigMatchesProto.mk (pcfg := ⟨.primal proto.q0, pcur :: prow⟩) (bOut := _) (bEnd := bEnd) ?_ hlin' ?_
              (termProtoOk_subst0 (TermProtoOk.contP (n := 0) (s := .primal proto.q0)) hbody) (fun s hs => ?_)
              (storeProtoOk_append_empty hstore) hcont
            · exact subst0_ne_capture (by
                cases hty with
                | rWithAlgAct _ _ _ hb _ =>
                    exact rtyping_ne_capture (hb ST ST.length hbnd rfl (fun j hj => by
                      cases ST[j]? with
                      | none => exact trivial
                      | some r => cases r with
                          | freed => exact trivial
                          | active tys => exact ⟨Nat.le_refl _, fun i hi => rfl⟩)))
            · simp only [List.length_cons, promptFrames, Nat.add_right_cancel_iff]
              exact hlen
            · exact .prompt (hstack pcur rfl)
    | promptReturn _ =>
        cases hterm with
        | val hv =>
            obtain ⟨sOuter, row', hrow, hrest⟩ := stackProtoOk_prompt_inv (hstack pcur rfl)
            subst hrow
            refine ⟨⟨sOuter, row'⟩, ProtoSimStep.leave (c := ⟨pcur, sOuter :: row'⟩) rfl,
              ConfigMatchesProto.mk (pcfg := ⟨sOuter, row'⟩) (bOut := .live sOuter) (bEnd := bEnd) (val_ne_capture _) hlin' ?_
                (.val (termProtoOk_val_poly _ pcur hv sOuter)) (stack_for_live hrest)
                (storeProtoOk_storeFree hstore _) hcont⟩
            simp only [promptFrames, List.length_cons] at hlen ⊢
            omega
    | letExitLeaked _ _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | promptReturnLeaked _ _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | fixBeta =>
        cases hterm with
        | fix hlam =>
            cases hlam with
            | lam hbody =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) ?_ hlin' hlen
                    (termProtoOk_subst0 (.recLam hbody) (hbody pcur)) (stack_for_live (hstack pcur rfl))
                    hstore hcont⟩
                cases hty with
                | rFix _ hb =>
                    cases hb with
                    | rLam _ _ _ hc _ => exact subst0_ne_capture (rtyping_ne_capture hc)
    | fixRecBeta =>
        cases hterm with
        | fix hrec =>
            cases hrec with
            | recLam hbody =>
                refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
                  ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (letReg_ne_capture _ _)
                    hlin' hlen ?_ (stack_for_live (hstack pcur rfl)) hstore hcont⟩
                exact .letRegLive (termProtoOk_subst0 (.recLam hbody) (hbody pcur)) (.fix (TermProtoOk.var (s := pcur)))
    | refNewOk _ =>
        cases hterm with
        | refNew hv =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (TermProtoOk.loc (n := 0) (s := pcur))) (stack_for_live (hstack pcur rfl))
                (storeProtoOk_storeAllocRef hstore (fun s => termProtoOk_val_poly _ pcur hv s)) hcont⟩
    | refNewDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | allocLinOk _ =>
        cases hterm with
        | allocLin =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (TermProtoOk.loc (n := 0) (s := pcur))) (stack_for_live (hstack pcur rfl))
                (storeProtoOk_storeAllocLinear hstore) hcont⟩
    | allocLinDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | consumeLinOk _ _ _ _ =>
        cases hterm with
        | consumeLin _ =>
            refine ⟨⟨pcur, prow⟩, ProtoSimStep.stutter,
              ConfigMatchesProto.mk (pcfg := ⟨pcur, prow⟩) (bOut := .live pcur) (bEnd := bEnd) (val_ne_capture _) hlin' hlen
                (.val (TermProtoOk.unit (n := 0) (s := pcur))) (stack_for_live (hstack pcur rfl))
                (storeProtoOk_storeConsumeLinear hstore) hcont⟩
    | consumeLinDangled _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | consumeLinLeaked _ _ _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
    | consumeLinConsumed _ _ _ _ => exact absurd hlin' ConfigTypingLinCov.notTrapped
  | captureMk hlin hcur hfire hlen hsplit1 hsplit2 hstore hcont =>
    obtain ⟨qP, a, qD, bEnd, hcur, hfire, hlen, hsplit1, hsplit2, hstore, hcont⟩ :=
      matches_capture_inv (ConfigMatchesProto.captureMk hlin hcur hfire hlen hsplit1 hsplit2 hstore hcont)
    obtain ⟨pcur, prow⟩ := pcfg
    subst hcur
    have hlin' : ConfigTypingLinCov st' b := step_preservation_lin_cov hlin hstep
    cases hstep with
    | captureOk =>
        refine ⟨⟨.dual qD, prow⟩,
          ProtoSimStep.step (CfgStep.mk (c := ⟨.primal qP, prow⟩) hfire), ?_⟩
        refine ConfigMatchesProto.mk (pcfg := ⟨.dual qD, prow⟩) (bOut := .live (.dual qD)) (bEnd := bEnd) (val_ne_capture _) hlin' ?_
          (.val (TermProtoOk.contD (n := 0) (s := .dual qD))) ?_ hstore
          (contTableProtoOk_contAlloc hcont hsplit1)
        · rw [promptFrames_contSplit_snd]
          exact hlen
        · exact stack_for_live hsplit2

/-- Simulation lifted to whole runs. -/
theorem stepStar_simulates_proto {proto : ProtoSchema (Ty 0 0)}
    {pcfg : ProtoCfg proto} {st st' : MachineState} {b : RTy}
    (hmatch : ConfigMatchesProto proto pcfg st b)
    (hstar : StepStar st st') :
    ∃ pcfg' : ProtoCfg proto,
      ProtoSimStar proto pcfg pcfg' ∧ ConfigMatchesProto proto pcfg' st' b := by
  revert hmatch
  induction hstar generalizing pcfg with
  | refl => intro hm; exact ⟨pcfg, ProtoSimStar.refl pcfg, hm⟩
  | tail hstep _ ih =>
      intro hbeing
      obtain ⟨pcfg1, hsim1, hm1⟩ := step_simulates_proto hbeing hstep
      obtain ⟨pcfg2, hsim2, hm2⟩ := ih hm1
      exact ⟨pcfg2, ProtoSimStar.tail hsim1 hsim2, hm2⟩

end Irinquia.Proofs
