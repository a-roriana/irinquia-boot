import Protocol
import Types
import Modality

/-!
# Layer 0 — bipartite protocol: the operational specification

The *shape* of a two-party (Primal/Dual) protocol graph is `ProtoSchema` (`Protocol.lean`).
This module adds its **operational reading** and nothing else: polarities (`Side`), protocol
configurations (`PState`), steps and length-indexed runs (`ProtoStep`/`ProtoRun`), the
nested-`with-alg` configuration machine (`ProtoCfg`, `CfgStep`, `CfgRun`, `enter`/`leave`),
the parity of a run length (`parity`), and the `Bot`/`live` branch merge
(`Branch`, `mergeTwo`, `mergeAll`).

Everything here is *specification*: it is part of the trusted computing base and is audited
together with the rest of `prf/*.lean`.  The metatheory — polarity alternation, deadlock
freedom, determinism, frozen suspension rows, merge soundness — lives in
`Proofs/Protocol.lean`, which proves theorems about these definitions and adds no new
judgment of its own.
-/

namespace Irinquia
/-! ## 1. Two-party configurations and protocol steps -/

/-- The two sides of a bipartite protocol. -/
inductive Side where
  | primal
  | dual
  deriving DecidableEq, Repr, BEq
namespace Side
/-- The opposite side: polarity alternation is `Side.flip`. -/
def flip : Side → Side
  | .primal => .dual
  | .dual => .primal
end Side
/-- A protocol configuration: the active side together with its state index. -/
inductive PState (proto : ProtoSchema T) where
  | primal (q : Fin proto.nP)
  | dual (q : Fin proto.nD)
namespace PState

variable {proto : ProtoSchema T}
/-- The active side of a configuration. -/
def side : PState proto → Side
  | .primal _ => .primal
  | .dual _ => .dual
/-- A protocol action: a Primal action at a Primal state, a Dual action at a Dual state. -/
inductive Action : PState proto → Type where
  | primal {q : Fin proto.nP} (a : Fin (proto.nActP q)) : Action (.primal q)
  | dual {q : Fin proto.nD} (b : Fin (proto.nActD q)) : Action (.dual q)
/-- Cleanup obligation attached to a configuration. -/
def oblig : PState proto → CleanupOblig
  | .primal q => proto.obligP q
  | .dual q => proto.obligD q
/-- The deterministic protocol transition: fire an action and either move to the opposite side
    (the schema's `inl` branch) or abort (the `inr` branch, recorded by `none`). -/
def fire : (s : PState proto) → Action s → Option (PState proto)
  | _, .primal a =>
      match proto.deltaP _ a with
      | .inl qD => some (.dual qD)
      | .inr _ => none
  | _, .dual b =>
      match proto.deltaD _ b with
      | .inl qP => some (.primal qP)
      | .inr _ => none
/-- A configuration *has a step* when one of its actions continues. -/
def HasStep (s : PState proto) : Prop := ∃ a : Action s, (fire s a).isSome = true
/-- A configuration is *abort-only* when every one of its actions aborts. -/
def AbortOnly (s : PState proto) : Prop := ∀ a : Action s, fire s a = none
end PState
/-- The relational reading of `fire`: a step exists between two configurations. -/
inductive ProtoStep (proto : ProtoSchema T) : PState proto → PState proto → Prop where
  | mk {s : PState proto} {a : PState.Action s} {s' : PState proto} :
      PState.fire (proto := proto) s a = some s' → ProtoStep proto s s'
/-- Length-indexed protocol runs. -/
inductive ProtoRun (proto : ProtoSchema T) : Nat → PState proto → PState proto → Prop where
  | zero {s : PState proto} : ProtoRun proto 0 s s
  | succ {k : Nat} {s s' t : PState proto} :
      ProtoStep proto s s' → ProtoRun proto k s' t → ProtoRun proto (k + 1) s t
variable {proto : ProtoSchema T}


/-- The parity of a run length: `parity 0 = false`, `parity (k+1) = !parity k`. -/
def parity : Nat → Bool
  | 0 => false
  | k + 1 => !parity k


/-! ## 4. Nested `with-alg`: deprivation and restoration -/

/-- The stack of protocol configurations suspended by enclosing `with-alg` constructs,
    innermost first. -/
abbrev Row (proto : ProtoSchema T) := List (PState proto)


/-- A machine configuration: the active protocol instance plus the suspension stack. -/
structure ProtoCfg (proto : ProtoSchema T) where
  cur : PState proto
  row : Row proto


/-- Entering a nested `with-alg`: the active configuration is suspended on the stack and the
    nested instance starts at its initial Primal state. -/
def enter (c : ProtoCfg proto) (s0 : PState proto) : ProtoCfg proto :=
  ⟨s0, c.cur :: c.row⟩


/-- Leaving a nested `with-alg`: the innermost suspended configuration becomes active again.
    Fails exactly when there is no enclosing scope. -/
def leave (c : ProtoCfg proto) : Option (ProtoCfg proto) :=
  match c.row with
  | [] => none
  | s :: rest => some ⟨s, rest⟩


/-- A single step of the *active* instance: the suspension stack is untouched. -/
inductive CfgStep (proto : ProtoSchema T) : ProtoCfg proto → ProtoCfg proto → Prop where
  | mk {c : ProtoCfg proto} {a : PState.Action c.cur} {s' : PState proto} :
      PState.fire (proto := proto) c.cur a = some s' →
      CfgStep proto c ⟨s', c.row⟩


/-- Length-indexed configuration runs; the row is frozen throughout. -/
inductive CfgRun (proto : ProtoSchema T) : Nat → ProtoCfg proto → ProtoCfg proto → Prop where
  | zero {c : ProtoCfg proto} : CfgRun proto 0 c c
  | succ {k : Nat} {c c' c'' : ProtoCfg proto} :
      CfgStep proto c c' → CfgRun proto k c' c'' → CfgRun proto (k + 1) c c''


/-! ## 5. Branch merge: `Bot` is the neutral, ignored branch -/

/-- The outcome of one side of a two-way protocol branch: `bot` diverges (it produces no
    continuation at all), `live s` continues at configuration `s`. -/
inductive Branch (proto : ProtoSchema T) where
  | bot
  | live (s : PState proto)


/-- Structural comparison of two configurations (state index and side). -/
def sameState : PState proto → PState proto → Bool
  | .primal q, .primal q' => q.val == q'.val
  | .dual q, .dual q' => q.val == q'.val
  | _, _ => false


/-- Merge two branches: a `bot` branch is neutral, two live branches agree on the rejoining
    configuration (otherwise the merge fails, which is a protocol violation). -/
def mergeTwo : Branch proto → Branch proto → Option (Branch proto)
  | .bot, b => some b
  | b, .bot => some b
  | .live s, .live t => match sameState s t with
      | true => some (.live s)
      | false => none


/-- Merge a whole list of branches. -/
def mergeAll : List (Branch proto) → Option (Branch proto)
  | [] => some .bot
  | b :: rest => (mergeAll rest).bind (fun c => mergeTwo b c)


/-- **Branch consistency**: the two branches of a `case`/`with-alg` rejoin at the *same*
    configuration, which is exactly what `mergeTwo` checks. -/
def BranchAgree (b1 b2 : Branch proto) : Prop :=
  ∃ s, b1 = .live s ∧ b2 = .live s

/-- One protocol-level simulation transition for a CEK machine step:
    stuttering (`stutter`), an active protocol transition (`step`), entering a nested
    `with-alg` scope (`enter`), or leaving one (`leave`). -/
inductive ProtoSimStep (proto : ProtoSchema T) : ProtoCfg proto → ProtoCfg proto → Prop where
  | stutter {c : ProtoCfg proto} : ProtoSimStep proto c c
  | step {c c' : ProtoCfg proto} : CfgStep proto c c' → ProtoSimStep proto c c'
  | enter {c : ProtoCfg proto} : ProtoSimStep proto c (enter c (.primal proto.q0))
  | leave {c c' : ProtoCfg proto} : leave c = some c' → ProtoSimStep proto c c'

/-- Reflexive-transitive closure of `ProtoSimStep`. -/
inductive ProtoSimStar (proto : ProtoSchema T) : ProtoCfg proto → ProtoCfg proto → Prop where
  | refl (c : ProtoCfg proto) : ProtoSimStar proto c c
  | tail {c1 c2 c3 : ProtoCfg proto} :
      ProtoSimStep proto c1 c2 → ProtoSimStar proto c2 c3 → ProtoSimStar proto c1 c3

end Irinquia
