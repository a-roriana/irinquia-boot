namespace Irinquia

/-- Opaque nominal identifiers for signatures, algebras, and protocol graphs. -/
abbrev SigId    := Nat
abbrev AlgId    := Nat
abbrev ProtoId  := Nat
abbrev StateId  := Nat
abbrev ActionId := Nat

/-- Cleanup obligation flag `Ω : Q_P ∪ Q_D → {MustCleanup, Droppable}`. -/
inductive CleanupOblig where
  | mustCleanup
  | droppable
  deriving DecidableEq, Repr, BEq

/-- Intrinsically state- and action-indexed bipartite protocol graph `G`:
    every Primal/Dual action is bounded by `Fin (nActP q)` / `Fin (nActD q)`,
    and transitions `deltaP`/`deltaD` are total (zero `Option`, zero membership side-conditions). -/
structure ProtoSchema (T : Type) where
  nP         : Nat
  nD         : Nat
  q0         : Fin nP
  nActP      : Fin nP → Nat
  nActD      : Fin nD → Nat
  deltaP     : (q : Fin nP) → Fin (nActP q) → Fin nD ⊕ Nat
  deltaD     : (q : Fin nD) → Fin (nActD q) → Fin nP ⊕ Nat
  obligP     : Fin nP → CleanupOblig
  obligD     : Fin nD → CleanupOblig
  payloadP   : (q : Fin nP) → Fin (nActP q) → T
  payloadD   : (q : Fin nD) → Fin (nActD q) → T
  exitTy     : (q : Fin nP) → Fin (nActP q) → T
  /-- Whether Dual state `qD` can resume Primal (`Q_D^res`) vs aborts directly (`Q_D^fin`). -/
  isResuming : Fin nD → Bool
  /-- Whether `qD` lies on a cycle reachable from `q0` (scales captures by `Any`). -/
  onCycle    : Fin nD → Bool

end Irinquia
