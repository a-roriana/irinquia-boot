import Modality
import Region
import Types

namespace Irinquia

/-- Exact active borrow provenance `(r, kind)` at region depth `d` (only `shared` or `excl`). -/
structure Loan (d : Nat) where
  reg  : Fin d
  kind : BorrowKind
  deriving DecidableEq, Repr, BEq

/-- Context entry `x : (A, m, L)` at type-var depth `tv` and region depth `d`. -/
structure Binding (tv d : Nat) where
  ty    : Ty tv d
  mod   : Modality
  loans : List (Loan d)
  deriving DecidableEq, Repr, BEq

/-- Intrinsically length-indexed value context `Γ` with `n` variables at `(tv, d)`.
    It is an *inductive* (rather than the function `Fin n → Binding`): with a function-typed
    index, dependent elimination on `Typing` requires `Classical.choice`, which this
    representation avoids. -/
inductive Ctx : (tv d n : Nat) → Type where
  /-- The empty context. -/
  | empty {tv d : Nat} : Ctx tv d 0
  /-- Push a binding (de Bruijn index `0`). -/
  | extend {tv d n : Nat} (b : Binding tv d) (Γ : Ctx tv d n) : Ctx tv d (n + 1)

namespace Ctx

/-- Variable lookup `Γ(x)`. -/
def get {tv d n : Nat} : Ctx tv d n → Fin n → Binding tv d
  | .extend b _, ⟨0, _⟩ => b
  | .extend _ Γ, ⟨k + 1, hk⟩ => get Γ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  | .empty, x => Fin.elim0 x

/-- Lexical region lifting. -/
def shiftR {tv d n : Nat} : Ctx tv d n → Ctx tv (d + 1) n
  | .empty => .empty
  | .extend b Γ =>
      .extend ⟨b.ty.shiftR, b.mod, b.loans.map (fun l => ⟨l.reg.succ, l.kind⟩)⟩ (shiftR Γ)

/-- Record a loan on the binding of `x`. -/
def addLoan {tv d n : Nat} : Ctx tv d n → (x : Fin n) → Loan d → Ctx tv d n
  | .empty, x, _ => Fin.elim0 x
  | .extend b Γ, x, l =>
      Fin.cases (.extend { b with loans := l :: b.loans } Γ)
        (fun k => .extend b (addLoan Γ k l)) x

/-- Computable `CutEnv(k, Γ)` for `end-reg_k`: disables bindings mentioning `≤ k`,
    and strips released loans `≤ k` from surviving hosts. -/
def cut {tv d n : Nat} : (k : Fin d) → Ctx tv d n → Ctx tv d n
  | _, .empty => .empty
  | k, .extend b Γ =>
      .extend (if b.ty.survivesCut k then
                 { ty := b.ty, mod := b.mod
                 , loans := b.loans.filter (fun l => decide (k.val < l.reg.val)) }
               else
                 { ty := b.ty, mod := ⟨b.mod.lower, .u0⟩, loans := [] })
        (cut k Γ)

end Ctx

/-- Effective accessible modality `effMod(m, L)` over exact `BorrowKind` loans. -/
def effMod {d : Nat} (m : Modality) (ls : List (Loan d)) : Modality :=
  if ls.isEmpty then m
  else if ls.any (fun l => l.kind == .excl) then ⟨m.lower, .u0⟩
  else ⟨m.lower, Upper.meet m.upper .ueps⟩

/-- Released borrow pressure `u_rel(z)` for loans at depth `≤ k`. -/
def releasedPressure {d : Nat} (k : Fin d) (ls : List (Loan d)) : Upper :=
  ls.foldl (fun acc l => if l.reg.val ≤ k.val then Upper.add acc l.kind.toUpper else acc) .u0

/-- Finite, canonical stratified usage and cut tuple `Ω = (U, K, B, C)` at `(d, n)`. -/
structure Usage (d n : Nat) where
  U : Fin n → Modality
  K : Fin n → Fin d → Upper
  B : Fin n → Upper
  C : Cut d

namespace Usage

def zero {d n : Nat} : Usage d n :=
  { U := fun _ => Modality.zero
  , K := fun _ _ => .u0
  , B := fun _ => .u0
  , C := Cut.empty }

def singleVar {d n : Nat} (x : Fin n) : Usage d n :=
  { U := fun z => if z.val == x.val then Modality.lin else Modality.zero
  , K := fun _ _ => .u0
  , B := fun _ => .u0
  , C := Cut.empty }

/-- Exact, duplicate-free `Kflat(K)(z) = ∑_{r : Fin d} K(z, r)` using `+_U`. -/
def kflat {d n : Nat} (Ω : Usage d n) (z : Fin n) : Upper :=
  (List.finRange d).foldl (fun acc r => Upper.add acc (Ω.K z r)) .u0

/-- Binder check `Check(x, m, U, K)`. -/
def checkBinder {d n : Nat} (x : Fin n) (m : Modality) (Ω : Usage d n) : Bool :=
  Modality.sat (Modality.add (Ω.U x) ⟨.l0, kflat Ω x⟩) m

/-- Pop binder `0` (`Ω \ {x}`). -/
def popVar {d n : Nat} (Ω : Usage d (n + 1)) : Usage d n :=
  { U := fun z => Ω.U z.succ
  , K := fun z r => Ω.K z.succ r
  , B := fun z => Ω.B z.succ
  , C := Ω.C }

/-- Ordered sequential composition guard on `Ω1 ;_Γ Ω2` as a clean `Prop` universal quantifier. -/
def SeqGuard {tv d n : Nat} (Γ : Ctx tv d n) (Ω1 Ω2 : Usage d n) : Prop :=
  (∀ z : Fin n, Ω2.B z ≠ .u0 →
      Upper.le (Upper.add (Upper.add (Ω1.U z).upper (kflat Ω1 z)) (Ω2.B z)) (Γ.get z).mod.upper = true) ∧
  (∀ k : Fin d, Ω1.C.may k = true → ∀ z : Fin n, (Γ.get z).ty.survivesCut k = false →
      Ω2.U z = Modality.zero ∧ kflat Ω2 z = .u0 ∧ Ω2.B z = .u0)

/-- Ordered sequential composition `Ω1 ; Ω2`. -/
def seq {d n : Nat} (Ω1 Ω2 : Usage d n) : Usage d n :=
  { U := fun z => Modality.add (Ω1.U z) (Ω2.U z)
  , K := fun z r => Upper.add (Ω1.K z r) (Ω2.K z r)
  , B := fun z => Upper.join (Ω1.B z) (Ω2.B z)
  , C := Cut.seq Ω1.C Ω2.C }

/-- Branching join `Ω1 ⊔ Ω2`. -/
def join {d n : Nat} (Ω1 Ω2 : Usage d n) : Usage d n :=
  { U := fun z => Modality.join (Ω1.U z) (Ω2.U z)
  , K := fun z r => Upper.join (Ω1.K z r) (Ω2.K z r)
  , B := fun z => Upper.join (Ω1.B z) (Ω2.B z)
  , C := Cut.join Ω1.C Ω2.C }

/-- Closure sealing `closeUsage(r, m, U, K, B)`. -/
def closeUsage {d n : Nat} (r : Reg d) (m : Modality) (Ω : Usage d n) : Usage d n :=
  match r with
  | .topReg =>
      { U := fun z =>
          let inner := Upper.add (kflat Ω z) (Ω.B z)
          Modality.add (Modality.mul m (Ω.U z)) ⟨.l0, Upper.mul m.upper inner⟩
      , K := fun _ _ => .u0
      , B := fun _ => .u0
      , C := Cut.empty }
  | .local rk =>
      { U := fun z => Modality.mul m (Ω.U z)
      , K := fun z k =>
          if k.val == rk.val then
            let inner := (List.finRange d).foldl
              (fun acc i => if i.val ≤ rk.val then Upper.add acc (Ω.K z i) else acc) (Ω.B z)
            Upper.mul m.upper inner
          else if rk.val < k.val then
            Upper.mul m.upper (Ω.K z k)
          else
            .u0
      , B := fun _ => .u0
      , C := Cut.empty }

/-- `CapturesWf(r, Γ, Ω)` as a clean `Prop` universal quantifier. -/
def CapturesWf {tv d n : Nat} (r : Reg d) (Γ : Ctx tv d n) (Ω : Usage d n) : Prop :=
  ∀ z : Fin n, (Ω.U z ≠ Modality.zero ∨ kflat Ω z ≠ .u0) → (Γ.get z).ty.wfAt r = true

/-- Pointwise usage subsumption `Ω1 ≤ Ω2` (avoids `funext` during Preservation). -/
def Le {d n : Nat} (Ω1 Ω2 : Usage d n) : Prop :=
  (∀ z : Fin n, Modality.sat (Ω1.U z) (Ω2.U z) = true) ∧
  (∀ z : Fin n, ∀ r : Fin d, Upper.le (Ω1.K z r) (Ω2.K z r) = true) ∧
  (∀ z : Fin n, Upper.le (Ω1.B z) (Ω2.B z) = true) ∧
  Cut.Le Ω1.C Ω2.C

/-- Region exit shift `shiftUsage : Usage (d + 1) n → Usage d n`. -/
def shiftUsage {d n : Nat} (Ω : Usage (d + 1) n) : Usage d n :=
  { U := Ω.U
  , K := fun z k => Ω.K z k.succ
  , B := fun z => Upper.join (Ω.B z) (Ω.K z 0)
  , C := Cut.shift Ω.C }

/-- Vacuous divergence `vac(Ω)` for `absurd`. -/
def vac {d n : Nat} (Ω : Usage d n) : Usage d n :=
  { U := fun z => Modality.vac (Ω.U z)
  , K := Ω.K
  , B := Ω.B
  , C := Cut.bot }

/-- Reborrow scaling for `t-reborrow` (`rSrc ↦ rDst`). -/
def scaleReborrow {d n : Nat} (uScale : Upper) (rSrc rDst : Reg d) (Ω : Usage d n) : Usage d n :=
  { U := fun z => Modality.mul ⟨.l0, uScale⟩ (Ω.U z)
  , K := fun z k =>
      match rSrc, rDst with
      | .local rs, .local rd => if k.val == rd.val then Ω.K z rs else .u0
      | _, _ => .u0
  , B := Ω.B
  , C := Cut.empty }

/-- Nested reborrow scaling for `t-reborrow-nested` (`r1, r2 ↦ rDst` with `K(r1) +_U K(r2)`). -/
def scaleReborrowNested {d n : Nat} (uScale : Upper) (r1 r2 rDst : Reg d) (Ω : Usage d n) : Usage d n :=
  { U := fun z => Modality.mul ⟨.l0, uScale⟩ (Ω.U z)
  , K := fun z k =>
      match rDst with
      | .local rd =>
          if k.val == rd.val then
            let k1 := match r1 with | .local i => Ω.K z i | .topReg => .u0
            let k2 := match r2 with | .local j => Ω.K z j | .topReg => .u0
            Upper.add k1 k2
          else .u0
      | .topReg => .u0
  , B := Ω.B
  , C := Cut.empty }

end Usage

end Irinquia
