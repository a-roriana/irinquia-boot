import Modality
import Region
import Protocol
import Types

namespace Irinquia

/-- Runtime heap/stack cell location `ℓ_r^(i, π)` for CEK evaluation. -/
structure Loc where
  regId  : Nat
  cellId : Nat
  deriving DecidableEq, Repr, BEq

/-- Sort tag unifying `Val` and `Expr` into a single inductive `Term` (enables standard `induction`). -/
inductive TermSort where
  | val
  | expr
  deriving DecidableEq, Repr, BEq

/-- Single intrinsically scoped ANF Core syntax `Term s tv d n`
    (indexed by sort `s`, type-var depth `tv`, region depth `d`, and var count `n`). -/
inductive Term : TermSort → (tv d n : Nat) → Type where
  -- Values (`Term .val tv d n`)
  | var     {tv d n : Nat} (idx : Fin n) : Term .val tv d n
  | unit    {tv d n : Nat} : Term .val tv d n
  | loc     {tv d n : Nat} (r : Reg d) (l : Loc) : Term .val tv d n
  | lam     {tv d n : Nat} (r : Reg d) (m : Modality) (argTy : Ty tv d)
      (body : Term .expr tv d (n + 1)) : Term .val tv d n
  | pair    {tv d n : Nat} (v1 v2 : Term .val tv d n) : Term .val tv d n
  | inl     {tv d n : Nat} (v : Term .val tv d n) (b : Ty tv d) : Term .val tv d n
  | inr     {tv d n : Nat} (a : Ty tv d) (v : Term .val tv d n) : Term .val tv d n
  | roll    {tv d n : Nat} (body : Ty (tv + 1) d) (v : Term .val tv d n) : Term .val tv d n
  | algPass {tv d n : Nat} (r : Reg d) (m : Modality) (sig : SigId) (aid : AlgId) : Term .val tv d n
  | algAct  {tv d n : Nat} (r : Reg d) (m : Modality) (g : ProtoId) (ret : Ty tv d) (aid : AlgId) : Term .val tv d n

  -- Expressions (`Term .expr tv d n`)
  | val            {tv d n : Nat} (v : Term .val tv d n) : Term .expr tv d n
  | app            {tv d n : Nat} (v1 v2 : Term .val tv d n) : Term .expr tv d n
  | letIn          {tv d n : Nat} (e1 : Term .expr tv d n) (e2 : Term .expr tv (d + 1) (n + 1)) : Term .expr tv d n
  | split          {tv d n : Nat} (v : Term .val tv d n) (body : Term .expr tv d (n + 2)) : Term .expr tv d n
  | case           {tv d n : Nat} (v : Term .val tv d n) (e1 e2 : Term .expr tv d (n + 1)) : Term .expr tv d n
  | unroll         {tv d n : Nat} (v : Term .val tv d n) (body : Term .expr tv d (n + 1)) : Term .expr tv d n
  | fix            {tv d n : Nat} (v : Term .val tv d n) : Term .expr tv d n
  | absurd         {tv d n : Nat} (a : Ty tv d) (v : Term .val tv d n) : Term .expr tv d n
  | borrowLocal    {tv d n : Nat} (bk : BorrowKind) (x : Fin n) (body : Term .expr tv (d + 1) (n + 1)) : Term .expr tv d n
  | borrowOuter    {tv d n : Nat} (r : Fin d) (bk : BorrowKind) (x : Fin n) (body : Term .expr tv d (n + 1)) : Term .expr tv d n
  | refNew         {tv d n : Nat} (r : Reg d) (v : Term .val tv d n) : Term .expr tv d n
  | get            {tv d n : Nat} (v : Term .val tv d n) : Term .expr tv d n
  | replace        {tv d n : Nat} (v1 v2 : Term .val tv d n) : Term .expr tv d n
  | reborrow       {tv d n : Nat} (r : Reg d) (m : Modality) (v : Term .val tv d n) : Term .expr tv d n
  | reborrowNested {tv d n : Nat} (r : Reg d) (m : Modality) (v : Term .val tv d n) : Term .expr tv d n
  | toDyn          {tv d n : Nat} (sig : SigId) (v : Term .val tv d n) : Term .expr tv d n
  | projRef        {tv d n : Nat} (fst : Bool) (v : Term .val tv d n) : Term .expr tv d n
  | splitRef       {tv d n : Nat} (v : Term .val tv d n) (body : Term .expr tv d (n + 2)) : Term .expr tv d n
  | caseRef        {tv d n : Nat} (v : Term .val tv d n) (e1 e2 : Term .expr tv d (n + 1)) : Term .expr tv d n
  | withAlgPass    {tv d n : Nat} (r : Reg d) (vAlg : Term .val tv d n) (body : Term .expr tv d (n + 1)) : Term .expr tv d n
  | withAlgAct     {tv d n : Nat} (r : Reg d) (vAlg : Term .val tv d n) (body : Term .expr tv (d + 1) (n + 1)) : Term .expr tv d n
  | resume         {tv d n : Nat} (vK : Term .val tv d n) (beta : ActionId) (v : Term .val tv d n) : Term .expr tv d n

abbrev Val  (tv d n : Nat) := Term .val tv d n
abbrev Expr (tv d n : Nat) := Term .expr tv d n

/-- Lift a variable renaming under one binder. -/
def liftRen {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Parallel variable renaming on source terms `Term s tv d n → Term s tv d m`. -/
def renTerm {s : TermSort} {tv d n m : Nat} (ρ : Fin n → Fin m) :
    Term s tv d n → Term s tv d m
  | .var x                 => .var (ρ x)
  | .unit                  => .unit
  | .loc r l               => .loc r l
  | .lam r mod a e         => .lam r mod a (renTerm (liftRen ρ) e)
  | .pair v1 v2            => .pair (renTerm ρ v1) (renTerm ρ v2)
  | .inl v b               => .inl (renTerm ρ v) b
  | .inr a v               => .inr a (renTerm ρ v)
  | .roll body v           => .roll body (renTerm ρ v)
  | .algPass r mod sig aid => .algPass r mod sig aid
  | .algAct r mod g ret a  => .algAct r mod g ret a
  | .val v                 => .val (renTerm ρ v)
  | .app v1 v2             => .app (renTerm ρ v1) (renTerm ρ v2)
  | .letIn e1 e2           => .letIn (renTerm ρ e1) (renTerm (liftRen ρ) e2)
  | .split v e             => .split (renTerm ρ v) (renTerm (liftRen (liftRen ρ)) e)
  | .case v e1 e2          => .case (renTerm ρ v) (renTerm (liftRen ρ) e1) (renTerm (liftRen ρ) e2)
  | .unroll v e            => .unroll (renTerm ρ v) (renTerm (liftRen ρ) e)
  | .fix v                 => .fix (renTerm ρ v)
  | .absurd a v            => .absurd a (renTerm ρ v)
  | .borrowLocal bk x e    => .borrowLocal bk (ρ x) (renTerm (liftRen ρ) e)
  | .borrowOuter r bk x e  => .borrowOuter r bk (ρ x) (renTerm (liftRen ρ) e)
  | .refNew r v            => .refNew r (renTerm ρ v)
  | .get v                 => .get (renTerm ρ v)
  | .replace v1 v2         => .replace (renTerm ρ v1) (renTerm ρ v2)
  | .reborrow r mod v      => .reborrow r mod (renTerm ρ v)
  | .reborrowNested r mod v => .reborrowNested r mod (renTerm ρ v)
  | .toDyn sig v           => .toDyn sig (renTerm ρ v)
  | .projRef fst v         => .projRef fst (renTerm ρ v)
  | .splitRef v e          => .splitRef (renTerm ρ v) (renTerm (liftRen (liftRen ρ)) e)
  | .caseRef v e1 e2       => .caseRef (renTerm ρ v) (renTerm (liftRen ρ) e1) (renTerm (liftRen ρ) e2)
  | .withAlgPass r vAlg e  => .withAlgPass r (renTerm ρ vAlg) (renTerm (liftRen ρ) e)
  | .withAlgAct r vAlg e   => .withAlgAct r (renTerm ρ vAlg) (renTerm (liftRen ρ) e)
  | .resume vK beta v      => .resume (renTerm ρ vK) beta (renTerm ρ v)

/-- Shift value-variable indices by `+1` (`0` becomes fresh). -/
def shiftVTerm {s : TermSort} {tv d n : Nat} (t : Term s tv d n) : Term s tv d (n + 1) :=
  renTerm Fin.succ t

/-- Parallel lexical region renaming on source terms `Term s tv d n → Term s tv d' n`. -/
def renTermR {s : TermSort} {tv d d' n : Nat} (ρ : Fin d → Fin d') :
    Term s tv d n → Term s tv d' n
  | .var x                 => .var x
  | .unit                  => .unit
  | .loc r l               => .loc (r.ren ρ) l
  | .lam r mod a e         => .lam (r.ren ρ) mod (a.renR ρ) (renTermR ρ e)
  | .pair v1 v2            => .pair (renTermR ρ v1) (renTermR ρ v2)
  | .inl v b               => .inl (renTermR ρ v) (b.renR ρ)
  | .inr a v               => .inr (a.renR ρ) (renTermR ρ v)
  | .roll body v           => .roll (body.renR ρ) (renTermR ρ v)
  | .algPass r mod sig aid => .algPass (r.ren ρ) mod sig aid
  | .algAct r mod g ret a  => .algAct (r.ren ρ) mod g (ret.renR ρ) a
  | .val v                 => .val (renTermR ρ v)
  | .app v1 v2             => .app (renTermR ρ v1) (renTermR ρ v2)
  | .letIn e1 e2           => .letIn (renTermR ρ e1) (renTermR (Reg.liftRen ρ) e2)
  | .split v e             => .split (renTermR ρ v) (renTermR ρ e)
  | .case v e1 e2          => .case (renTermR ρ v) (renTermR ρ e1) (renTermR ρ e2)
  | .unroll v e            => .unroll (renTermR ρ v) (renTermR ρ e)
  | .fix v                 => .fix (renTermR ρ v)
  | .absurd a v            => .absurd (a.renR ρ) (renTermR ρ v)
  | .borrowLocal bk x e    => .borrowLocal bk x (renTermR (Reg.liftRen ρ) e)
  | .borrowOuter r bk x e  => .borrowOuter (ρ r) bk x (renTermR ρ e)
  | .refNew r v            => .refNew (r.ren ρ) (renTermR ρ v)
  | .get v                 => .get (renTermR ρ v)
  | .replace v1 v2         => .replace (renTermR ρ v1) (renTermR ρ v2)
  | .reborrow r mod v      => .reborrow (r.ren ρ) mod (renTermR ρ v)
  | .reborrowNested r mod v => .reborrowNested (r.ren ρ) mod (renTermR ρ v)
  | .toDyn sig v           => .toDyn sig (renTermR ρ v)
  | .projRef fst v         => .projRef fst (renTermR ρ v)
  | .splitRef v e          => .splitRef (renTermR ρ v) (renTermR ρ e)
  | .caseRef v e1 e2       => .caseRef (renTermR ρ v) (renTermR ρ e1) (renTermR ρ e2)
  | .withAlgPass r vAlg e  => .withAlgPass (r.ren ρ) (renTermR ρ vAlg) (renTermR ρ e)
  | .withAlgAct r vAlg e   => .withAlgAct (r.ren ρ) (renTermR ρ vAlg) (renTermR (Reg.liftRen ρ) e)
  | .resume vK beta v      => .resume (renTermR ρ vK) beta (renTermR ρ v)

/-- `+1` lexical region lifting on source terms (`local 0` becomes fresh). -/
def shiftRTerm {s : TermSort} {tv d n : Nat} (t : Term s tv d n) : Term s tv (d + 1) n :=
  renTermR Fin.succ t

/-- Lift a parallel value substitution under one value binder. -/
def liftSubTerm {tv d n m : Nat} (σ : Fin n → Val tv d m) : Fin (n + 1) → Val tv d (m + 1) :=
  Fin.cases (.var 0) (fun i => shiftVTerm (σ i))

/-- Lift a parallel value substitution under both a region binder and a value binder. -/
def liftSubTermR {tv d n m : Nat} (σ : Fin n → Val tv d m) : Fin (n + 1) → Val tv (d + 1) (m + 1) :=
  Fin.cases (.var 0) (fun i => shiftRTerm (shiftVTerm (σ i)))

/-- Decidable check: variable `x` never appears as the borrowed host of `borrowLocal` or
    `borrowOuter` inside `t` (so value substitution at `x` stays syntactically well-formed). -/
def notBorrowedTerm {s : TermSort} {tv d n : Nat} (x : Fin n) : Term s tv d n → Bool
  | .var _                  => true
  | .unit                   => true
  | .loc _ _                => true
  | .lam _ _ _ e            => notBorrowedTerm x.succ e
  | .pair v1 v2             => notBorrowedTerm x v1 && notBorrowedTerm x v2
  | .inl v _                => notBorrowedTerm x v
  | .inr _ v                => notBorrowedTerm x v
  | .roll _ v               => notBorrowedTerm x v
  | .algPass _ _ _ _        => true
  | .algAct _ _ _ _ _       => true
  | .val v                  => notBorrowedTerm x v
  | .app v1 v2              => notBorrowedTerm x v1 && notBorrowedTerm x v2
  | .letIn e1 e2            => notBorrowedTerm x e1 && notBorrowedTerm x.succ e2
  | .split v e              => notBorrowedTerm x v && notBorrowedTerm x.succ.succ e
  | .case v e1 e2           => notBorrowedTerm x v && notBorrowedTerm x.succ e1 && notBorrowedTerm x.succ e2
  | .unroll v e             => notBorrowedTerm x v && notBorrowedTerm x.succ e
  | .fix v                  => notBorrowedTerm x v
  | .absurd _ v             => notBorrowedTerm x v
  | .borrowLocal _ y e      => (y.val != x.val) && notBorrowedTerm x.succ e
  | .borrowOuter _ _ y e    => (y.val != x.val) && notBorrowedTerm x.succ e
  | .refNew _ v             => notBorrowedTerm x v
  | .get v                  => notBorrowedTerm x v
  | .replace v1 v2          => notBorrowedTerm x v1 && notBorrowedTerm x v2
  | .reborrow _ _ v         => notBorrowedTerm x v
  | .reborrowNested _ _ v   => notBorrowedTerm x v
  | .toDyn _ v              => notBorrowedTerm x v
  | .projRef _ v            => notBorrowedTerm x v
  | .splitRef v e           => notBorrowedTerm x v && notBorrowedTerm x.succ.succ e
  | .caseRef v e1 e2        => notBorrowedTerm x v && notBorrowedTerm x.succ e1 && notBorrowedTerm x.succ e2
  | .withAlgPass _ vAlg e   => notBorrowedTerm x vAlg && notBorrowedTerm x.succ e
  | .withAlgAct _ vAlg e    => notBorrowedTerm x vAlg && notBorrowedTerm x.succ e
  | .resume vK _ v          => notBorrowedTerm x vK && notBorrowedTerm x v

/-- Parallel value substitution on source terms `Term s tv d n → Term s tv d m`. -/
def subTerm {s : TermSort} {tv d n m : Nat} (σ : Fin n → Val tv d m) :
    Term s tv d n → Term s tv d m
  | .var x                  => σ x
  | .unit                   => .unit
  | .loc r l                => .loc r l
  | .lam r mod a e          => .lam r mod a (subTerm (liftSubTerm σ) e)
  | .pair v1 v2             => .pair (subTerm σ v1) (subTerm σ v2)
  | .inl v b                => .inl (subTerm σ v) b
  | .inr a v                => .inr a (subTerm σ v)
  | .roll body v            => .roll body (subTerm σ v)
  | .algPass r mod sig aid  => .algPass r mod sig aid
  | .algAct r mod g ret a   => .algAct r mod g ret a
  | .val v                  => .val (subTerm σ v)
  | .app v1 v2              => .app (subTerm σ v1) (subTerm σ v2)
  | .letIn e1 e2            => .letIn (subTerm σ e1) (subTerm (liftSubTermR σ) e2)
  | .split v e              => .split (subTerm σ v) (subTerm (liftSubTerm (liftSubTerm σ)) e)
  | .case v e1 e2           => .case (subTerm σ v) (subTerm (liftSubTerm σ) e1) (subTerm (liftSubTerm σ) e2)
  | .unroll v e             => .unroll (subTerm σ v) (subTerm (liftSubTerm σ) e)
  | .fix v                  => .fix (subTerm σ v)
  | .absurd a v            => .absurd a (subTerm σ v)
  | .borrowLocal bk y e     =>
      match σ y with
      | .var y' => .borrowLocal bk y' (subTerm (liftSubTermR σ) e)
      | v       => .letIn (.val v) (subTerm (liftSubTermR σ) e)
  | .borrowOuter r bk y e   =>
      match σ y with
      | .var y' => .borrowOuter r bk y' (subTerm (liftSubTerm σ) e)
      | v       => .letIn (.val v) (shiftRTerm (subTerm (liftSubTerm σ) e))
  | .refNew r v             => .refNew r (subTerm σ v)
  | .get v                  => .get (subTerm σ v)
  | .replace v1 v2          => .replace (subTerm σ v1) (subTerm σ v2)
  | .reborrow r mod v       => .reborrow r mod (subTerm σ v)
  | .reborrowNested r mod v => .reborrowNested r mod (subTerm σ v)
  | .toDyn sig v            => .toDyn sig (subTerm σ v)
  | .projRef fst v          => .projRef fst (subTerm σ v)
  | .splitRef v e           => .splitRef (subTerm σ v) (subTerm (liftSubTerm (liftSubTerm σ)) e)
  | .caseRef v e1 e2        => .caseRef (subTerm σ v) (subTerm (liftSubTerm σ) e1) (subTerm (liftSubTerm σ) e2)
  | .withAlgPass r vAlg e   => .withAlgPass r (subTerm σ vAlg) (subTerm (liftSubTerm σ) e)
  | .withAlgAct r vAlg e    => .withAlgAct r (subTerm σ vAlg) (subTerm (liftSubTermR σ) e)
  | .resume vK beta v       => .resume (subTerm σ vK) beta (subTerm σ v)

/-- Single-variable value substitution `t[0 := v]` on source terms. -/
def subTerm0 {s : TermSort} {tv d n : Nat} (v : Val tv d n) (t : Term s tv d (n + 1)) :
    Term s tv d n :=
  subTerm (Fin.cases v (fun i => .var i)) t

/-- Decidable syntactic check: variable `x` occurs free in `t`. -/
def hasFreeVar {s : TermSort} {tv d n : Nat} (x : Fin n) : Term s tv d n → Bool
  | .var y                  => y.val == x.val
  | .unit                   => false
  | .loc _ _                => false
  | .lam _ _ _ e            => hasFreeVar x.succ e
  | .pair v1 v2             => hasFreeVar x v1 || hasFreeVar x v2
  | .inl v _                => hasFreeVar x v
  | .inr _ v                => hasFreeVar x v
  | .roll _ v               => hasFreeVar x v
  | .algPass _ _ _ _        => false
  | .algAct _ _ _ _ _       => false
  | .val v                  => hasFreeVar x v
  | .app v1 v2              => hasFreeVar x v1 || hasFreeVar x v2
  | .letIn e1 e2            => hasFreeVar x e1 || hasFreeVar x.succ e2
  | .split v e              => hasFreeVar x v || hasFreeVar x.succ.succ e
  | .case v e1 e2           => hasFreeVar x v || hasFreeVar x.succ e1 || hasFreeVar x.succ e2
  | .unroll v e             => hasFreeVar x v || hasFreeVar x.succ e
  | .fix v                  => hasFreeVar x v
  | .absurd _ v             => hasFreeVar x v
  | .borrowLocal _ y e      => (y.val == x.val) || hasFreeVar x.succ e
  | .borrowOuter _ _ y e    => (y.val == x.val) || hasFreeVar x.succ e
  | .refNew _ v             => hasFreeVar x v
  | .get v                  => hasFreeVar x v
  | .replace v1 v2          => hasFreeVar x v1 || hasFreeVar x v2
  | .reborrow _ _ v         => hasFreeVar x v
  | .reborrowNested _ _ v   => hasFreeVar x v
  | .toDyn _ v              => hasFreeVar x v
  | .projRef _ v            => hasFreeVar x v
  | .splitRef v e           => hasFreeVar x v || hasFreeVar x.succ.succ e
  | .caseRef v e1 e2        => hasFreeVar x v || hasFreeVar x.succ e1 || hasFreeVar x.succ e2
  | .withAlgPass _ vAlg e   => hasFreeVar x vAlg || hasFreeVar x.succ e
  | .withAlgAct _ vAlg e    => hasFreeVar x vAlg || hasFreeVar x.succ e
  | .resume vK _ v          => hasFreeVar x vK || hasFreeVar x v

/-- Decidable check: `t` contains no `Term.absurd` subterms. -/
def noAbsurdTerm {s : TermSort} {tv d n : Nat} : Term s tv d n → Bool
  | .var _                  => true
  | .unit                   => true
  | .loc _ _                => true
  | .lam _ _ _ e            => noAbsurdTerm e
  | .pair v1 v2             => noAbsurdTerm v1 && noAbsurdTerm v2
  | .inl v _                => noAbsurdTerm v
  | .inr _ v                => noAbsurdTerm v
  | .roll _ v               => noAbsurdTerm v
  | .algPass _ _ _ _        => true
  | .algAct _ _ _ _ _       => true
  | .val v                  => noAbsurdTerm v
  | .app v1 v2              => noAbsurdTerm v1 && noAbsurdTerm v2
  | .letIn e1 e2            => noAbsurdTerm e1 && noAbsurdTerm e2
  | .split v e              => noAbsurdTerm v && noAbsurdTerm e
  | .case v e1 e2           => noAbsurdTerm v && noAbsurdTerm e1 && noAbsurdTerm e2
  | .unroll v e             => noAbsurdTerm v && noAbsurdTerm e
  | .fix v                  => noAbsurdTerm v
  | .absurd _ _             => false
  | .borrowLocal _ _ e      => noAbsurdTerm e
  | .borrowOuter _ _ _ e    => noAbsurdTerm e
  | .refNew _ v             => noAbsurdTerm v
  | .get v                  => noAbsurdTerm v
  | .replace v1 v2          => noAbsurdTerm v1 && noAbsurdTerm v2
  | .reborrow _ _ v         => noAbsurdTerm v
  | .reborrowNested _ _ v   => noAbsurdTerm v
  | .toDyn _ v              => noAbsurdTerm v
  | .projRef _ v            => noAbsurdTerm v
  | .splitRef v e           => noAbsurdTerm v && noAbsurdTerm e
  | .caseRef v e1 e2        => noAbsurdTerm v && noAbsurdTerm e1 && noAbsurdTerm e2
  | .withAlgPass _ vAlg e   => noAbsurdTerm vAlg && noAbsurdTerm e
  | .withAlgAct _ vAlg e    => noAbsurdTerm vAlg && noAbsurdTerm e
  | .resume vK _ v          => noAbsurdTerm vK && noAbsurdTerm v

end Irinquia
