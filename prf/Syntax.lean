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
  | inl     {tv d n : Nat} (v : Term .val tv d n) : Term .val tv d n
  | inr     {tv d n : Nat} (v : Term .val tv d n) : Term .val tv d n
  | roll    {tv d n : Nat} (v : Term .val tv d n) : Term .val tv d n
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
  | absurd         {tv d n : Nat} (v : Term .val tv d n) : Term .expr tv d n
  | borrowLocal    {tv d n : Nat} (bk : BorrowKind) (x : Fin n) (body : Term .expr tv (d + 1) (n + 1)) : Term .expr tv d n
  | borrowOuter    {tv d n : Nat} (r : Fin d) (bk : BorrowKind) (x : Fin n) (body : Term .expr tv d (n + 1)) : Term .expr tv d n
  | endReg         {tv d n : Nat} (k : Fin d) (body : Term .expr tv d n) : Term .expr tv d n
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

end Irinquia
