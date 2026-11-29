import Modality
import Region
import Protocol
import Types
import Usage
import Syntax

namespace Irinquia

/-- Usage update for `t-borrow-local`. -/
def borrowLocalUsage {d n : Nat} (x : Fin n) (bk : BorrowKind) (Ω : Usage (d + 1) (n + 1)) : Usage d n :=
  let Ω' := Usage.shiftUsage (Usage.popVar Ω)
  { Ω' with B := fun z => if z.val == x.val then Upper.join (Ω'.B z) bk.toUpper else Ω'.B z }

/-- Usage update for `t-borrow-outer`: records `bk.toUpper` in `K(x, r)` unless `r ∈ C_must`. -/
def borrowOuterUsage {d n : Nat} (r : Fin d) (x : Fin n) (bk : BorrowKind) (Ω : Usage d (n + 1)) : Usage d n :=
  let Ω' := Usage.popVar Ω
  let K' := fun z k =>
    if Ω'.C.must r then Ω'.K z k
    else if z.val == x.val && k.val == r.val then Upper.add (Ω'.K z k) bk.toUpper
    else Ω'.K z k
  { Ω' with K := K' }

/-- Usage update for `t-end-reg`. -/
def endRegUsage {tv d n : Nat} (Γ : Ctx tv d n) (k : Fin d) (b : Ty tv d) (Ω : Usage d n) : Usage d n :=
  let B' := fun z => Upper.join (Ω.B z) (releasedPressure k (Γ.get z).loans)
  let C' := match b with
    | .bot => Cut.bot
    | _ => Cut.cutUpTo k Ω.C
  { Ω with B := B', C := C' }

/-- Single unified typing judgment `Δ; Γ ⊢_s t : A ⊣ Ω` (supports standard `induction`). -/
inductive Typing : {tv : Nat} → (Δ : TyEnv tv) →
    {s : TermSort} → {d n : Nat} → Ctx tv d n → Term s tv d n → Ty tv d → Usage d n → Prop where
  -- Value rules (`s = .val`)
  | vVar {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {x : Fin n} :
      Upper.le .u1 (effMod (Γ.get x).mod (Γ.get x).loans).upper = true →
      Typing Δ Γ (.var x) (Γ.get x).ty (Usage.singleVar x)

  | vUnit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} :
      Typing Δ Γ .unit .unit Usage.zero

  | vPair {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {a b : Ty tv d} {Ω1 Ω2 : Usage d n} :
      Typing Δ Γ v1 a Ω1 →
      Typing Δ Γ v2 b Ω2 →
      Usage.SeqGuard Γ Ω1 Ω2 →
      Typing Δ Γ (.pair v1 v2) (.prod a b) (Usage.seq Ω1 Ω2)

  | vInl {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v a Ω →
      Kinding Δ b .type →
      Typing Δ Γ (.inl v) (.sum a b) Ω

  | vInr {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a b : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v b Ω →
      Kinding Δ a .type →
      Typing Δ Γ (.inr v) (.sum a b) Ω

  | vLam {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {a b : Ty tv d}
      {e : Expr tv d (n + 1)} {Ω : Usage d (n + 1)} :
      Kinding Δ a .type →
      Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ) e b Ω →
      Cut.NoMayCut Ω.C →
      Usage.checkBinder 0 (Modality.meet (tyMod Δ a) m) Ω = true →
      Usage.CapturesWf r Γ (Usage.closeUsage r m (Usage.popVar Ω)) →
      a.wfAt r = true →
      b.wfAt r = true →
      Typing Δ Γ (.lam r m a e) (.arrow r m a b) (Usage.closeUsage r m (Usage.popVar Ω))

  -- Expression rules (`s = .expr`)
  | tVal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v a Ω →
      Typing Δ Γ (.val v) a Ω

  | tApp {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v1 v2 : Val tv d n} {r : Reg d} {m : Modality}
      {a b : Ty tv d} {Ω1 Ω2 : Usage d n} :
      Typing Δ Γ v1 (.arrow r m a b) Ω1 →
      Typing Δ Γ v2 a Ω2 →
      Upper.le .u1 m.upper = true →
      Usage.SeqGuard Γ Ω1 Ω2 →
      Typing Δ Γ (.app v1 v2) b (Usage.seq Ω1 Ω2)

  | tLet {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {e1 : Expr tv d n} {e2 : Expr tv (d + 1) (n + 1)}
      {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {Ω1 : Usage d n} {Ω2 : Usage (d + 1) (n + 1)} :
      Typing Δ Γ e1 a Ω1 →
      Kinding Δ a .type →
      Typing Δ (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ.shiftR) e2 bBody Ω2 →
      Usage.checkBinder 0 (tyMod Δ a) Ω2 = true →
      bBody.strengthen = some b →
      Usage.SeqGuard Γ Ω1 (Usage.shiftUsage (Usage.popVar Ω2)) →
      Typing Δ Γ (.letIn e1 e2) b (Usage.seq Ω1 (Usage.shiftUsage (Usage.popVar Ω2)))

  | tSplit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a1 a2 b : Ty tv d}
      {e : Expr tv d (n + 2)} {Ω1 : Usage d n} {Ω2 : Usage d (n + 2)} :
      Typing Δ Γ v (.prod a1 a2) Ω1 →
      Typing Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ)) e b Ω2 →
      Usage.checkBinder 0 (tyMod Δ a2) Ω2 = true →
      Usage.checkBinder 1 (tyMod Δ a1) Ω2 = true →
      Usage.SeqGuard Γ Ω1 (Usage.popVar (Usage.popVar Ω2)) →
      Typing Δ Γ (.split v e) b (Usage.seq Ω1 (Usage.popVar (Usage.popVar Ω2)))

  | tCase {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a1 a2 b : Ty tv d}
      {e1 e2 : Expr tv d (n + 1)} {Ωv : Usage d n} {Ω1 Ω2 : Usage d (n + 1)} :
      Typing Δ Γ v (.sum a1 a2) Ωv →
      Typing Δ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ) e1 b Ω1 →
      Typing Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ) e2 b Ω2 →
      Usage.checkBinder 0 (tyMod Δ a1) Ω1 = true →
      Usage.checkBinder 0 (tyMod Δ a2) Ω2 = true →
      Usage.SeqGuard Γ Ωv (Usage.join (Usage.popVar Ω1) (Usage.popVar Ω2)) →
      Typing Δ Γ (.case v e1 e2) b (Usage.seq Ωv (Usage.join (Usage.popVar Ω1) (Usage.popVar Ω2)))

  | tFix {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {r : Reg d} {a : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v (.arrow r Modality.any a a) Ω →
      Usage.CapturesWf r Γ Ω →
      Typing Δ Γ (.fix v) a
        { U := fun z => Modality.mul Modality.any (Ω.U z)
        , K := fun z k => Upper.mul .uomega (Ω.K z k)
        , B := fun _ => .u0
        , C := Cut.empty }

  | tAbsurd {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n} {a : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v .bot Ω →
      Typing Δ Γ (.absurd v) a (Usage.vac Ω)

  | tBorrowLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {x : Fin n} {bk : BorrowKind}
      {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {Ω : Usage (d + 1) (n + 1)} :
      Upper.le bk.toUpper (effMod (Γ.get x).mod (Γ.get x).loans).upper = true →
      Typing Δ
        (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ.get x).ty.shiftR, bk.toRefMod, []⟩
          (Ctx.addLoan Γ.shiftR x ⟨0, bk⟩))
        e bBody Ω →
      Usage.checkBinder 0 bk.toRefMod Ω = true →
      bBody.strengthen = some b →
      Typing Δ Γ (.borrowLocal bk x e) b (borrowLocalUsage x bk Ω)

  | tBorrowOuter {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Fin d} {x : Fin n} {bk : BorrowKind}
      {e : Expr tv d (n + 1)} {b : Ty tv d} {Ω : Usage d (n + 1)} :
      (Γ.get x).ty.wfAt (.local r) = true →
      Upper.le bk.toUpper (effMod (Γ.get x).mod (Γ.get x).loans).upper = true →
      Typing Δ
        (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ.get x).ty, bk.toRefMod, []⟩
          (Ctx.addLoan Γ x ⟨r, bk⟩))
        e b Ω →
      Usage.checkBinder 0 bk.toRefMod Ω = true →
      Typing Δ Γ (.borrowOuter r bk x e) b (borrowOuterUsage r x bk Ω)

  | tEndReg {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {k : Fin d} {e : Expr tv d n} {b : Ty tv d} {Ω : Usage d n} :
      b.survivesCut k = true →
      Typing Δ (Ctx.cut k Γ) e b Ω →
      Typing Δ Γ (.endReg k e) b (endRegUsage Γ k b Ω)

  | tNew {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v : Val tv d n} {a : Ty tv d} {Ω : Usage d n} :
      (tyMod Δ a).lower = .l0 →
      Kinding Δ a .type →
      Typing Δ Γ v a Ω →
      Typing Δ Γ (.refNew r v) (.ref r Modality.aff a) Ω

  | tGet {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {mRef : Modality} {v : Val tv d n}
      {a : Ty tv d} {Ω : Usage d n} :
      Upper.le .ueps mRef.upper = true →
      Upper.le .uomega (tyMod Δ a).upper = true →
      Kinding Δ a .type →
      Typing Δ Γ v (.ref r mRef a) Ω →
      Typing Δ Γ (.get v) a
        { Ω with U := fun z => Modality.mul Modality.bor (Ω.U z) }

  | tReplace {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {v1 v2 : Val tv d n} {a : Ty tv d}
      {Ω1 Ω2 : Usage d n} :
      Kinding Δ a .type →
      Typing Δ Γ v1 (.ref r Modality.aff a) Ω1 →
      Typing Δ Γ v2 a Ω2 →
      Usage.SeqGuard Γ Ω1 Ω2 →
      Typing Δ Γ (.replace v1 v2) a (Usage.seq Ω1 Ω2)

  | tReborrow {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r r' : Reg d} {m m' : Modality} {v : Val tv d n}
      {a : Ty tv d} {Ω : Usage d n} :
      Reg.le r' r = true →
      Modality.sat m m' = true →
      Upper.le .u1 m.upper = true →
      Kinding Δ a .unsized →
      Typing Δ Γ v (.ref r m a) Ω →
      Typing Δ Γ (.reborrow r' m' v) (.ref r' m' a)
        (Usage.scaleReborrow (if m' == Modality.any && m == Modality.aff then .ueps else .u1) r r' Ω)

  | tReborrowNested {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r1 r2 r' : Reg d} {m1 m2 m' : Modality}
      {v : Val tv d n} {a : Ty tv d} {Ω : Usage d n} :
      Reg.le r' r1 = true →
      Reg.le r' r2 = true →
      Upper.le .u1 m1.upper = true →
      Upper.le .u1 m2.upper = true →
      Modality.sat ⟨.l0, Upper.join m1.upper m2.upper⟩ m' = true →
      Kinding Δ a .unsized →
      Typing Δ Γ v (.ref r1 m1 (.ref r2 m2 a)) Ω →
      Typing Δ Γ (.reborrowNested r' m' v) (.ref r' m' a)
        (Usage.scaleReborrowNested (if m' == Modality.any && m1 == Modality.aff then .ueps else .u1) r1 r2 r' Ω)

  | tToDyn {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId}
      {v : Val tv d n} {bRet : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v (.ref r m (.algPass r m sig aid)) Ω →
      Typing Δ Γ (.toDyn sig v) (.ref r m (.dyn sig bRet)) Ω

  | tProjRefFst {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
      {a1 a2 : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v (.ref r m (.prod a1 a2)) Ω →
      Typing Δ Γ (.projRef true v) (.ref r m a1) Ω

  | tProjRefSnd {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
      {a1 a2 : Ty tv d} {Ω : Usage d n} :
      Typing Δ Γ v (.ref r m (.prod a1 a2)) Ω →
      Typing Δ Γ (.projRef false v) (.ref r m a2) Ω

  | tSplitRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
      {a1 a2 b : Ty tv d} {e : Expr tv d (n + 2)} {Ω1 : Usage d n} {Ω2 : Usage d (n + 2)} :
      Typing Δ Γ v (.ref r m (.prod a1 a2)) Ω1 →
      Typing Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ)) e b Ω2 →
      Usage.checkBinder 0 m Ω2 = true →
      Usage.checkBinder 1 m Ω2 = true →
      Usage.SeqGuard Γ Ω1 (Usage.popVar (Usage.popVar Ω2)) →
      Typing Δ Γ (.splitRef v e) b (Usage.seq Ω1 (Usage.popVar (Usage.popVar Ω2)))

  | tCaseRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality} {v : Val tv d n}
      {a1 a2 b : Ty tv d} {e1 e2 : Expr tv d (n + 1)} {Ωv : Usage d n} {Ω1 Ω2 : Usage d (n + 1)} :
      Typing Δ Γ v (.ref r m (.sum a1 a2)) Ωv →
      Typing Δ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ) e1 b Ω1 →
      Typing Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ) e2 b Ω2 →
      Usage.checkBinder 0 m Ω1 = true →
      Usage.checkBinder 0 m Ω2 = true →
      Usage.SeqGuard Γ Ωv (Usage.join (Usage.popVar Ω1) (Usage.popVar Ω2)) →
      Typing Δ Γ (.caseRef v e1 e2) b (Usage.seq Ωv (Usage.join (Usage.popVar Ω1) (Usage.popVar Ω2)))

  | tWithAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {sig : SigId} {aid : AlgId} {vAlg : Val tv d n} {e : Expr tv d (n + 1)}
      {bRet : Ty tv d} {Ωf : Usage d n} {Ωe : Usage d (n + 1)} :
      Typing Δ Γ vAlg (.algPass rAlg m0 sig aid) Ωf →
      Reg.le r rAlg = true →
      Typing Δ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ) e bRet Ωe →
      Usage.checkBinder 0 m0 Ωe = true →
      Usage.SeqGuard Γ Ωf (Usage.popVar Ωe) →
      Typing Δ Γ (.withAlgPass r vAlg e) bRet (Usage.seq Ωf (Usage.popVar Ωe))

  | tWithAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r rAlg : Reg d} {m0 : Modality}
      {g : ProtoId} {proto : ProtoSchema (Ty 0 0)} {aid : AlgId} {vAlg : Val tv d n}
      {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d}
      {Ωf : Usage d n} {Ωb : Usage (d + 1) (n + 1)} :
      Δ.protos g = some proto →
      Typing Δ Γ vAlg (.algAct rAlg m0 g bRet aid) Ωf →
      Reg.le r rAlg = true →
      Upper.le .u1 m0.upper = true →
      Typing Δ (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ.shiftR) e bBody Ωb →
      Usage.checkBinder 0 m0 Ωb = true →
      bBody.strengthen = some bRet →
      Usage.SeqGuard Γ Ωf (Usage.shiftUsage (Usage.popVar Ωb)) →
      Typing Δ Γ (.withAlgAct r vAlg e) bRet (Usage.seq Ωf (Usage.shiftUsage (Usage.popVar Ωb)))

  /-- **Isomorphic recursion introduction (`v-roll`).**  A value of the one-step unfolding
      `A[α := μα.A]` inhabits the recursive type `μα.A`.  Usage passes through unchanged. -/
  | vRoll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n}
      {body : Ty (tv + 1) d} {Ω : Usage d n} :
      Typing Δ Γ v (body.instTV (.mu body)) Ω →
      Typing Δ Γ (.roll v) (.mu body) Ω

  /-- **Isomorphic recursion elimination (`t-unroll`).**  Unrolling a closed recursive value
      binds its one-step unfolding `A[α := μα.A]` for the body, mirroring the runtime rule
      `rUnroll` (which binds the payload type `a` of `.mu a`). -/
  | tUnroll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {v : Val tv d n}
      {body : Ty (tv + 1) d} {e : Expr tv d (n + 1)} {b : Ty tv d}
      {Ω1 : Usage d n} {Ω2 : Usage d (n + 1)} :
      Typing Δ Γ v (.mu body) Ω1 →
      Typing Δ (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ)
        e b Ω2 →
      Usage.checkBinder 0 (tyMod Δ (body.instTV (.mu body))) Ω2 = true →
      Usage.SeqGuard Γ Ω1 (Usage.popVar Ω2) →
      Typing Δ Γ (.unroll v e) b (Usage.seq Ω1 (Usage.popVar Ω2))

  /-- The active algebra token `algAct` is a value of its own algebra type (the lean counterpart
      of the paper's `v-alg-act`, whose handler payload the erased token does not carry).  This
      rule is what makes an active `with-alg` scope (`tWithAlgAct`) reachable. -/
  | vAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality}
      {g : ProtoId} {ret : Ty tv d} {aid : AlgId} :
      Kinding Δ ret .type →
      Typing Δ Γ (.algAct r m g ret aid) (.algAct r m g ret aid) Usage.zero

  /-- The passive algebra token `algPass` is a value of its own algebra type (the lean
      counterpart of the paper's `v-alg-pass`, whose field dictionary the erased token does not
      carry). -/
  | vAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {m : Modality}
      {sig : SigId} {aid : AlgId} :
      Typing Δ Γ (.algPass r m sig aid) (.algPass r m sig aid) Usage.zero

  | tResume {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {r : Reg d} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)}
      {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)} {vK v : Val tv d n}
      {bRet : Ty tv d} {Ω1 Ω2 : Usage d n} :
      Δ.protos g = some proto →
      Typing Δ Γ vK (.contD r Modality.lin g qD.val bRet) Ω1 →
      Typing Δ Γ v (Ty.liftClosed tv d (proto.payloadD qD beta)) Ω2 →
      Usage.SeqGuard Γ Ω1 Ω2 →
      Typing Δ Γ (.resume vK beta.val v) bRet (Usage.seq Ω1 Ω2)

end Irinquia
