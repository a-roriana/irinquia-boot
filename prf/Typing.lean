import Modality
import Region
import Protocol
import Types
import Usage
import Syntax

namespace Irinquia

/-- Unified input-output leftover typing judgment `Δ; Γ_in ⊢_s t : A ⊣ Γ_out`. -/
inductive Typing : {tv : Nat} → (Δ : TyEnv tv) →
    {s : TermSort} → {d n : Nat} → Ctx tv d n → Term s tv d n → Ty tv d → Ctx tv d n → Prop where
  -- Value rules (`s = .val`)
  | vVar {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} {x : Fin n} {m' : Modality} :
      (Γ.get x).loans = [] →
      Modality.use (Γ.get x).mod = some m' →
      Typing Δ Γ (.var x) (Γ.get x).ty (Γ.setMod x m')

  | vUnit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n} :
      Typing Δ Γ .unit .unit Γ

  | vPair {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {v1 v2 : Val tv d n} {a b : Ty tv d} :
      Typing Δ Γ0 v1 a Γ1 →
      Typing Δ Γ1 v2 b Γ2 →
      Typing Δ Γ0 (.pair v1 v2) (.prod a b) Γ2

  | vInl {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {v : Val tv d n} {a b : Ty tv d} :
      Typing Δ Γ_in v a Γ_out →
      Kinding Δ b .type →
      Typing Δ Γ_in (.inl v b) (.sum a b) Γ_out

  | vInr {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {v : Val tv d n} {a b : Ty tv d} :
      Typing Δ Γ_in v b Γ_out →
      Kinding Δ a .type →
      Typing Δ Γ_in (.inr a v) (.sum a b) Γ_out

  | vLam {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_bodyIn Γ_bodyOut Γ_out : Ctx tv d n}
      {r : Reg d} {m : Modality} {a b : Ty tv d} {e : Expr tv d (n + 1)} {m_arg_out : Modality} :
      Kinding Δ a .type →
      ClosureCtx r m Γ_in Γ_bodyIn Γ_bodyOut Γ_out →
      Typing Δ (Ctx.extend ⟨a, Modality.meet (tyMod Δ a) m, []⟩ Γ_bodyIn) e b
        (Ctx.extend ⟨a, m_arg_out, []⟩ Γ_bodyOut) →
      m_arg_out.discharged = true →
      a.wfAt r = true →
      b.wfAt r = true →
      Typing Δ Γ_in (.lam r m a e) (.arrow r m a b) Γ_out

  -- Expression rules (`s = .expr`)
  | tVal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {v : Val tv d n} {a : Ty tv d} :
      Typing Δ Γ_in v a Γ_out →
      Typing Δ Γ_in (.val v) a Γ_out

  | tApp {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {v1 v2 : Val tv d n} {r : Reg d} {m : Modality} {a b : Ty tv d} :
      Typing Δ Γ0 v1 (.arrow r m a b) Γ1 →
      Typing Δ Γ1 v2 a Γ2 →
      Upper.le .u1 m.upper = true →
      Typing Δ Γ0 (.app v1 v2) b Γ2

  | tLet {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 : Ctx tv d n} {Γ2 : Ctx tv (d + 1) n}
      {e1 : Expr tv d n} {e2 : Expr tv (d + 1) (n + 1)}
      {a : Ty tv d} {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {m_x_out : Modality} {ls_x_out : List (Loan (d + 1))} :
      Typing Δ Γ0 e1 a Γ1 →
      Kinding Δ a .type →
      Typing Δ (Ctx.extend ⟨a.shiftR, tyMod Δ a, []⟩ Γ1.shiftR) e2 bBody
        (Ctx.extend ⟨a.shiftR, m_x_out, ls_x_out⟩ Γ2) →
      m_x_out.discharged = true →
      ls_x_out.filterMap Loan.strengthen = [] →
      bBody.strengthen = some b →
      Typing Δ Γ0 (.letIn e1 e2) b Γ2.popLocal

  | tSplit {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {v : Val tv d n} {a1 a2 b : Ty tv d} {e : Expr tv d (n + 2)}
      {m1_out m2_out : Modality} :
      Typing Δ Γ0 v (.prod a1 a2) Γ1 →
      Typing Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1)) e b
        (Ctx.extend ⟨a2, m2_out, []⟩ (Ctx.extend ⟨a1, m1_out, []⟩ Γ2)) →
      m2_out.discharged = true →
      m1_out.discharged = true →
      Typing Δ Γ0 (.split v e) b Γ2

  | tCase {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ_out : Ctx tv d n}
      {v : Val tv d n} {a1 a2 b : Ty tv d} {e1 e2 : Expr tv d (n + 1)}
      {m1_out m2_out : Modality} :
      Typing Δ Γ0 v (.sum a1 a2) Γ1 →
      Typing Δ (Ctx.extend ⟨a1, tyMod Δ a1, []⟩ Γ1) e1 b (Ctx.extend ⟨a1, m1_out, []⟩ Γ_out) →
      Typing Δ (Ctx.extend ⟨a2, tyMod Δ a2, []⟩ Γ1) e2 b (Ctx.extend ⟨a2, m2_out, []⟩ Γ_out) →
      m1_out.discharged = true →
      m2_out.discharged = true →
      Typing Δ Γ0 (.case v e1 e2) b Γ_out

  | tFix {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {v : Val tv d n} {r : Reg d} {a : Ty tv d} :
      Typing Δ Γ_in v (.arrow r Modality.any a a) Γ_out →
      Typing Δ Γ_in (.fix v) a Γ_out

  | tAbsurd {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_mid Γ_out : Ctx tv d n}
      {v : Val tv d n} {a : Ty tv d} :
      Typing Δ Γ_in v .bot Γ_mid →
      CtxSameShape Γ_mid Γ_out →
      (∀ z : Fin n, Upper.le (Γ_out.get z).mod.upper (Γ_mid.get z).mod.upper = true) →
      Typing Δ Γ_in (.absurd a v) a Γ_out

  | tBorrowLocal {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in : Ctx tv d n} {Γ_mid : Ctx tv (d + 1) n}
      {x : Fin n} {bk : BorrowKind} {e : Expr tv (d + 1) (n + 1)}
      {bBody : Ty tv (d + 1)} {b : Ty tv d}
      {m_ref_out : Modality} {ls_ref_out : List (Loan (d + 1))} :
      canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true →
      Typing Δ
        (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, bk.toRefMod, []⟩
          (Ctx.addLoan Γ_in.shiftR x ⟨.local 0, bk⟩))
        e bBody
        (Ctx.extend ⟨.ref (.local 0) bk.toRefMod (Γ_in.get x).ty.shiftR, m_ref_out, ls_ref_out⟩ Γ_mid) →
      m_ref_out.discharged = true →
      ls_ref_out.filterMap Loan.strengthen = [] →
      bBody.strengthen = some b →
      Typing Δ Γ_in (.borrowLocal bk x e) b Γ_mid.popLocal

  | tBorrowOuter {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Fin d} {x : Fin n} {bk : BorrowKind}
      {e : Expr tv d (n + 1)} {b : Ty tv d} {m_ref_out : Modality} :
      (Γ_in.get x).ty.wfAt (.local r) = true →
      canBorrow bk (Γ_in.get x).mod (Γ_in.get x).loans = true →
      Typing Δ
        (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, bk.toRefMod, []⟩
          (Ctx.addLoan Γ_in x ⟨.local r, bk⟩))
        e b (Ctx.extend ⟨.ref (.local r) bk.toRefMod (Γ_in.get x).ty, m_ref_out, []⟩ Γ_out) →
      m_ref_out.discharged = true →
      Typing Δ Γ_in (.borrowOuter r bk x e) b Γ_out

  | tEndReg {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {k : Fin d} {e : Expr tv d n} {b : Ty tv d} :
      b.survivesCut k = true →
      Typing Δ (Ctx.cut k Γ_in) e b Γ_out →
      Typing Δ Γ_in (.endReg k e) b Γ_out

  | tNew {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Reg d} {v : Val tv d n} {a : Ty tv d} :
      (tyMod Δ a).lower = .l0 →
      Kinding Δ a .type →
      a.wfAt r = true →
      Typing Δ Γ_in v a Γ_out →
      Typing Δ Γ_in (.refNew r v) (.ref r Modality.aff a) Γ_out

  | tGet {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Reg d} {mRef : Modality} {v : Val tv d n} {a : Ty tv d} :
      Upper.le .u1 mRef.upper = true →
      Upper.le .uomega (tyMod Δ a).upper = true →
      Kinding Δ a .type →
      Typing Δ Γ_in v (.ref r mRef a) Γ_out →
      Typing Δ Γ_in (.get v) a Γ_out

  | tReplace {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {r : Reg d} {v1 v2 : Val tv d n} {a : Ty tv d} :
      Kinding Δ a .type →
      Typing Δ Γ0 v1 (.ref r Modality.aff a) Γ1 →
      Typing Δ Γ1 v2 a Γ2 →
      Typing Δ Γ0 (.replace v1 v2) a Γ2

  | tReborrow {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r r' : Reg d} {m m' : Modality} {v : Val tv d n} {a : Ty tv d} :
      Reg.le r' r = true →
      Modality.sat m m' = true →
      Upper.le .u1 m.upper = true →
      Kinding Δ a .unsized →
      Typing Δ Γ_in v (.ref r m a) Γ_out →
      Typing Δ Γ_in (.reborrow r' m' v) (.ref r' m' a) Γ_out

  | tReborrowNested {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r1 r2 r' : Reg d} {m1 m2 m' : Modality} {v : Val tv d n} {a : Ty tv d} :
      Reg.le r' r1 = true →
      Reg.le r' r2 = true →
      Upper.le .u1 m1.upper = true →
      Upper.le .u1 m2.upper = true →
      Modality.sat ⟨.l0, Upper.join m1.upper m2.upper⟩ m' = true →
      Kinding Δ a .unsized →
      Typing Δ Γ_in v (.ref r1 m1 (.ref r2 m2 a)) Γ_out →
      Typing Δ Γ_in (.reborrowNested r' m' v) (.ref r' m' a) Γ_out

  | tToDyn {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId}
      {v : Val tv d n} {bRet : Ty tv d} :
      Typing Δ Γ_in v (.ref r m (.algPass r m sig aid)) Γ_out →
      Typing Δ Γ_in (.toDyn sig v) (.ref r m (.dyn sig bRet)) Γ_out

  | tProjRefFst {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 : Ty tv d} :
      Typing Δ Γ_in v (.ref r m (.prod a1 a2)) Γ_out →
      Typing Δ Γ_in (.projRef true v) (.ref r m a1) Γ_out

  | tProjRefSnd {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 : Ty tv d} :
      Typing Δ Γ_in v (.ref r m (.prod a1 a2)) Γ_out →
      Typing Δ Γ_in (.projRef false v) (.ref r m a2) Γ_out

  | tSplitRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 b : Ty tv d}
      {e : Expr tv d (n + 2)} {m1_out m2_out : Modality} :
      Typing Δ Γ0 v (.ref r m (.prod a1 a2)) Γ1 →
      Typing Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1)) e b
        (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ2)) →
      m2_out.discharged = true →
      m1_out.discharged = true →
      Typing Δ Γ0 (.splitRef v e) b Γ2

  | tCaseRef {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ_out : Ctx tv d n}
      {r : Reg d} {m : Modality} {v : Val tv d n} {a1 a2 b : Ty tv d}
      {e1 e2 : Expr tv d (n + 1)} {m1_out m2_out : Modality} :
      Typing Δ Γ0 v (.ref r m (.sum a1 a2)) Γ1 →
      Typing Δ (Ctx.extend ⟨.ref r m a1, m, []⟩ Γ1) e1 b
        (Ctx.extend ⟨.ref r m a1, m1_out, []⟩ Γ_out) →
      Typing Δ (Ctx.extend ⟨.ref r m a2, m, []⟩ Γ1) e2 b
        (Ctx.extend ⟨.ref r m a2, m2_out, []⟩ Γ_out) →
      m1_out.discharged = true →
      m2_out.discharged = true →
      Typing Δ Γ0 (.caseRef v e1 e2) b Γ_out

  | tWithAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {r rAlg : Reg d} {m0 : Modality} {sig : SigId} {aid : AlgId}
      {vAlg : Val tv d n} {e : Expr tv d (n + 1)} {bRet : Ty tv d} {m0_out : Modality} :
      Typing Δ Γ0 vAlg (.algPass rAlg m0 sig aid) Γ1 →
      Reg.le r rAlg = true →
      Typing Δ (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0, []⟩ Γ1) e bRet
        (Ctx.extend ⟨.algPass rAlg m0 sig aid, m0_out, []⟩ Γ2) →
      m0_out.discharged = true →
      Typing Δ Γ0 (.withAlgPass r vAlg e) bRet Γ2

  | tWithAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 : Ctx tv d n} {Γ2 : Ctx tv (d + 1) n}
      {r rAlg : Reg d} {m0 : Modality} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)} {aid : AlgId}
      {vAlg : Val tv d n} {e : Expr tv (d + 1) (n + 1)} {bBody : Ty tv (d + 1)} {bRet : Ty tv d}
      {m0_out : Modality} {ls0_out : List (Loan (d + 1))} :
      Δ.protos g = some proto →
      Typing Δ Γ0 vAlg (.algAct rAlg m0 g bRet aid) Γ1 →
      Reg.le r rAlg = true →
      Upper.le .u1 m0.upper = true →
      Typing Δ (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0, []⟩ Γ1.shiftR) e bBody
        (Ctx.extend ⟨.contP (.local 0) m0 g proto.q0.val, m0_out, ls0_out⟩ Γ2) →
      m0_out.discharged = true →
      ls0_out.filterMap Loan.strengthen = [] →
      bBody.strengthen = some bRet →
      Typing Δ Γ0 (.withAlgAct r vAlg e) bRet Γ2.popLocal

  /-- **Isomorphic recursion introduction (`v-roll`).** -/
  | vRoll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ_in Γ_out : Ctx tv d n}
      {v : Val tv d n} {body : Ty (tv + 1) d} :
      Typing Δ Γ_in v (body.instTV (.mu body)) Γ_out →
      Typing Δ Γ_in (.roll body v) (.mu body) Γ_out

  /-- **Isomorphic recursion elimination (`t-unroll`).** -/
  | tUnroll {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {v : Val tv d n} {body : Ty (tv + 1) d} {e : Expr tv d (n + 1)} {b : Ty tv d}
      {m_out : Modality} :
      Typing Δ Γ0 v (.mu body) Γ1 →
      Typing Δ (Ctx.extend ⟨body.instTV (.mu body), tyMod Δ (body.instTV (.mu body)), []⟩ Γ1)
        e b (Ctx.extend ⟨body.instTV (.mu body), m_out, []⟩ Γ2) →
      m_out.discharged = true →
      Typing Δ Γ0 (.unroll v e) b Γ2

  | vAlgAct {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {m : Modality} {g : ProtoId} {ret : Ty tv d} {aid : AlgId} :
      Kinding Δ ret .type →
      Typing Δ Γ (.algAct r m g ret aid) (.algAct r m g ret aid) Γ

  | vAlgPass {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ : Ctx tv d n}
      {r : Reg d} {m : Modality} {sig : SigId} {aid : AlgId} :
      Typing Δ Γ (.algPass r m sig aid) (.algPass r m sig aid) Γ

  | tResume {tv : Nat} {Δ : TyEnv tv} {d n : Nat} {Γ0 Γ1 Γ2 : Ctx tv d n}
      {r : Reg d} {g : ProtoId} {proto : ProtoSchema (Ty 0 0)}
      {qD : Fin proto.nD} {beta : Fin (proto.nActD qD)} {qP : Fin proto.nP}
      {mK : Modality} {vK v : Val tv d n} {bRet : Ty tv d} :
      Δ.protos g = some proto →
      proto.isResuming qD = true →
      proto.deltaD qD beta = .inl qP →
      (proto.obligD qD = .mustCleanup → mK.lower = .l1) →
      Upper.le .u1 mK.upper = true →
      Typing Δ Γ0 vK (.contD r mK g qD.val bRet) Γ1 →
      Typing Δ Γ1 v (Ty.liftClosed tv d (proto.payloadD qD beta)) Γ2 →
      Typing Δ Γ0 (.resume vK beta.val v) bRet Γ2

  /-- Explicit leftover-context subsumption/weakening (`Γ_mid ≤_ctx Γ_out`). -/
  | tSub {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
      {Γ_in Γ_mid Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} :
      Typing Δ Γ_in t a Γ_mid →
      CtxLe Γ_mid Γ_out →
      Typing Δ Γ_in t a Γ_out

end Irinquia
