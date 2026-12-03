import Modality
import Region
import Protocol
import ProtocolSpec
import LinearSpec
import BridgeSpec
import WitnessSpec
import Types
import Usage
import Syntax
import Typing
import Semantics
import Runtime
import Proofs.Modality
import Proofs.Region
import Proofs.Types
import Proofs.Usage
import Proofs.Protocol
import Proofs.Metatheory
import Proofs.TypingMeta
import Proofs.TypingMorph
import Proofs.TypingSubst
import Proofs.CellsMono
import Proofs.LevelUsage
import Proofs.LinAccounting
import Proofs.RValOblig
import Proofs.ObligFn
import Proofs.StoreLinear
import Proofs.Soundness
import Proofs.ContLinear
import Proofs.MainSoundness
import Proofs.ProtocolSim
import Proofs.Bridge
import Proofs.FaithfulBridge
import Proofs.EraseTyping
import Proofs.Witnesses

/-!
# Theorem catalogue

A paper-style index of the development, in the four layers of the architecture.  Every entry
restates a proved result and cites the module that owns its proof; no proof body is inlined
here, so this file is the human-readable table of contents of the formalization.

**Trusted-computing-base boundary.**  Every type, judgment, constant, helper function and
witness program that occurs in a theorem *statement* below lives in a root module of `prf/`
(`ProtocolSpec`, `Runtime`, `LinearSpec`, `BridgeSpec`, `WitnessSpec`, …) inside the
`Irinquia` namespace — never in `prf/Proofs/`.  `Proofs.*` appears only in the `import`
header and in proof bodies (after `:=`).  Conversely every root module other than this
one is *specification only*: it declares no `theorem`/`lemma`/`axiom` at all, and
`prf/Proofs/*.lean` introduces no global `instance`, `opaque` or syntax declaration.
An auditor therefore reads `prf/*.lean` and this file's signatures only;
`prf/Proofs/*.lean` is untrusted and is checked mechanically by
`scripts/axiom_audit.py`.

* **Layer 0** — the static core: the modality semiring and its order, regions, type
  strengthening, the usage discipline, the bipartite protocol metatheory and erasure.
* **Layer 1** — the dynamic CEK machine: store typing, the exclusion of the `.leaked` and
  `.reentered` traps, the single-shot continuation accounting, and progress / preservation /
  no-trap for the covered configuration typing.
* **Layer 2 → Layer 1** — the single unified erasure bridge: specification `BridgeSpec`,
  metatheory `Proofs.Bridge`.
* **Witnesses** — the four representative end-to-end programs: data `WitnessSpec`,
  derivations `Proofs.Witnesses`.
-/

namespace Irinquia.Theorems

/-! ## Layer 0 — static core -/

/-! ### Modality: semiring laws and the approximation order -/

theorem modality_sat_refl (m : Modality) :
    Modality.sat m m = true :=
  Proofs.modality_sat_refl m

theorem modality_sat_trans (a b c : Modality) :
    Modality.sat a b = true → Modality.sat b c = true → Modality.sat a c = true :=
  Proofs.modality_sat_trans a b c

theorem modality_sat_antisymm (a b : Modality) :
    Modality.sat a b = true → Modality.sat b a = true → a = b :=
  Proofs.modality_sat_antisymm a b

/-! ### Regions and type strengthening -/

theorem reg_le_refl {d : Nat} (r : Reg d) :
    Reg.le r r = true :=
  Proofs.reg_le_refl r

theorem reg_le_trans {d : Nat} (a b c : Reg d) :
    Reg.le a b = true → Reg.le b c = true → Reg.le a c = true :=
  Proofs.reg_le_trans a b c

theorem reg_strengthen_shift {d : Nat} (r : Reg d) :
    r.shift.strengthen = some r :=
  Proofs.reg_strengthen_shift r

theorem ty_strengthen_shiftR {tv d : Nat} (a : Ty tv d) :
    a.shiftR.strengthen = some a :=
  Proofs.ty_strengthen_shiftR a

/-! ### Leftover context and modality subtraction -/

theorem modality_le_refl (m : Modality) :
    Modality.le m m = true :=
  Proofs.modality_le_refl m

theorem modality_le_trans (a b c : Modality) :
    Modality.le a b = true → Modality.le b c = true → Modality.le a c = true :=
  Proofs.modality_le_trans a b c

theorem modality_use_discharged {m m' : Modality} :
    Modality.use m = some m' → m'.discharged = true :=
  Proofs.modality_use_discharged

theorem ctx_le_refl {tv d n : Nat} (Γ : Ctx tv d n) :
    CtxLe Γ Γ :=
  Proofs.ctx_le_refl Γ

theorem ctx_le_trans {tv d n : Nat} {Γ1 Γ2 Γ3 : Ctx tv d n} :
    CtxLe Γ1 Γ2 → CtxLe Γ2 Γ3 → CtxLe Γ1 Γ3 :=
  Proofs.ctx_le_trans

/-! ### Bipartite protocol metatheory -/

theorem fire_det {s : PState proto} {a : PState.Action s} {s' s'' : PState proto}
    (h1 : PState.fire s a = some s') (h2 : PState.fire s a = some s'') : s' = s'' :=
  Proofs.fire_det h1 h2

theorem run_side_det {k : Nat} {s t u : PState proto}
    (h1 : ProtoRun proto k s t) (h2 : ProtoRun proto k s u) : t.side = u.side :=
  Proofs.run_side_det h1 h2

theorem cycle_parity {k : Nat} {s : PState proto} (h : ProtoRun proto k s s) :
    parity k = false :=
  Proofs.cycle_parity h

theorem terminal_iff_abortOnly (s : PState proto) :
    (¬ ∃ s', ProtoStep proto s s') ↔ PState.AbortOnly s :=
  Proofs.terminal_iff_abortOnly s

theorem run_row_frozen {k : Nat} {c c' : ProtoCfg proto} (h : CfgRun proto k c c') :
    c'.row = c.row :=
  Proofs.run_row_frozen h

theorem mergeAll_sound {l : List (Branch proto)} {s : PState proto}
    (h : mergeAll l = some (.live s)) : ∀ b ∈ l, b = .bot ∨ b = .live s :=
  Proofs.mergeAll_sound h

/-! ### Erasure is stale-access free -/

theorem no_dangled_on_well_typed {e : Expr 0 0 0} {a : Ty 0 0} {Γ_out : Ctx 0 0 0} :
    Typing TyEnv.empty Ctx.empty e a Γ_out →
    ¬ Step (.running (erase e) [] srcS []) (.trapped .dangled) :=
  Proofs.no_dangled_on_well_typed

/-! ### Layer 2 static metatheory (`Typing`) -/

theorem typing_weakening {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n m : Nat}
    {Γ_in Γ_out : Ctx tv d n} {Γ'_in : Ctx tv d m} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (ρ : Fin n → Fin m)
    (hinj : ∀ x y : Fin n, ρ x = ρ y → x = y)
    (hΓ : ∀ x : Fin n, Γ'_in.get (ρ x) = Γ_in.get x)
    (hloans : ∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) → (Γ'_in.get z).loans = []) :
    ∃ Γ'_out : Ctx tv d m,
      Typing Δ Γ'_in (renTerm ρ t) a Γ'_out ∧
      (∀ x : Fin n, Γ'_out.get (ρ x) = Γ_out.get x) ∧
      (∀ z : Fin m, (∀ x : Fin n, ρ x ≠ z) →
        (Γ'_out.get z).ty = (Γ'_in.get z).ty ∧
        (Γ'_out.get z).mod.lower = (Γ'_in.get z).mod.lower ∧
        (Γ'_out.get z).loans = []) := by
  obtain ⟨Γ'_out, hty, hwk⟩ := Proofs.typing_weakening ht m ρ Γ'_in hinj hΓ hloans
  exact ⟨Γ'_out, hty, hwk.img,
    fun z hz => ⟨hwk.offTy z hz, hwk.offLower z hz, hwk.offLoans z hz⟩⟩

theorem typing_shiftReg {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out) :
    Typing Δ Γ_in.shiftR (shiftRTerm t) a.shiftR Γ_out.shiftR :=
  Proofs.typing_shiftReg ht

theorem typing_subst {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_mid Γ_out : Ctx tv d n} {v : Val tv d n} {t : Term s tv d (n + 1)}
    {a b : Ty tv d} {m m_out : Modality}
    (hv : Typing Δ Γ_in v a Γ_mid)
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_mid) t b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hdis : m_out.discharged = true)
    (hlower : m.lower = .l0 → ∀ z : Fin n, (Γ_in.get z).mod.lower = (Γ_mid.get z).mod.lower)
    (hupper : m.upper = .uomega → ∀ z : Fin n, (Γ_mid.get z).mod.upper = (Γ_in.get z).mod.upper)
    (hzero : m.upper = .u0 → Γ_mid = Γ_in)
    (hnb0 : notBorrowedTerm 0 t = true)
    (hsafe : ∀ z : Fin n, hasFreeVar z v = true →
      (Γ_in.get z).ty.wfAt .topReg = true ∧ (Γ_in.get z).loans = [] ∧
      notBorrowedTerm z.succ t = true)
    (hna : noAbsurdTerm t = true) :
    Typing Δ Γ_in (subTerm0 v t) b Γ_out :=
  Proofs.typing_subst_noAbsurd hv ht hna hdis hlower hupper hzero hnb0 hsafe

/-! ## Layer 1 — dynamic CEK machine safety -/

/-! ### Store typing -/

theorem storeOk_length {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    S.length = ST.length :=
  Proofs.storeOk_length h

theorem storeOk_cell {ST : StoreTy} {S : Store} (h : StoreOk ST S) (j : Nat) :
    CellOk ST S j :=
  Proofs.storeOk_cell h j

theorem storeOk_append_active {ST : StoreTy} {S : Store} (h : StoreOk ST S) :
    StoreOk (ST ++ [RegTy.active []]) (S ++ [RegionState.active []]) :=
  Proofs.storeOk_append_active h

theorem storeOk_free {ST : StoreTy} {S : Store} {i : Nat}
    (h : StoreOk ST S) (hi : i < ST.length) (hab : ActiveBelow (i + 1) ST) :
    StoreOk (storeTyFree ST i) (storeFree S i) :=
  Proofs.storeOk_free h hi hab

theorem storeOk_update {ST : StoreTy} {S : Store} {l : Loc} {cells : List RTy}
    {v : EVal 0} {a : RTy} (h : StoreOk ST S) (hst : ST[l.regId]? = some (.active cells))
    (hcell : cells[l.cellId]? = some a) (hlin : a.isLinRes = false)
    (hv : RTyping ST (l.regId + 1) RCtx.empty v a) :
    StoreOk ST (storeUpdate S l v) :=
  Proofs.storeOk_update h hst hcell hlin hv

theorem storeOk_storeConsumeLinear {ST : StoreTy} {S : Store} (h : StoreOk ST S) (l : Loc) :
    StoreOk ST (storeConsumeLinear S l) :=
  Proofs.storeOk_storeConsumeLinear h l

/-! ### Trap exclusion: `.leaked` and `.reentered` -/

theorem leaked_untypable {S : Store} [LinFresh S] {j : Nat} {cells : List RCell}
    (hj : S[j]? = some (.active cells)) : hasUnconsumedLinR cells = false :=
  Proofs.leaked_untypable hj

theorem reentered_used_marks : ∀ (K : List ContCell) {k : ContId} {cell : ContCell},
    K[k]? = some cell → ∃ cell', (contMarkUsed K k)[k]? = some cell' ∧ cell'.used = true :=
  Proofs.reentered_used_marks

theorem reentered_untypable_aux {K : List ContCell} (k : ContId) {cell : ContCell}
    (hk : K[k]? = some cell) (hused : cell.used = true) : ¬ FreshK K :=
  Proofs.reentered_untypable_aux k hk hused

/-! ### Single-shot continuation accounting (`Proofs.ContLinear`) -/

theorem contOcc_subETerm (k : ContId) {n m : Nat} (σ : Fin n → EVal m) :
    ∀ {s : TermSort} (e : ETerm s n),
      contOcc k (subETerm σ e) =
        contOcc k e +
          finSum n (fun y => oblCount e y * contOcc k (σ y)) :=
  Proofs.contOcc_subETerm k σ

theorem cellsContOcc_mark : ∀ (K : List ContCell) {j : ContId} {cell : ContCell},
    K[j]? = some cell → cell.used = false → ∀ k : ContId,
      cellsContOcc k K = stackContOcc k cell.slice +
        cellsContOcc k (contMarkUsed K j) :=
  Proofs.cellsContOcc_mark

theorem contTableOk_markUsed {K : List ContCell} (h : ContTableOk K) (k : ContId) :
    ContTableOk (contMarkUsed K k) :=
  Proofs.contTableOk_markUsed h k

theorem contTableOk_alloc {K : List ContCell} (h : ContTableOk K) {slice : List Frame}
    (hs : ContSliceOk slice) : ContTableOk (contAlloc K slice) :=
  Proofs.contTableOk_alloc h hs

theorem exists_unused_of_accounting {e : EExpr 0} {F : List Frame} {K : List ContCell}
    {k : ContId} (h : ContAccounting e F K) (hocc : 0 < contOccCfg k e F K) :
    ∃ cell, K[k]? = some cell ∧ cell.used = false :=
  Proofs.exists_unused_of_accounting h hocc

theorem resume_reentered_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0} {cell : ContCell}
    (hcont : ContAccounting (.resume (.contD k) beta v) F K)
    (hkc : K[k]? = some cell) (hused : cell.used = true) : False :=
  Proofs.resume_reentered_unreachable hcont hkc hused

theorem resume_dangled_unreachable {F : List Frame} {K : List ContCell}
    {k : ContId} {beta : ActionId} {v : EVal 0}
    (hcont : ContAccounting (.resume (.contD k) beta v) F K)
    (hnone : K[k]? = none) : False :=
  Proofs.resume_dangled_unreachable hcont hnone

/-! ### Progress, preservation and no-trap (`Proofs.MainSoundness`) -/

theorem progress_lin_cov {st : MachineState} {b : RTy}
    (h : ConfigTypingLinCov st b) : st.isFinal ∨ ∃ st', Step st st' :=
  Proofs.progress_lin_cov h

theorem step_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → Step st st' → ConfigTypingLinCov st' b :=
  Proofs.step_preservation_lin_cov

theorem stepStar_preservation_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → StepStar st st' → ConfigTypingLinCov st' b :=
  Proofs.stepStar_preservation_lin_cov

theorem trapped_has_no_typing {t : Trap} {b : RTy} :
    ¬ ConfigTypingLinCov (.trapped t) b :=
  Proofs.ConfigTypingLinCov.notTrapped

theorem type_safety_no_trap_lin_cov {st st' : MachineState} {b : RTy} :
    ConfigTypingLinCov st b → StepStar st st' → ¬ st'.isTrapped :=
  Proofs.type_safety_no_trap_lin_cov

theorem step_deterministic {st st1 st2 : MachineState}
    (h1 : Step st st1) (h2 : Step st st2) : st1 = st2 :=
  Proofs.step_deterministic h1 h2

/-! ### Protocol simulation (`ProtocolSpec` ↔ `Semantics` / `ConfigTypingLinCov`) -/

theorem step_simulates_proto {proto : ProtoSchema (Ty 0 0)}
    {pcfg : ProtoCfg proto} {st st' : MachineState} {b : RTy}
    (hmatch : ConfigMatchesProto proto pcfg st b)
    (hstep : Step st st') :
    ∃ pcfg' : ProtoCfg proto,
      ProtoSimStep proto pcfg pcfg' ∧ ConfigMatchesProto proto pcfg' st' b :=
  Proofs.step_simulates_proto hmatch hstep

theorem stepStar_simulates_proto {proto : ProtoSchema (Ty 0 0)}
    {pcfg : ProtoCfg proto} {st st' : MachineState} {b : RTy}
    (hmatch : ConfigMatchesProto proto pcfg st b)
    (hstar : StepStar st st') :
    ∃ pcfg' : ProtoCfg proto,
      ProtoSimStar proto pcfg pcfg' ∧ ConfigMatchesProto proto pcfg' st' b :=
  Proofs.stepStar_simulates_proto hmatch hstar

/-! ## Layer 2 → Layer 1 — the single unified erasure bridge (`Proofs.Bridge`) -/

theorem bridge_erase_rtping {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat),
      1 ≤ bound → EnvBound σ bound →
      (∃ tys, ST[0]? = some (.active tys)) →
      RTyping ST bound (rtCtxP σ Γ) (erase t) (rtOfP σ a) :=
  Proofs.bridge_erase_rtping hp

theorem bridge_coverAll {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ S : Store, CoverAll S (erase t) :=
  Proofs.bridge_coverAll hp

theorem bridge_contOcc {tv : Nat} {s : TermSort} {d n : Nat}
    {Γ : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d} (hp : BridgeFrag Γ t a) :
    ∀ k : ContId, contOcc k (erase t) = 0 :=
  Proofs.bridge_contOcc hp

theorem bridge_init_typed {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ConfigTypingLinCov (.running (erase e) [] srcS [])
      (rtOfP (fun i => Fin.elim0 i) a) :=
  Proofs.bridge_init_typed hp

theorem source_type_safety_no_trap {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧ st'.isTrapped :=
  Proofs.source_type_safety_no_trap hp

theorem source_no_dangled {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧
      st' = .trapped .dangled :=
  Proofs.source_no_dangled hp

theorem source_no_reentered {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧
      st' = .trapped .reentered :=
  Proofs.source_no_reentered hp

theorem source_no_leaked {tv : Nat} {e : Expr tv 0 0} {a : Ty tv 0}
    (hp : BridgeFrag (Ctx.empty (tv := tv) (d := 0)) e a) :
    ¬ ∃ st', StepStar (.running (erase e) [] srcS []) st' ∧
      st' = .trapped .leaked :=
  Proofs.source_no_leaked hp

/-! ### Real `Typing` → `ConfigTypingLinCov` erasure bridge (`BridgeSpec`) -/

theorem erase_preserves_typing {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (hfrag : SupportedFrag Δ Γ_in t a)
    (ST : StoreTy) (bound : Nat) (σ : Fin d → Nat)
    (hb : 1 ≤ bound) (henv : EnvBound σ bound) (hanti : EnvAntiMono σ)
    (hST : ∀ r : Reg d, ∃ tys, ST[promptOf σ r]? = some (.active tys)) :
    RTyping ST bound (rtCtxP σ Γ_in) (erase t) (rtOfP σ a) :=
  Proofs.erase_preserves_typing ht hfrag ST bound σ hb henv hanti hST

theorem usage_preserves_coverAll {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (hfrag : SupportedFrag Δ Γ_in t a) :
    ∀ S : Store, CoverAll S (erase t) :=
  Proofs.usage_preserves_coverAll ht hfrag

theorem usage_preserves_linearity {tv : Nat} {Δ : TyEnv tv} {s : TermSort} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {t : Term s tv d n} {a : Ty tv d}
    (ht : Typing Δ Γ_in t a Γ_out)
    (hfrag : SupportedFrag Δ Γ_in t a) :
    ∀ z : Fin n, (Γ_in.get z).mod = Modality.lin →
      (tyMod Δ (Γ_in.get z).ty).lower = .l1 →
      ((Γ_out.get z).mod.lower = .l1 → oblCount (erase t) z = 0) ∧
      ((Γ_out.get z).mod.lower = .l0 → oblCount (erase t) z = 1) := by
  intro z hlin hty
  obtain ⟨_, c2, c3, _, _, _⟩ := Proofs.usage_lin_gen ht Γ_in a hfrag z rfl
  refine ⟨?_, ?_⟩
  · intro hout
    exact c2 (by rw [hlin]; exact ⟨rfl, rfl⟩) hout
  · exact c3 hlin hty

theorem usage_preserves_binderOK {tv : Nat} {Δ : TyEnv tv} {d n : Nat}
    {Γ_in Γ_out : Ctx tv d n} {a b : Ty tv d} {m m_out : Modality}
    {e : Expr tv d (n + 1)} {σ : Fin d → Nat}
    (ht : Typing Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b (Ctx.extend ⟨a, m_out, []⟩ Γ_out))
    (hfrag : SupportedFrag Δ (Ctx.extend ⟨a, m, []⟩ Γ_in) e b)
    (hdis : m_out.discharged = true)
    (haff : m.lower = .l1 → m.upper = .u1)
    (hmod : m.lower = (tyMod Δ a).lower) :
    BinderOK (rtOfP σ a) (erase e) :=
  Proofs.usage_preserves_binderOK ht hfrag hdis haff hmod

theorem usage_preserves_lin_cov {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    CoverAll srcS (erase e) ∧
    LinAccounting srcS (exprObligs srcS (erase e)) ∧
    NoConsumedLoc srcS (erase e) :=
  Proofs.usage_preserves_lin_cov ht hfrag

theorem usage_preserves_cont_1shot {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    (∀ k : ContId, contOcc k (erase e) = 0) ∧
    ContAccounting (erase e) [] [] :=
  Proofs.usage_preserves_cont_1shot ht hfrag

theorem typing_implies_config_typing_lin_cov {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a) :
    ConfigTypingLinCov (.running (erase e) [] srcS [])
      (rtOfP (fun i => Fin.elim0 i) a) :=
  Proofs.typing_implies_config_typing_lin_cov ht hfrag

theorem typing_soundness_no_trap {tv : Nat} {Δ : TyEnv tv}
    {e : Expr tv 0 0} {a : Ty tv 0} {Γ_out : Ctx tv 0 0}
    (ht : Typing Δ Ctx.empty e a Γ_out)
    (hfrag : SupportedFrag Δ Ctx.empty e a)
    {st' : MachineState}
    (hstar : StepStar (.running (erase e) [] srcS []) st') :
    ConfigTypingLinCov st' (rtOfP (fun i => Fin.elim0 i) a) ∧
    (st'.isFinal ∨ ∃ st'', Step st' st'') ∧
    ¬ st'.isTrapped ∧
    st' ≠ .trapped .dangled ∧
    st' ≠ .trapped .leaked ∧
    st' ≠ .trapped .reentered :=
  Proofs.typing_soundness_no_trap ht hfrag hstar

/-! ## Witnesses (`Proofs.Witnesses`) -/

/-! ### 1. Linear capability lifecycle -/

theorem lin_lifecycle_typed : ConfigTypingLinCov lcInit .unit :=
  Proofs.lc_init_typed

theorem lin_lifecycle_star : StepStar lcInit lcFinal :=
  Proofs.lc_star

theorem lin_lifecycle_final : ConfigTypingLinCov lcFinal .unit :=
  Proofs.lc_final_typed

theorem lin_lifecycle_no_trap :
    ¬ ∃ st', StepStar lcInit st' ∧ st'.isTrapped :=
  Proofs.lc_no_trap

/-! ### 2. Mutable reference and fixed point -/

theorem ref_lifecycle_typed : ConfigTypingLinCov rfInit .unit :=
  Proofs.rf_init_typed

theorem ref_lifecycle_star : StepStar rfInit rfFinal :=
  Proofs.rf_star

theorem ref_lifecycle_no_trap :
    ¬ ∃ st', StepStar rfInit st' ∧ st'.isTrapped :=
  Proofs.rf_no_trap

theorem fix_lifecycle_typed : ConfigTypingLinCov fixInit .unit :=
  Proofs.fix_init_typed

theorem fix_lifecycle_no_trap :
    ¬ ∃ st', StepStar fixInit st' ∧ st'.isTrapped :=
  Proofs.fix_no_trap

/-! ### 3. Single-shot delimited continuation -/

theorem capture_chain_typed : ConfigTypingLinCov capInit .unit :=
  Proofs.cap_init_typed

theorem capture_chain_star : StepStar capInit capFinal :=
  Proofs.cap_star

theorem capture_cell_marked_used : (contMarkUsed capK1 0)[0]? = some ⟨true, ccSlice⟩ :=
  Proofs.cap_cell_used

theorem capture_chain_no_trap :
    ¬ ∃ st', StepStar capInit st' ∧ st'.isTrapped :=
  Proofs.cap_no_trap

/-! ### 4. The unified Layer 2 fragment -/

theorem unified_program_typable :
    ∃ Γ_out : Ctx 0 0 0, Typing wEnv Ctx.empty xProg (.unit : Ty 0 0) Γ_out :=
  Proofs.xProg_typable

theorem unified_program_in_fragment :
    BridgeFrag (Ctx.empty (tv := 0) (d := 0)) xProg (.unit : Ty 0 0) :=
  Proofs.xProg_pfrag

theorem unified_program_init_typed :
    ConfigTypingLinCov (.running (erase xProg) [] srcS []) (.unit : RTy) :=
  Proofs.xProg_init_typed

theorem unified_program_star :
    StepStar (.running (erase xProg) [] srcS []) yFinal :=
  Proofs.xProg_star

theorem unified_program_final_typed : ConfigTypingLinCov yFinal (.unit : RTy) :=
  Proofs.xProg_final_typed

theorem unified_program_no_trap :
    ¬ ∃ st', StepStar (.running (erase xProg) [] srcS []) st' ∧ st'.isTrapped :=
  Proofs.xProg_no_trap

end Irinquia.Theorems
