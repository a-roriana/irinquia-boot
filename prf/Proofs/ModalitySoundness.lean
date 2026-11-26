import ModalityRuntime

/-!
# Layer 1.5 Modality, Linearity & Protocol Continuation Soundness

Proves Preservation, Progress, and Multi-Step No-Trap Safety (ruling out
`.dangled`, `.leaked`, and `.reentered`) for `ModalityRuntime.lean`, with every
goal discharged by the kernel (the CI gate checks the whole tree for admitted
goals) and no extra axioms beyond Lean's standard `propext` / `Quot.sound`.
-/

namespace Irinquia.Proofs

/-! ## 1. Type Well-Formedness & Modality Helpers -/

theorem lty_wf_mono {b1 b2 : Nat} {a : LTy} (h : a.wf b1) (hle : b1 ≤ b2) : a.wf b2 := by
  induction a with
  | unit => rfl
  | prod a1 a2 ih1 ih2 =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | linRes r =>
      simp only [LTy.wf, LTy.wfB, decide_eq_true_eq] at h ⊢
      omega
  | ref r m a1 _ =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, h.2⟩
  | contD k cb b ih =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, ih h.2⟩

theorem lower_meet_eq_l0 {m1 m2 : Modality} (h : (Modality.meet m1 m2).lower = .l0) :
    m1.lower = .l0 ∧ m2.lower = .l0 := by
  cases hm1 : m1.lower <;> cases hm2 : m2.lower <;> simp [Modality.meet, Lower.add, hm1, hm2] at h
  exact ⟨rfl, rfl⟩

theorem lval_l0_empty {ST KT bound v a O C}
    (h : LValTyping ST KT bound v a O C) (hl0 : a.modality.lower = .l0) :
    O = [] ∧ C = [] := by
  induction h with
  | vUnit => exact ⟨rfl, rfl⟩
  | vPair _ _ ih1 ih2 =>
      have ⟨h1, h2⟩ := lower_meet_eq_l0 hl0
      have ⟨ho1, hc1⟩ := ih1 h1
      have ⟨ho2, hc2⟩ := ih2 h2
      subst ho1; subst hc1; subst ho2; subst hc2
      exact ⟨rfl, rfl⟩
  | vLinLoc _ _ _ _ _ =>
      simp [LTy.modality, Modality.lin] at hl0
  | vRefLoc _ _ _ _ _ _ _ =>
      exact ⟨rfl, rfl⟩
  | vContD _ _ _ _ =>
      simp [LTy.modality, Modality.lin] at hl0

/-! ## 2. Value Strengthening & Obligation Region Bounds -/

theorem lval_strengthen {ST KT bound ob v a O C}
    (h : LValTyping ST KT bound v a O C) (hwf : a.wf ob) :
    LValTyping ST KT ob v a O C := by
  induction h with
  | vUnit => exact .vUnit
  | vPair _ _ ih1 ih2 =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true] at hwf
      exact .vPair (ih1 hwf.1) (ih2 hwf.2)
  | vLinLoc _ hst hc hmod hcons =>
      simp only [LTy.wf, LTy.wfB, decide_eq_true_eq] at hwf
      exact .vLinLoc hwf hst hc hmod hcons
  | vRefLoc _ hst hc hl0 hcons hty hsat =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact .vRefLoc hwf.1 hst hc hl0 hcons hty hsat
  | vContD hkt hused _ _ =>
      simp only [LTy.wf, LTy.wfB, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact .vContD hkt hused hwf.1 hwf.2

theorem lval_oblig_lt {ST KT bound v a O C}
    (h : LValTyping ST KT bound v a O C) :
    (∀ l ∈ O, l.regId < bound) ∧
    (∀ k ∈ C, ∀ ct, KT[k]? = some ct → ct.cBound ≤ bound) := by
  induction h with
  | vUnit => exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | vPair _ _ ih1 ih2 =>
      refine ⟨fun l hm => ?_, fun k hm ct hkt => ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact ih1.1 l h1
        · exact ih2.1 l h2
      · rcases List.mem_append.mp hm with h1 | h2
        · exact ih1.2 k h1 ct hkt
        · exact ih2.2 k h2 ct hkt
  | vLinLoc hlt _ _ _ _ =>
      refine ⟨fun l hm => ?_, (fun _ hm => nomatch hm)⟩
      simp at hm; subst hm; exact hlt
  | vRefLoc _ _ _ _ _ _ _ =>
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | vContD hkt _ hcb _ =>
      refine ⟨(fun _ hm => nomatch hm), fun k' hm ct' hkt' => ?_⟩
      simp at hm; subst hm
      rw [hkt] at hkt'; cases hkt'; exact hcb

theorem lexpr_oblig_lt {ST KT bound e a O C}
    (h : LExprTyping ST KT bound e a O C) :
    (∀ l ∈ O, l.regId < bound) ∧
    (∀ k ∈ C, ∀ ct, KT[k]? = some ct → ct.cBound ≤ bound) := by
  induction h with
  | eVal hv => exact lval_oblig_lt hv
  | eSeq _ _ _ ih1 ih2 =>
      refine ⟨fun l hm => ?_, fun k hm ct hkt => ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact ih1.1 l h1
        · exact ih2.1 l h2
      · rcases List.mem_append.mp hm with h1 | h2
        · exact ih1.2 k h1 ct hkt
        · exact ih2.2 k h2 ct hkt
  | eNewRegion _ ho hc _ => exact ⟨ho, hc⟩
  | eAllocLin _ _ => exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | eConsumeLin hv => exact lval_oblig_lt hv
  | eGet _ _ => exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | eReplace _ _ _ _ => exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | eResume hvK hkt _ _ hv _ =>
      have ⟨_, hcK⟩ := lval_oblig_lt hvK
      have ⟨hoV, hcV⟩ := lval_oblig_lt hv
      refine ⟨hoV, fun k' hm ct' hkt' => ?_⟩
      simp at hm
      rcases hm with rfl | hmem
      · exact hcK _ (by simp) ct' hkt'
      · exact hcV k' hmem ct' hkt'
  | eDropCont hvK _ _ _ => exact lval_oblig_lt hvK

theorem lstack_oblig_lt {ST KT bound F a b O C}
    (h : LStackTyping ST KT bound F a b O C) :
    (∀ l ∈ O, l.regId < bound) ∧
    (∀ k ∈ C, ∀ ct, KT[k]? = some ct → ct.cBound ≤ bound) := by
  induction h with
  | sNil => exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | sSeqCont _ he2 _ ih =>
      have ⟨ho2, hc2⟩ := lexpr_oblig_lt he2
      refine ⟨fun l hm => ?_, fun k hm ct hkt => ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact ho2 l h1
        · exact ih.1 l h2
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hc2 k h1 ct hkt
        · exact ih.2 k h2 ct hkt
  | sLetMark hle _ _ _ _ _ ih =>
      refine ⟨fun l hm => ?_, fun k hm ct hkt => ?_⟩
      · have := ih.1 l hm; omega
      · have := ih.2 k hm ct hkt; omega

/-! ## 3. Store & Continuation Monotonicity (`StoreMono`, `ContMono`) -/

theorem storeMono_refl (bound : Nat) (O : List Loc) (ST : LStoreTy) :
    StoreMono bound O ST ST :=
  ⟨fun _ cells _ hst => ⟨cells, hst, fun _ _ hc _ => hc⟩,
   fun _ _ _ cells _ hst hc _ _ => ⟨cells, hst, hc⟩,
   fun _ cells _ hst => ⟨cells, hst⟩⟩

theorem storeMono_trans {bound : Nat} {O : List Loc} {ST1 ST2 ST3 : LStoreTy}
    (h12 : StoreMono bound O ST1 ST2) (h23 : StoreMono bound O ST2 ST3) :
    StoreMono bound O ST1 ST3 := by
  refine ⟨fun j cells hj hst1 => ?_, fun l hl hlt cells ct hst1 hc hmod hcons => ?_,
          fun j cells hj hst3 => ?_⟩
  · obtain ⟨cells2, hst2, hl02⟩ := h12.1 j cells hj hst1
    obtain ⟨cells3, hst3, hl03⟩ := h23.1 j cells2 hj hst2
    exact ⟨cells3, hst3, fun c ct hc hl0 => hl03 c ct (hl02 c ct hc hl0) hl0⟩
  · obtain ⟨cells2, hst2, hc2⟩ := h12.2.1 l hl hlt cells ct hst1 hc hmod hcons
    exact h23.2.1 l hl hlt cells2 ct hst2 hc2 hmod hcons
  · obtain ⟨cells2, hst2⟩ := h23.2.2 j cells hj hst3
    exact h12.2.2 j cells2 hj hst2

theorem storeMono_sub {b1 b2 : Nat} {O1 O2 : List Loc} {ST ST' : LStoreTy}
    (h : StoreMono b2 O2 ST ST') (hb : b1 ≤ b2) (hO : ∀ l, l ∈ O1 → l ∈ O2) :
    StoreMono b1 O1 ST ST' :=
  ⟨fun j cells hj => h.1 j cells (by omega),
   fun l hl hlt => h.2.1 l (hO l hl) (by omega),
   fun j cells hj => h.2.2 j cells (by omega)⟩

theorem contMono_refl (C : List ContId) (KT : LContEnv) : ContMono C KT KT :=
  fun _ _ => rfl

theorem contMono_trans {C : List ContId} {KT1 KT2 KT3 : LContEnv}
    (h12 : ContMono C KT1 KT2) (h23 : ContMono C KT2 KT3) :
    ContMono C KT1 KT3 :=
  fun k hk => by rw [h23 k hk, h12 k hk]

theorem contMono_sub {C1 C2 : List ContId} {KT KT' : LContEnv}
    (h : ContMono C2 KT KT') (hC : ∀ k, k ∈ C1 → k ∈ C2) :
    ContMono C1 KT KT' :=
  fun k hk => h k (hC k hk)

theorem lval_mono {ST ST' : LStoreTy} {KT KT' : LContEnv} {b1 b2 : Nat}
    {v : LVal} {a : LTy} {O : List Loc} {C : List ContId}
    (h : LValTyping ST KT b1 v a O C)
    (hb : b1 ≤ b2)
    (hS : StoreMono b1 O ST ST')
    (hK : ContMono C KT KT') :
    LValTyping ST' KT' b2 v a O C := by
  induction h with
  | vUnit => exact .vUnit
  | vPair _ _ ih1 ih2 =>
      exact .vPair
        (ih1 (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_left _ hl))
             (contMono_sub hK (fun k hk => List.mem_append_left _ hk)))
        (ih2 (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_right _ hl))
             (contMono_sub hK (fun k hk => List.mem_append_right _ hk)))
  | vLinLoc hlt hst hc hmod hcons =>
      obtain ⟨cells', hst', hc'⟩ := hS.2.1 _ (by simp) hlt _ _ hst hc hmod hcons
      exact .vLinLoc (by omega) hst' hc' hmod hcons
  | vRefLoc hlt hst hc hl0 hcons hty hsat =>
      obtain ⟨cells', hst', hl0'⟩ := hS.1 _ _ hlt hst
      exact .vRefLoc (by omega) hst' (hl0' _ _ hc hl0) hl0 hcons hty hsat
  | vContD hkt hused hcb hwf =>
      rename_i k ct
      have hkt' : KT'[k]? = some ct := by rw [hK k (by simp)]; exact hkt
      exact .vContD hkt' hused (by omega) (lty_wf_mono hwf hb)

theorem lexpr_mono {ST ST' : LStoreTy} {KT KT' : LContEnv} {b1 b2 : Nat}
    {e : LExpr} {a : LTy} {O : List Loc} {C : List ContId}
    (h : LExprTyping ST KT b1 e a O C)
    (hb : b1 ≤ b2)
    (hS : StoreMono b1 O ST ST')
    (hK : ContMono C KT KT') :
    LExprTyping ST' KT' b2 e a O C := by
  induction h generalizing ST' KT' b2 with
  | eVal hv => exact .eVal (lval_mono hv hb hS hK)
  | eSeq _ hl0 _ ih1 ih2 =>
      exact .eSeq
        (ih1 hb (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_left _ hl))
                (contMono_sub hK (fun k hk => List.mem_append_left _ hk)))
        hl0
        (ih2 hb (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_right _ hl))
                (contMono_sub hK (fun k hk => List.mem_append_right _ hk)))
  | eNewRegion hwf ho hc hbody =>
      refine .eNewRegion (lty_wf_mono hwf hb)
        (fun l hl => by have := ho l hl; omega)
        (fun k hk ct hkt' => by
          rw [hK k hk] at hkt'
          have := hc k hk ct hkt'; omega)
        (fun ST'' KT'' i hi hlen hS' hK' =>
          hbody ST'' KT'' i (by omega) hlen
            (storeMono_trans hS (storeMono_sub hS' hb (fun _ hx => hx)))
            (contMono_trans hK hK'))
  | eAllocLin hlt hst =>
      obtain ⟨cells', hst', _⟩ := hS.1 _ _ hlt hst
      exact .eAllocLin (by omega) hst'
  | eConsumeLin hv => exact .eConsumeLin (lval_mono hv hb hS hK)
  | eGet hv hu => exact .eGet (lval_mono hv hb hS hK) hu
  | eReplace hv1 hv2 hwf hl0 =>
      exact .eReplace (lval_mono hv1 hb hS hK) (lval_mono hv2 hb hS hK) hwf hl0
  | eResume hvK hkt hused hAct hv hpay =>
      rename_i vK k beta v ct O_v C_v
      have hkt' : KT'[k]? = some ct := by rw [hK k (by simp)]; exact hkt
      exact .eResume
        (lval_mono hvK hb (storeMono_sub hS (Nat.le_refl _) (fun _ hx => nomatch hx))
          (contMono_sub hK (fun k' hk => by simp at hk; subst hk; simp)))
        hkt' hused hAct
        (lval_mono hv hb hS (contMono_sub hK (fun k' hk => List.mem_cons_of_mem _ hk)))
        hpay
  | eDropCont hvK hkt hused hoblig =>
      rename_i vK k ct
      have hkt' : KT'[k]? = some ct := by rw [hK k (by simp)]; exact hkt
      exact .eDropCont (lval_mono hvK hb hS hK) hkt' hused hoblig

theorem lslice_mono {ST ST' : LStoreTy} {KT KT' : LContEnv} {b1 b2 : Nat}
    {slice : List LFrame} {a b : LTy}
    (h : LSliceTyping ST KT b1 slice a b)
    (hb : b1 ≤ b2)
    (hS : StoreMono b1 [] ST ST')
    (hK : ContMono [] KT KT') :
    LSliceTyping ST' KT' b2 slice a b := by
  induction h with
  | slNil => exact .slNil
  | slSeqCont hl0 he2 _ ih =>
      exact .slSeqCont hl0 (lexpr_mono he2 hb hS hK) ih

theorem lslice_append {ST KT bound slice F a b c O_F C_F}
    (hsl : LSliceTyping ST KT bound slice a b)
    (hF : LStackTyping ST KT bound F b c O_F C_F) :
    LStackTyping ST KT bound (slice ++ F) a c O_F C_F := by
  induction hsl with
  | slNil => exact hF
  | slSeqCont hl0 he2 _ ih =>
      simpa using LStackTyping.sSeqCont hl0 he2 (ih hF)

theorem lstack_mono {ST ST' : LStoreTy} {KT KT' : LContEnv} {bound : Nat}
    {F : List LFrame} {a b : LTy} {O_F : List Loc} {C_F : List ContId}
    (h : LStackTyping ST KT bound F a b O_F C_F)
    (hlen : ST.length ≤ ST'.length)
    (hS : StoreMono bound O_F ST ST')
    (hK : ContMono C_F KT KT') :
    LStackTyping ST' KT' bound F a b O_F C_F := by
  induction h with
  | sNil => exact .sNil
  | sSeqCont hl0 he2 _ ih =>
      exact .sSeqCont hl0
        (lexpr_mono he2 (Nat.le_refl _)
          (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_left _ hl))
          (contMono_sub hK (fun k hk => List.mem_append_left _ hk)))
        (ih
          (storeMono_sub hS (Nat.le_refl _) (fun l hl => List.mem_append_right _ hl))
          (contMono_sub hK (fun k hk => List.mem_append_right _ hk)))
  | sLetMark hle hlt hst hfreed hwf _ ih =>
      obtain ⟨cells', hst', _⟩ := hS.1 _ _ (by omega) hst
      refine .sLetMark hle (by omega) hst' ?_ hwf
        (ih (storeMono_sub hS (by omega) (fun _ hx => hx)) hK)
      intro j cells hj1 hj2 hact
      obtain ⟨cells0, hact0⟩ := hS.2.2 j cells (by omega) hact
      exact hfreed j cells0 hj1 hj2 hact0

/-! ## 4. Store, Continuation Table & Accounting Lemmas -/

theorem list_lt_of_getElem?_eq_some {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  rw [List.getElem?_eq_some_iff] at h
  exact h.1

theorem lval_contD_inv {ST : LStoreTy} {KT : LContEnv} {bound : Nat} {vK : LVal}
    {k : ContId} {cb : Nat} {bRet : LTy} {O : List Loc} {C : List ContId}
    (h : LValTyping ST KT bound vK (.contD k cb bRet) O C) :
    vK = .contD k ∧ ∃ ct, KT[k]? = some ct ∧ ct.used = false ∧
      ct.cBound = cb ∧ ct.cBound ≤ bound ∧ ct.bRet = bRet ∧ ct.bRet.wf bound := by
  cases h with
  | vContD hkt hused hcb hwf => exact ⟨rfl, _, hkt, hused, rfl, hcb, rfl, hwf⟩

theorem storeMono_of_agree {bound : Nat} {O : List Loc} {ST ST' : LStoreTy}
    (h : ∀ j, j < bound → ST'[j]? = ST[j]?) :
    StoreMono bound O ST ST' :=
  ⟨fun j cells hj hst => ⟨cells, by rw [h j hj]; exact hst, fun _ _ hc _ => hc⟩,
   fun l _ hlt cells _ hst hc _ _ => ⟨cells, by rw [h l.regId hlt]; exact hst, hc⟩,
   fun j cells hj hst' => ⟨cells, by rw [← h j hj]; exact hst'⟩⟩

theorem lstoreOk_get_active {ST KT S j ctys}
    (h : LStoreOk ST KT S) (hst : ST[j]? = some (.active ctys)) :
    ∃ cells, S[j]? = some (.active cells) ∧
      cells.length = ctys.length ∧
      ∀ (c : Nat) (ct : LCellTy) (cell : LCell),
        ctys[c]? = some ct → cells[c]? = some cell →
        cell.mod = ct.mod ∧ cell.consumed = ct.consumed ∧ cell.locked = ct.locked ∧
        ct.ty.wf (j + 1) ∧ LValTyping ST KT (j + 1) cell.val ct.ty [] [] := by
  have hj := h.2 j
  rw [hst] at hj
  cases hs : S[j]? with
  | none => rw [hs] at hj; exact False.elim hj
  | some rs =>
      cases rs with
      | freed => rw [hs] at hj; exact False.elim hj
      | active cells =>
          rw [hs] at hj
          exact ⟨cells, rfl, hj.1, hj.2⟩

theorem lstoreOk_lookup_ok {ST KT S l ctys ct}
    (h : LStoreOk ST KT S)
    (hst : ST[l.regId]? = some (.active ctys))
    (hc : ctys[l.cellId]? = some ct) :
    ∃ cell, lStoreLookup S l = .ok cell ∧
      cell.mod = ct.mod ∧ cell.consumed = ct.consumed ∧ cell.locked = ct.locked ∧
      ct.ty.wf (l.regId + 1) ∧ LValTyping ST KT (l.regId + 1) cell.val ct.ty [] [] := by
  obtain ⟨cells, hs, hlen, hcells⟩ := lstoreOk_get_active h hst
  have hlt : l.cellId < cells.length := by
    have : l.cellId < ctys.length := by
      cases hget : ctys[l.cellId]? with
      | none => rw [hget] at hc; cases hc
      | some _ => exact list_lt_of_getElem?_eq_some hget
    omega
  refine ⟨cells[l.cellId], ?_, ?_⟩
  · unfold lStoreLookup
    rw [hs]
    simp [hlt]
  · exact hcells l.cellId ct cells[l.cellId] hc (by simp [hlt])

theorem lcontOk_get {ST : LStoreTy} {KT : LContEnv} {K : List LContCell} {k : ContId} {ct : LContTy}
    (h : LContOk ST KT K) (hkt : KT[k]? = some ct) :
    ∃ cell : LContCell, K[k]? = some cell ∧
      cell.used = ct.used ∧
      cell.proto = ct.proto ∧
      HEq cell.qD ct.qD ∧
      cell.bRet = ct.bRet ∧
      (ct.used = false → LSliceTyping ST KT ct.cBound cell.slice ct.bRet ct.bRet) := by
  have hk := h.2 k
  rw [hkt] at hk
  cases hkk : K[k]? with
  | none => rw [hkk] at hk; exact False.elim hk
  | some cell =>
      rw [hkk] at hk
      exact ⟨cell, rfl, hk⟩

theorem lcontOk_mono {ST ST' : LStoreTy} {KT KT' : LContEnv} {K : List LContCell}
    (h : LContOk ST KT K)
    (hKT : ∀ (k : ContId) (ct : LContTy), KT'[k]? = some ct → ct.used = false →
      KT[k]? = some ct ∧ StoreMono ct.cBound [] ST ST')
    (hKeq : KT'.length = KT.length)
    (hKmatch : ∀ (k : ContId), match KT'[k]?, K[k]? with
      | none, none => True
      | some (ct : LContTy), some (cell : LContCell) =>
          cell.used = ct.used ∧ cell.proto = ct.proto ∧ HEq cell.qD ct.qD ∧ cell.bRet = ct.bRet
      | _, _ => False) :
    LContOk ST' KT' K := by
  refine ⟨by rw [h.1, hKeq], fun k => ?_⟩
  have hm := hKmatch k
  cases hkt' : KT'[k]? with
  | none =>
      rw [hkt'] at hm
      cases hkk : K[k]? with
      | none => trivial
      | some _ => rw [hkk] at hm; exact False.elim hm
  | some ct =>
      rw [hkt'] at hm
      cases hkk : K[k]? with
      | none => rw [hkk] at hm; exact False.elim hm
      | some cell =>
          rw [hkk] at hm
          refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, fun hused => ?_⟩
          obtain ⟨hkt, hS⟩ := hKT k ct hkt' hused
          obtain ⟨cell0, hkk0, _, _, _, _, hsl⟩ := lcontOk_get h hkt
          rw [hkk] at hkk0; cases hkk0
          exact lslice_mono (hsl hused) (Nat.le_refl _) hS (fun _ hx => nomatch hx)

/-! ## 5. Preservation (`modality_step_preservation`) -/

theorem hasUnconsumedLin_false_of_discharged {ST : LStoreTy} {KT : LContEnv} {S : LStore}
    {i : Nat} {ctys : List LCellTy} {cells : List LCell}
    (hS : LStoreOk ST KT S)
    (hst : ST[i]? = some (LRegTy.active ctys))
    (hs : S[i]? = some (LRegState.active cells))
    (hdis : ∀ (c : Nat) (ct : LCellTy), ctys[c]? = some ct → ct.mod.lower = .l1 → ct.consumed = true) :
    hasUnconsumedLin cells = false := by
  unfold hasUnconsumedLin
  rw [List.any_eq_false]
  intro cell hmem
  obtain ⟨cells0, hs0, hlen, hcells⟩ := lstoreOk_get_active hS hst
  rw [hs] at hs0; cases hs0
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hmem
  have hclt : c < ctys.length := by omega
  have ⟨hmod, hcons, _, _, _⟩ := hcells c ctys[c] cells[c] (by simp [hclt]) (by simp [hc])
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  intro ⟨hl1, hfalse⟩
  rw [hmod] at hl1
  have htrue := hdis c ctys[c] (by simp [hclt]) hl1
  rw [hcons, htrue] at hfalse
  cases hfalse

theorem modality_step_preservation {st st' : LState} {b : LTy}
    (hcfg : LConfigTyping st b) (hstep : LStep st st') :
    LConfigTyping st' b := by
  cases hcfg with
  | @mk e F S K ST KT bound a _ O_e O_F C_e C_F hbound hact hStore hCont hExpr hStack hLin hContAcc =>
    cases hstep with
    | seqPush =>
        cases hExpr with
        | eSeq he1 hl0 he2 =>
            refine LConfigTyping.mk hbound hact hStore hCont he1
              (.sSeqCont hl0 he2 hStack) ?_ ?_
            · simpa [List.append_assoc] using hLin
            · simpa [List.append_assoc] using hContAcc

    | seqNext =>
        cases hExpr with
        | eVal hv =>
            cases hStack with
            | sSeqCont hl0 he2 hF =>
                have ⟨ho, hc⟩ := lval_l0_empty hv hl0
                subst ho; subst hc
                exact LConfigTyping.mk hbound hact hStore hCont he2 hF hLin hContAcc

    | regionEnter =>
        cases hExpr with
        | eNewRegion hwf ho hc hbody =>
            let i := ST.length
            have hSlen : S.length = i := hStore.1
            have hMono : StoreMono bound O_e ST ST := storeMono_refl bound O_e ST
            have hBody' := hbody ST KT i hbound rfl hMono (contMono_refl C_e KT)
            have hAgree : ∀ j, j < ST.length → (ST ++ [LRegTy.active []])[j]? = ST[j]? := by
              intro j hj; exact List.getElem?_append_left hj
            have hStMono : StoreMono bound O_F ST (ST ++ [.active []]) :=
              storeMono_of_agree (fun j hj => hAgree j (by omega))
            have hStore' : LStoreOk (ST ++ [.active []]) KT (S ++ [.active []]) := by
              refine ⟨by simp [hStore.1], fun j => ?_⟩
              by_cases hj : j < ST.length
              · have hsj : j < S.length := by omega
                rw [List.getElem?_append_left hj, List.getElem?_append_left hsj]
                have horig := hStore.2 j
                cases hstj : ST[j]? with
                | none =>
                    rw [hstj] at horig
                    cases hssj : S[j]? <;> simp [hssj] at horig ⊢
                | some rt =>
                    rw [hstj] at horig
                    cases rt with
                    | freed =>
                        cases hssj : S[j]? with
                        | none => rw [hssj] at horig; exact False.elim horig
                        | some rs => cases rs <;> simp [hssj] at horig ⊢
                    | active ctys =>
                        cases hssj : S[j]? with
                        | none => rw [hssj] at horig; exact False.elim horig
                        | some rs =>
                            cases rs with
                            | freed => rw [hssj] at horig; exact False.elim horig
                            | active cells =>
                                rw [hssj] at horig
                                refine ⟨horig.1, fun c ct cell hct hcell => ?_⟩
                                have hp := horig.2 c ct cell hct hcell
                                refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
                                exact lval_mono hp.2.2.2.2 (Nat.le_refl _)
                                  (storeMono_of_agree (fun m hm => hAgree m (by omega)))
                                  (contMono_refl _ _)
              · by_cases heq : j = ST.length
                · subst heq
                  rw [List.getElem?_append_right (Nat.le_refl _),
                      ← hStore.1, List.getElem?_append_right (Nat.le_refl _)]
                  simp
                · have hgt1 : ST.length + 1 ≤ j := by omega
                  have hgt2 : S.length + 1 ≤ j := by omega
                  rw [List.getElem?_eq_none (by simp; omega),
                      List.getElem?_eq_none (by simp; omega)]
                  trivial
            have hCont' : LContOk (ST ++ [.active []]) KT K := by
              refine lcontOk_mono hCont ?_ rfl (fun k => ?_)
              · intro k ct hkt hused
                have hmem := hContAcc.2 k ct hkt hused
                have hcb : ct.cBound ≤ bound := by
                  rcases List.mem_append.mp hmem with h1 | h2
                  · exact hc k h1 ct hkt
                  · exact (lstack_oblig_lt hStack).2 k h2 ct hkt
                exact ⟨hkt, storeMono_of_agree (fun m hm => hAgree m (by omega))⟩
              · have hk := hCont.2 k
                cases hkt : KT[k]? with
                | none => rw [hkt] at hk; cases hkk : K[k]? <;> simp [hkk] at hk ⊢
                | some ct =>
                    rw [hkt] at hk
                    cases hkk : K[k]? with
                    | none => rw [hkk] at hk; exact False.elim hk
                    | some cell => rw [hkk] at hk; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
            have hStack' : LStackTyping (ST ++ [.active []]) KT (i + 1) (.letMark i :: F) a b O_F C_F := by
              refine .sLetMark (cells := []) hbound (by simp [i]) (by simp [i]) ?_ hwf
                (lstack_mono hStack (by simp) hStMono (contMono_refl _ _))
              intro j cells hj1 hj2 hact'
              rw [List.getElem?_append_left (by omega)] at hact'
              have := hact j cells hact'; omega
            have hAct' : LActiveBelow (i + 1) (ST ++ [.active []]) := by
              intro j cells hst'
              by_cases hj : j < ST.length
              · omega
              · by_cases heq : j = ST.length
                · omega
                · rw [List.getElem?_eq_none (by simp; omega)] at hst'; cases hst'
            have hLin' : LinAccounting (ST ++ [.active []]) (O_e ++ O_F) := by
              refine ⟨hLin.1, fun l => ⟨fun ⟨cells, ct, hst', hc', hl1, hcons⟩ => ?_, fun hmem => ?_⟩⟩
              · by_cases hj : l.regId < ST.length
                · rw [List.getElem?_append_left hj] at hst'
                  exact (hLin.2 l).mp ⟨cells, ct, hst', hc', hl1, hcons⟩
                · by_cases heq : l.regId = ST.length
                  · rw [heq, List.getElem?_append_right (Nat.le_refl _)] at hst'
                    simp at hst'; subst hst'; simp at hc'
                  · rw [List.getElem?_eq_none (by simp; omega)] at hst'; cases hst'
              · obtain ⟨cells, ct, hst, hc, hl1, hcons⟩ := (hLin.2 l).mpr hmem
                have hj : l.regId < ST.length := list_lt_of_getElem?_eq_some hst
                exact ⟨cells, ct, by rw [List.getElem?_append_left hj]; exact hst, hc, hl1, hcons⟩
            rw [hSlen]
            exact LConfigTyping.mk (by simp [i]) hAct' hStore' hCont' hBody' hStack' hLin' hContAcc

    | @regionExitOk _ i _ _ _ _ hs hno =>
        cases hExpr with
        | eVal hv =>
            cases hStack with
            | @sLetMark outerBound _ ctys _ _ _ _ _ hle hlt hst hfreed hwf hF =>
                have hv' := lval_strengthen hv hwf
                have hAgree : ∀ j, j < outerBound → (lStoreTyFree ST i)[j]? = ST[j]? := by
                  intro j hj
                  unfold lStoreTyFree
                  exact List.getElem?_set_ne (by omega)
                have hMonoO : StoreMono outerBound O_e ST (lStoreTyFree ST i) :=
                  storeMono_of_agree hAgree
                have hMonoF : StoreMono outerBound O_F ST (lStoreTyFree ST i) :=
                  storeMono_of_agree hAgree
                have hStore' : LStoreOk (lStoreTyFree ST i) KT (lStoreFree S i) := by
                  refine ⟨by simp [lStoreFree, lStoreTyFree, hStore.1], fun j => ?_⟩
                  by_cases heq : j = i
                  · subst heq
                    unfold lStoreTyFree lStoreFree
                    rw [List.getElem?_set_self hlt, List.getElem?_set_self (by rw [hStore.1]; exact hlt)]
                    trivial
                  · unfold lStoreTyFree lStoreFree
                    rw [List.getElem?_set_ne (Ne.symm heq), List.getElem?_set_ne (Ne.symm heq)]
                    have horig := hStore.2 j
                    cases hstj : ST[j]? with
                    | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
                    | some rt =>
                        rw [hstj] at horig
                        cases rt with
                        | freed =>
                            cases hssj : S[j]? with
                            | none => rw [hssj] at horig; exact False.elim horig
                            | some rs => cases rs <;> simp [hssj] at horig ⊢
                        | active ctys' =>
                            cases hssj : S[j]? with
                            | none => rw [hssj] at horig; exact False.elim horig
                            | some rs =>
                                cases rs with
                                | freed => rw [hssj] at horig; exact False.elim horig
                                | active cells' =>
                                    rw [hssj] at horig
                                    have hjlt : j < outerBound := by
                                      have hjb := hact j ctys' hstj
                                      by_cases hge : outerBound ≤ j
                                      · exact False.elim (hfreed j ctys' hge (by omega) hstj)
                                      · omega
                                    refine ⟨horig.1, fun c ct cell hct hcell => ?_⟩
                                    have hp := horig.2 c ct cell hct hcell
                                    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
                                    exact lval_mono hp.2.2.2.2 (Nat.le_refl _)
                                      (storeMono_of_agree (fun m hm => hAgree m (by omega)))
                                      (contMono_refl _ _)
                have hCont' : LContOk (lStoreTyFree ST i) KT K := by
                  refine lcontOk_mono hCont ?_ rfl (fun k => ?_)
                  · intro k ct hkt hused
                    have hmem := hContAcc.2 k ct hkt hused
                    have hcb : ct.cBound ≤ outerBound := by
                      rcases List.mem_append.mp hmem with h1 | h2
                      · exact (lval_oblig_lt hv').2 k h1 ct hkt
                      · exact (lstack_oblig_lt hF).2 k h2 ct hkt
                    exact ⟨hkt, storeMono_of_agree (fun m hm => hAgree m (by omega))⟩
                  · have hk := hCont.2 k
                    cases hkt : KT[k]? with
                    | none => rw [hkt] at hk; cases hkk : K[k]? <;> simp [hkk] at hk ⊢
                    | some ct =>
                        rw [hkt] at hk
                        cases hkk : K[k]? with
                        | none => rw [hkk] at hk; exact False.elim hk
                        | some cell => rw [hkk] at hk; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
                have hAct' : LActiveBelow outerBound (lStoreTyFree ST i) := by
                  intro j cells' hst'
                  by_cases heq : j = i
                  · subst heq
                    unfold lStoreTyFree at hst'
                    rw [List.getElem?_set_self hlt] at hst'; cases hst'
                  · unfold lStoreTyFree at hst'
                    rw [List.getElem?_set_ne (Ne.symm heq)] at hst'
                    have hjb := hact j cells' hst'
                    by_cases hge : outerBound ≤ j
                    · exact False.elim (hfreed j cells' hge (by omega) hst')
                    · omega
                have hLin' : LinAccounting (lStoreTyFree ST i) (O_e ++ O_F) := by
                  refine ⟨hLin.1, fun l => ⟨fun ⟨cells', ct, hst', hc', hl1, hcons⟩ => ?_, fun hmem => ?_⟩⟩
                  · by_cases heq : l.regId = i
                    · unfold lStoreTyFree at hst'
                      rw [heq, List.getElem?_set_self hlt] at hst'; cases hst'
                    · unfold lStoreTyFree at hst'
                      rw [List.getElem?_set_ne (Ne.symm heq)] at hst'
                      exact (hLin.2 l).mp ⟨cells', ct, hst', hc', hl1, hcons⟩
                  · obtain ⟨cells', ct, hst0, hc0, hl1, hcons⟩ := (hLin.2 l).mpr hmem
                    have hne : l.regId ≠ i := by
                      rcases List.mem_append.mp hmem with h1 | h2
                      · have := (lval_oblig_lt hv').1 l h1; omega
                      · have := (lstack_oblig_lt hF).1 l h2; omega
                    exact ⟨cells', ct, by unfold lStoreTyFree; rw [List.getElem?_set_ne (Ne.symm hne)]; exact hst0,
                      hc0, hl1, hcons⟩
                exact LConfigTyping.mk
                  (by simp [lStoreTyFree]; omega)
                  hAct' hStore' hCont'
                  (.eVal (lval_mono hv' (Nat.le_refl _) hMonoO (contMono_refl _ _)))
                  (lstack_mono hF (by simp [lStoreTyFree]) hMonoF (contMono_refl _ _))
                  hLin' hContAcc

    | @regionExitLeaked _ i _ _ _ _ hs hleak =>
        cases hExpr with
        | eVal hv =>
            cases hStack with
            | @sLetMark outerBound _ ctys _ _ _ _ _ hle hlt hst hfreed hwf hF =>
                have hv' := lval_strengthen hv hwf
                have hdis : ∀ (c : Nat) (ct : LCellTy), ctys[c]? = some ct → ct.mod.lower = .l1 → ct.consumed = true := by
                  intro c ct hc hl1
                  cases hcons : ct.consumed with
                  | true => rfl
                  | false =>
                      have hmem := (hLin.2 ⟨i, c⟩).mp ⟨ctys, ct, hst, hc, hl1, hcons⟩
                      rcases List.mem_append.mp hmem with h1 | h2
                      · have := (lval_oblig_lt hv').1 _ h1; dsimp at this; omega
                      · have := (lstack_oblig_lt hF).1 _ h2; dsimp at this; omega
                have hfalse := hasUnconsumedLin_false_of_discharged hStore hst hs hdis
                rw [hfalse] at hleak; cases hleak

    | @allocLinOk r cells0 _ _ _ hs =>
        cases hExpr with
        | @eAllocLin _ _ _ _ ctys hr hst =>
            obtain ⟨cells1, hs0, hlen0, _⟩ := lstoreOk_get_active hStore hst
            rw [hs] at hs0; cases hs0
            let newCt : LCellTy := ⟨.unit, Modality.lin, false, false⟩
            let newCell : LCell := ⟨.unit, Modality.lin, false, false⟩
            let ST' := lStoreTyAlloc ST r newCt
            let S' := lStoreAlloc S r newCell
            have hrlt : r < ST.length := list_lt_of_getElem?_eq_some hst
            have hStMono : ∀ (b0 : Nat) (O0 : List Loc), StoreMono b0 O0 ST ST' := by
              intro b0 O0
              refine ⟨fun j cells1 hj hst1 => ?_, fun l _ _ cells1 ct hst1 hc _ _ => ?_,
                      fun j cells1 hj hst1 => ?_⟩
              · by_cases heq : j = r
                · subst heq
                  rw [hst] at hst1; cases hst1
                  refine ⟨ctys ++ [newCt], ?_, fun c ct hc _ => ?_⟩
                  · unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_self hrlt
                  · exact List.getElem?_append_left (list_lt_of_getElem?_eq_some hc) |>.trans hc
                · refine ⟨cells1, ?_, fun _ _ hc _ => hc⟩
                  unfold ST' lStoreTyAlloc; rw [hst]; rw [List.getElem?_set_ne (Ne.symm heq)]; exact hst1
              · by_cases heq : l.regId = r
                · rw [heq] at hst1 ⊢
                  rw [hst] at hst1; cases hst1
                  refine ⟨ctys ++ [newCt], ?_, ?_⟩
                  · unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_self hrlt
                  · exact List.getElem?_append_left (list_lt_of_getElem?_eq_some hc) |>.trans hc
                · refine ⟨cells1, ?_, hc⟩
                  unfold ST' lStoreTyAlloc; rw [hst]; rw [List.getElem?_set_ne (Ne.symm heq)]; exact hst1
              · by_cases heq : j = r
                · subst heq; exact ⟨ctys, hst⟩
                · unfold ST' lStoreTyAlloc at hst1; rw [hst] at hst1
                  rw [List.getElem?_set_ne (Ne.symm heq)] at hst1
                  exact ⟨cells1, hst1⟩
            have hLenEq : ST'.length = ST.length := by
              unfold ST' lStoreTyAlloc; rw [hst]; simp
            have hStore' : LStoreOk ST' KT S' := by
              refine ⟨by unfold S' lStoreAlloc; rw [hs]; simp [hLenEq, hStore.1], fun j => ?_⟩
              by_cases heq : j = r
              · subst j
                have hst' : ST'[r]? = some (LRegTy.active (ctys ++ [newCt])) := by
                  unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_self hrlt
                have hs' : S'[r]? = some (LRegState.active (cells0 ++ [newCell])) := by
                  unfold S' lStoreAlloc; rw [hs]; exact List.getElem?_set_self (by rw [hStore.1]; exact hrlt)
                rw [hst', hs']
                refine ⟨by simp [hlen0], fun c ct cell hct hcell => ?_⟩
                by_cases hclt : c < ctys.length
                · rw [List.getElem?_append_left hclt] at hct
                  rw [List.getElem?_append_left (by omega)] at hcell
                  have horig := hStore.2 r
                  rw [hst, hs] at horig
                  have hp := horig.2 c ct cell hct hcell
                  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                    lval_mono hp.2.2.2.2 (Nat.le_refl _) (hStMono _ _) (contMono_refl _ _)⟩
                · by_cases hceq : c = ctys.length
                  · subst hceq
                    rw [List.getElem?_append_right (Nat.le_refl _)] at hct
                    rw [← hlen0, List.getElem?_append_right (Nat.le_refl _)] at hcell
                    simp at hct hcell; subst hct; subst hcell
                    exact ⟨rfl, rfl, rfl, rfl, .vUnit⟩
                  · rw [List.getElem?_eq_none (by simp; omega)] at hct; cases hct
              · have hst' : ST'[j]? = ST[j]? := by
                  unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_ne (Ne.symm heq)
                have hs' : S'[j]? = S[j]? := by
                  unfold S' lStoreAlloc; rw [hs]; exact List.getElem?_set_ne (Ne.symm heq)
                rw [hst', hs']
                have horig := hStore.2 j
                cases hstj : ST[j]? with
                | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
                | some rt =>
                    rw [hstj] at horig
                    cases rt with
                    | freed =>
                        cases hssj : S[j]? with
                        | none => rw [hssj] at horig; exact False.elim horig
                        | some rs => cases rs <;> simp [hssj] at horig ⊢
                    | active ctys1 =>
                        cases hssj : S[j]? with
                        | none => rw [hssj] at horig; exact False.elim horig
                        | some rs =>
                            cases rs with
                            | freed => rw [hssj] at horig; exact False.elim horig
                            | active cells1 =>
                                rw [hssj] at horig
                                refine ⟨horig.1, fun c ct cell hct hcell => ?_⟩
                                have hp := horig.2 c ct cell hct hcell
                                exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                                  lval_mono hp.2.2.2.2 (Nat.le_refl _) (hStMono _ _) (contMono_refl _ _)⟩
            have hCont' : LContOk ST' KT K := by
              refine lcontOk_mono hCont (fun k ct hkt _ => ⟨hkt, hStMono _ _⟩) rfl (fun k => ?_)
              have hk := hCont.2 k
              cases hkt : KT[k]? with
              | none => rw [hkt] at hk; cases hkk : K[k]? <;> simp [hkk] at hk ⊢
              | some ct =>
                  rw [hkt] at hk
                  cases hkk : K[k]? with
                  | none => rw [hkk] at hk; exact False.elim hk
                  | some cell => rw [hkk] at hk; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
            have hAct' : LActiveBelow bound ST' := by
              intro j cells1 hst1
              obtain ⟨cells2, hst2⟩ := (hStMono bound []).2.2 j cells1 (by
                by_cases hjb : j < bound
                · exact hjb
                · exfalso
                  by_cases heq : j = r
                  · omega
                  · unfold ST' lStoreTyAlloc at hst1; rw [hst] at hst1
                    rw [List.getElem?_set_ne (Ne.symm heq)] at hst1
                    have := hact j cells1 hst1; omega) hst1
              exact hact j cells2 hst2
            have hNewVal : LValTyping ST' KT bound (.loc ⟨r, cells0.length⟩) (.linRes r) [⟨r, cells0.length⟩] [] := by
              refine .vLinLoc (ct := newCt) hr (by unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_self hrlt)
                ?_ rfl rfl
              rw [hlen0, List.getElem?_append_right (Nat.le_refl _)]
              simp
            have hNotIn : Loc.mk r cells0.length ∉ O_F := by
              intro hmem
              obtain ⟨cs, ct, hst1, hc1, _, _⟩ := (hLin.2 ⟨r, cells0.length⟩).mpr hmem
              rw [hst] at hst1; cases hst1
              have := list_lt_of_getElem?_eq_some hc1
              dsimp at this
              omega
            have hLin' : LinAccounting ST' (⟨r, cells0.length⟩ :: O_F) := by
              refine ⟨List.nodup_cons.mpr ⟨hNotIn, hLin.1⟩, fun l => ⟨fun ⟨cells1, ct, hst1, hc1, hl1, hcons⟩ => ?_, fun hmem => ?_⟩⟩
              · by_cases heq : l.regId = r
                · unfold ST' lStoreTyAlloc at hst1
                  rw [hst, heq, List.getElem?_set_self hrlt] at hst1
                  cases hst1
                  by_cases hclt : l.cellId < ctys.length
                  · rw [List.getElem?_append_left hclt] at hc1
                    have hm := (hLin.2 l).mp ⟨ctys, ct, by rw [heq]; exact hst, hc1, hl1, hcons⟩
                    exact List.mem_cons_of_mem _ hm
                  · by_cases hceq : l.cellId = ctys.length
                    · have hl : l = ⟨r, cells0.length⟩ := by
                        cases l; simp at heq hceq; subst heq; subst hceq; rw [hlen0]
                      rw [hl]; exact List.mem_cons_self
                    · rw [List.getElem?_eq_none (by simp; omega)] at hc1; cases hc1
                · unfold ST' lStoreTyAlloc at hst1
                  rw [hst, List.getElem?_set_ne (Ne.symm heq)] at hst1
                  exact List.mem_cons_of_mem _ ((hLin.2 l).mp ⟨cells1, ct, hst1, hc1, hl1, hcons⟩)
              · rcases List.mem_cons.mp hmem with rfl | htail
                · refine ⟨ctys ++ [newCt], newCt, ?_, ?_, rfl, rfl⟩
                  · unfold ST' lStoreTyAlloc; rw [hst]; exact List.getElem?_set_self hrlt
                  · rw [hlen0, List.getElem?_append_right (Nat.le_refl _)]; simp
                · obtain ⟨cells1, ct, hst1, hc1, hl1, hcons⟩ := (hLin.2 l).mpr htail
                  by_cases heq : l.regId = r
                  · rw [heq] at hst1; rw [hst] at hst1; cases hst1
                    refine ⟨ctys ++ [newCt], ct, ?_, ?_, hl1, hcons⟩
                    · unfold ST' lStoreTyAlloc; rw [hst, heq]; exact List.getElem?_set_self hrlt
                    · exact (List.getElem?_append_left (list_lt_of_getElem?_eq_some hc1)).trans hc1
                  · refine ⟨cells1, ct, ?_, hc1, hl1, hcons⟩
                    unfold ST' lStoreTyAlloc; rw [hst, List.getElem?_set_ne (Ne.symm heq)]; exact hst1
            exact LConfigTyping.mk (by omega) hAct' hStore' hCont'
              (.eVal hNewVal) (lstack_mono hStack (by omega) (hStMono _ _) (contMono_refl _ _))
              hLin' hContAcc

    | allocLinDangled hdang =>
        cases hExpr with
        | eAllocLin _ hst =>
            obtain ⟨cells, hs, _, _⟩ := lstoreOk_get_active hStore hst
            rcases hdang with h1 | h2 <;> rw [hs] at * <;> cases ‹_ = _›

    | @consumeLinOk l c0 _ _ _ hlook hcons0 =>
        cases hExpr with
        | eConsumeLin hv =>
            cases hv with
            | @vLinLoc _ ctys ct hlt hst hc hmod hcons =>
                obtain ⟨c1, hlook0, hmod0, hcons0', hlock0, hwf0, hv0⟩ := lstoreOk_lookup_ok hStore hst hc
                rw [hlook] at hlook0; cases hlook0
                let ct' : LCellTy := { ct with consumed := true }
                let ST' := lStoreTyUpdate ST l ct'
                let S' := lStoreUpdate S l { c0 with consumed := true }
                have hrlt : l.regId < ST.length := list_lt_of_getElem?_eq_some hst
                have hNotIn : l ∉ O_F := (List.nodup_cons.mp hLin.1).1
                have hStMono : ∀ (b0 : Nat) (O0 : List Loc), l ∉ O0 → StoreMono b0 O0 ST ST' := by
                  intro b0 O0 hno
                  refine ⟨fun j cells1 hj hst1 => ?_, fun l1 hl1 _ cells1 ct1 hst1 hc1 _ _ => ?_,
                          fun j cells1 hj hst1 => ?_⟩
                  · by_cases heq : j = l.regId
                    · subst heq
                      rw [hst] at hst1; cases hst1
                      refine ⟨ctys.set l.cellId ct', ?_, fun c1 ct1 hc1 hl0 => ?_⟩
                      · unfold ST' lStoreTyUpdate; rw [hst]; exact List.getElem?_set_self hrlt
                      · by_cases hceq : c1 = l.cellId
                        · subst hceq; rw [hc] at hc1; cases hc1; rw [hmod] at hl0; cases hl0
                        · rw [List.getElem?_set_ne (Ne.symm hceq)]; exact hc1
                    · refine ⟨cells1, ?_, fun _ _ hc1 _ => hc1⟩
                      unfold ST' lStoreTyUpdate; rw [hst]; rw [List.getElem?_set_ne (Ne.symm heq)]; exact hst1
                  · by_cases heq : l1.regId = l.regId
                    · rw [heq] at hst1 ⊢; rw [hst] at hst1; cases hst1
                      refine ⟨ctys.set l.cellId ct', ?_, ?_⟩
                      · unfold ST' lStoreTyUpdate; rw [hst]; exact List.getElem?_set_self hrlt
                      · have hne : l1.cellId ≠ l.cellId := by
                          intro hceq; apply hno
                          cases l1; cases l; simp at heq hceq; subst heq; subst hceq; exact hl1
                        rw [List.getElem?_set_ne (Ne.symm hne)]; exact hc1
                    · refine ⟨cells1, ?_, hc1⟩
                      unfold ST' lStoreTyUpdate; rw [hst]; rw [List.getElem?_set_ne (Ne.symm heq)]; exact hst1
                  · by_cases heq : j = l.regId
                    · subst heq; exact ⟨ctys, hst⟩
                    · unfold ST' lStoreTyUpdate at hst1; rw [hst] at hst1
                      rw [List.getElem?_set_ne (Ne.symm heq)] at hst1
                      exact ⟨cells1, hst1⟩
                have hLenEq : ST'.length = ST.length := by
                  unfold ST' lStoreTyUpdate; rw [hst]; simp
                obtain ⟨cells0, hs0, hlen0, hcells0⟩ := lstoreOk_get_active hStore hst
                have hStore' : LStoreOk ST' KT S' := by
                  refine ⟨by unfold S' lStoreUpdate; rw [hs0]; simp [hLenEq, hStore.1], fun j => ?_⟩
                  by_cases heq : j = l.regId
                  · subst j
                    have hst' : ST'[l.regId]? = some (LRegTy.active (ctys.set l.cellId ct')) := by
                      unfold ST' lStoreTyUpdate; rw [hst]; exact List.getElem?_set_self hrlt
                    have hs' : S'[l.regId]? = some (LRegState.active (cells0.set l.cellId { c0 with consumed := true })) := by
                      unfold S' lStoreUpdate; rw [hs0]; exact List.getElem?_set_self (by rw [hStore.1]; exact hrlt)
                    rw [hst', hs']
                    refine ⟨by simp [hlen0], fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                    by_cases hceq : c1 = l.cellId
                    · subst hceq
                      have hclt : l.cellId < ctys.length := list_lt_of_getElem?_eq_some hc
                      rw [List.getElem?_set_self hclt] at hct1
                      rw [List.getElem?_set_self (by omega)] at hcell1
                      cases hct1; cases hcell1
                      exact ⟨hmod0, rfl, hlock0, hwf0,
                        lval_mono hv0 (Nat.le_refl _) (hStMono _ [] (by simp)) (contMono_refl _ _)⟩
                    · rw [List.getElem?_set_ne (Ne.symm hceq)] at hct1 hcell1
                      have hp := hcells0 c1 ct1 cell1 hct1 hcell1
                      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                        lval_mono hp.2.2.2.2 (Nat.le_refl _) (hStMono _ [] (by simp)) (contMono_refl _ _)⟩
                  · have hst' : ST'[j]? = ST[j]? := by
                      unfold ST' lStoreTyUpdate; rw [hst]; exact List.getElem?_set_ne (Ne.symm heq)
                    have hs' : S'[j]? = S[j]? := by
                      unfold S' lStoreUpdate; rw [hs0]; exact List.getElem?_set_ne (Ne.symm heq)
                    rw [hst', hs']
                    have horig := hStore.2 j
                    cases hstj : ST[j]? with
                    | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
                    | some rt =>
                        rw [hstj] at horig
                        cases rt with
                        | freed =>
                            cases hssj : S[j]? with
                            | none => rw [hssj] at horig; exact False.elim horig
                            | some rs => cases rs <;> simp [hssj] at horig ⊢
                        | active ctys1 =>
                            cases hssj : S[j]? with
                            | none => rw [hssj] at horig; exact False.elim horig
                            | some rs =>
                                cases rs with
                                | freed => rw [hssj] at horig; exact False.elim horig
                                | active cells1 =>
                                    rw [hssj] at horig
                                    refine ⟨horig.1, fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                                    have hp := horig.2 c1 ct1 cell1 hct1 hcell1
                                    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                                      lval_mono hp.2.2.2.2 (Nat.le_refl _)
                                        (hStMono _ [] (by simp)) (contMono_refl _ _)⟩
                have hCont' : LContOk ST' KT K := by
                  refine lcontOk_mono hCont (fun k ct1 hkt _ => ⟨hkt, hStMono _ _ (fun h => nomatch h)⟩) rfl (fun k => ?_)
                  have hk := hCont.2 k
                  cases hkt : KT[k]? with
                  | none => rw [hkt] at hk; cases hkk : K[k]? <;> simp [hkk] at hk ⊢
                  | some ct1 =>
                      rw [hkt] at hk
                      cases hkk : K[k]? with
                      | none => rw [hkk] at hk; exact False.elim hk
                      | some cell => rw [hkk] at hk; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
                have hAct' : LActiveBelow bound ST' := by
                  intro j cells1 hst1
                  by_cases heq : j = l.regId
                  · omega
                  · unfold ST' lStoreTyUpdate at hst1; rw [hst] at hst1
                    rw [List.getElem?_set_ne (Ne.symm heq)] at hst1
                    exact hact j cells1 hst1
                have hLin' : LinAccounting ST' O_F := by
                  refine ⟨(List.nodup_cons.mp hLin.1).2, fun l1 => ⟨fun ⟨cells1, ct1, hst1, hc1, hl1, hcons1⟩ => ?_, fun hmem => ?_⟩⟩
                  · have hne : l1 ≠ l := by
                      intro heq; subst l1
                      unfold ST' lStoreTyUpdate at hst1; rw [hst, List.getElem?_set_self hrlt] at hst1
                      cases hst1
                      have hclt : l.cellId < ctys.length := list_lt_of_getElem?_eq_some hc
                      rw [List.getElem?_set_self hclt] at hc1; cases hc1
                      simp [ct'] at hcons1
                    have hst0 : ∃ cs, ST[l1.regId]? = some (.active cs) ∧ cs[l1.cellId]? = some ct1 := by
                      by_cases hreg : l1.regId = l.regId
                      · unfold ST' lStoreTyUpdate at hst1; rw [hst, hreg, List.getElem?_set_self hrlt] at hst1
                        cases hst1
                        have hcn : l1.cellId ≠ l.cellId := by
                          intro hceq; apply hne; cases l1; cases l; simp at hreg hceq; subst hreg; subst hceq; rfl
                        rw [List.getElem?_set_ne (Ne.symm hcn)] at hc1
                        exact ⟨ctys, by rw [hreg]; exact hst, hc1⟩
                      · unfold ST' lStoreTyUpdate at hst1; rw [hst, List.getElem?_set_ne (Ne.symm hreg)] at hst1
                        exact ⟨cells1, hst1, hc1⟩
                    obtain ⟨cs, hst0, hc0⟩ := hst0
                    have hm := (hLin.2 l1).mp ⟨cs, ct1, hst0, hc0, hl1, hcons1⟩
                    rcases List.mem_cons.mp hm with hEq | hTail
                    · exact absurd hEq hne
                    · exact hTail
                  · have hne : l1 ≠ l := fun heq => hNotIn (heq ▸ hmem)
                    obtain ⟨cs, ct1, hst0, hc0, hl1, hcons1⟩ := (hLin.2 l1).mpr (List.mem_cons_of_mem _ hmem)
                    by_cases hreg : l1.regId = l.regId
                    · rw [hreg] at hst0; rw [hst] at hst0; cases hst0
                      have hcn : l1.cellId ≠ l.cellId := by
                        intro hceq; apply hne; cases l1; cases l; simp at hreg hceq; subst hreg; subst hceq; rfl
                      refine ⟨ctys.set l.cellId ct', ct1, ?_, ?_, hl1, hcons1⟩
                      · unfold ST' lStoreTyUpdate; rw [hst, hreg]; exact List.getElem?_set_self hrlt
                      · rw [List.getElem?_set_ne (Ne.symm hcn)]; exact hc0
                    · refine ⟨cs, ct1, ?_, hc0, hl1, hcons1⟩
                      unfold ST' lStoreTyUpdate; rw [hst, List.getElem?_set_ne (Ne.symm hreg)]; exact hst0
                exact LConfigTyping.mk (by omega) hAct' hStore' hCont'
                  (.eVal .vUnit) (lstack_mono hStack (by omega) (hStMono _ _ hNotIn) (contMono_refl _ _))
                  hLin' hContAcc

    | consumeLinReentered hlook hcons0 =>
        cases hExpr with
        | eConsumeLin hv =>
            cases hv with
            | vLinLoc _ hst hc _ hcons =>
                obtain ⟨c0, hlook0, _, hcons0', _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
                rw [hlook] at hlook0; cases hlook0
                rw [hcons] at hcons0'; rw [hcons0] at hcons0'; cases hcons0'

    | consumeLinDangled hdang =>
        cases hExpr with
        | eConsumeLin hv =>
            cases hv with
            | vLinLoc _ hst hc _ _ =>
                obtain ⟨c0, hlook0, _, _, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
                rcases hdang with h1 | h2 <;> rw [hlook0] at * <;> cases ‹_ = _›

    | getOk hlook _ =>
        cases hExpr with
        | eGet hv _ =>
            cases hv with
            | vRefLoc hlt hst hc _ _ _ _ =>
                obtain ⟨c0, hlook0, _, _, _, _, hv0⟩ := lstoreOk_lookup_ok hStore hst hc
                rw [hlook] at hlook0; cases hlook0
                exact LConfigTyping.mk hbound hact hStore hCont
                  (.eVal (lval_mono hv0 (by omega) (storeMono_refl _ _ _) (contMono_refl _ _)))
                  hStack hLin hContAcc

    | getDangled hdang =>
        cases hExpr with
        | eGet hv _ =>
            cases hv with
            | vRefLoc _ hst hc _ _ _ _ =>
                obtain ⟨c0, hlook0, _, _, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
                rcases hdang with h1 | h2 <;> rw [hlook0] at * <;> cases ‹_ = _›

    | @replaceOk l c0 vNew _ _ _ hlook _ =>
        cases hExpr with
        | eReplace hv1 hv2 hwf _ =>
            cases hv1 with
            | @vRefLoc _ ctys ct _ hlt hst hc _ _ _ _ =>
                obtain ⟨c1, hlook0, hmod0, hcons0, hlock0, hwf0, hv0⟩ := lstoreOk_lookup_ok hStore hst hc
                rw [hlook] at hlook0; cases hlook0
                obtain ⟨cells0, hs0, hlen0, hcells0⟩ := lstoreOk_get_active hStore hst
                have hv2' := lval_strengthen hv2 hwf
                have hStore' : LStoreOk ST KT (lStoreUpdate S l { c0 with val := vNew }) := by
                  refine ⟨by unfold lStoreUpdate; rw [hs0]; simp [hStore.1], fun j => ?_⟩
                  by_cases heq : j = l.regId
                  · subst heq
                    unfold lStoreUpdate
                    rw [hs0, List.getElem?_set_self (by rw [hStore.1]; exact list_lt_of_getElem?_eq_some hst), hst]
                    refine ⟨by simp [hlen0], fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                    by_cases hceq : c1 = l.cellId
                    · subst hceq
                      rw [hc] at hct1; cases hct1
                      rw [List.getElem?_set_self (by rw [hlen0]; exact list_lt_of_getElem?_eq_some hc)] at hcell1
                      cases hcell1
                      exact ⟨hmod0, hcons0, hlock0, hwf0, hv2'⟩
                    · rw [List.getElem?_set_ne (Ne.symm hceq)] at hcell1
                      exact hcells0 c1 ct1 cell1 hct1 hcell1
                  · unfold lStoreUpdate
                    rw [hs0, List.getElem?_set_ne (Ne.symm heq)]
                    exact hStore.2 j
                exact LConfigTyping.mk hbound hact hStore' hCont
                  (.eVal (lval_mono hv0 (by omega) (storeMono_refl _ _ _) (contMono_refl _ _)))
                  hStack hLin hContAcc

    | replaceDangled hdang =>
        cases hExpr with
        | eReplace hv1 _ _ _ =>
            cases hv1 with
            | vRefLoc _ hst hc _ _ _ _ =>
                obtain ⟨c0, hlook0, _, _, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
                rcases hdang with h1 | h2 <;> rw [hlook0] at * <;> cases ‹_ = _›

    | @resumeOk k beta v _ _ _ _ _ _ hk hused0 _ =>
        cases hExpr with
        | @eResume _ _ _ _ _ _ _ ct _ C_v hvK hkt hused hAct hv hpay =>
            have ⟨hkEq, _, _, _, hcbEq, hcb2, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            have hcb : ct.cBound ≤ bound := hcbEq ▸ hcb2
            obtain ⟨cell0, hk0, hused', hproto', hqD', hbRet', hsl⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            let KT' := lContEnvMarkUsed KT k
            let K' := lContMarkUsed K k
            have hklt : k < KT.length := list_lt_of_getElem?_eq_some hkt
            have hNotIn : k ∉ C_v ++ C_F := (List.nodup_cons.mp hContAcc.1).1
            have hKMono : ∀ C0, k ∉ C0 → ContMono C0 KT KT' := by
              intro C0 hno k1 hk1
              have hne : k1 ≠ k := fun heq => hno (heq ▸ hk1)
              unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm hne)
            have hStore' : LStoreOk ST KT' S := by
              refine ⟨hStore.1, fun j => ?_⟩
              have horig := hStore.2 j
              cases hstj : ST[j]? with
              | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
              | some rt =>
                  rw [hstj] at horig
                  cases rt with
                  | freed =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs => cases rs <;> simp [hssj] at horig ⊢
                  | active ctys1 =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs =>
                          cases rs with
                          | freed => rw [hssj] at horig; exact False.elim horig
                          | active cells1 =>
                              rw [hssj] at horig
                              refine ⟨horig.1, fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                              have hp := horig.2 c1 ct1 cell1 hct1 hcell1
                              exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                                lval_mono hp.2.2.2.2 (Nat.le_refl _) (storeMono_refl _ _ _)
                                  (hKMono [] (fun h => nomatch h))⟩
            have hCont' : LContOk ST KT' K' := by
              refine ⟨by unfold K' lContMarkUsed KT' lContEnvMarkUsed; rw [hk, hkt]; simp [hCont.1], fun k1 => ?_⟩
              by_cases heq : k1 = k
              · subst heq
                unfold K' lContMarkUsed KT' lContEnvMarkUsed
                rw [hk, hkt, List.getElem?_set_self hklt, List.getElem?_set_self (by rw [hCont.1]; exact hklt)]
                exact ⟨rfl, hproto', hqD', hbRet', fun h => by cases h⟩
              · have hkt1' : KT'[k1]? = KT[k1]? := by
                  unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm heq)
                have hk1' : K'[k1]? = K[k1]? := by
                  unfold K' lContMarkUsed; rw [hk]; exact List.getElem?_set_ne (Ne.symm heq)
                rw [hkt1', hk1']
                have orig := hCont.2 k1
                cases hkt1 : KT[k1]? with
                | none => rw [hkt1] at orig; cases hkk1 : K[k1]? <;> simp [hkk1] at orig ⊢
                | some ct1 =>
                    rw [hkt1] at orig
                    cases hkk1 : K[k1]? with
                    | none => rw [hkk1] at orig; exact False.elim orig
                    | some cell1 =>
                        rw [hkk1] at orig
                        exact ⟨orig.1, orig.2.1, orig.2.2.1, orig.2.2.2.1, fun hu =>
                          lslice_mono (orig.2.2.2.2 hu) (Nat.le_refl _) (storeMono_refl _ _ _)
                            (hKMono [] (fun h => nomatch h))⟩
            have hContAcc' : ContAccounting KT' (C_v ++ C_F) := by
              refine ⟨(List.nodup_cons.mp hContAcc.1).2, fun k1 ct1 hkt1 hu => ?_⟩
              by_cases heq : k1 = k
              · subst heq; unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_self hklt] at hkt1; cases hkt1; simp at hu
              · unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_ne (Ne.symm heq)] at hkt1
                have hm := hContAcc.2 k1 ct1 hkt1 hu
                rcases List.mem_cons.mp hm with hEq | hTail
                · exact absurd hEq heq
                · exact hTail
            have hv' : LValTyping ST KT' bound v ct.bRet O_e C_v := by
              rw [← hpay]
              exact lval_mono hv (Nat.le_refl _) (storeMono_refl _ _ _)
                (hKMono _ (fun h => hNotIn (List.mem_append_left _ h)))
            have hF' := lstack_mono hStack (Nat.le_refl _) (storeMono_refl _ _ _)
              (hKMono _ (fun h => hNotIn (List.mem_append_right _ h)))
            have hsl' := lslice_mono (hsl hused) hcb (storeMono_refl _ _ _)
              (hKMono [] (fun h => nomatch h))
            exact LConfigTyping.mk hbound hact hStore' hCont'
              (.eVal hv') (lslice_append hsl' hF') hLin hContAcc'

    | @resumeFinOk k beta v _ _ _ _ _ _ hk hused0 _ =>
        cases hExpr with
        | @eResume _ _ _ _ _ _ _ ct _ C_v hvK hkt hused hAct hv hpay =>
            have ⟨hkEq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            obtain ⟨cell0, hk0, hused', hproto', hqD', hbRet', _⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            let KT' := lContEnvMarkUsed KT k
            let K' := lContMarkUsed K k
            have hklt : k < KT.length := list_lt_of_getElem?_eq_some hkt
            have hNotIn : k ∉ C_v ++ C_F := (List.nodup_cons.mp hContAcc.1).1
            have hKMono : ∀ C0, k ∉ C0 → ContMono C0 KT KT' := by
              intro C0 hno k1 hk1
              have hne : k1 ≠ k := fun heq => hno (heq ▸ hk1)
              unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm hne)
            have hStore' : LStoreOk ST KT' S := by
              refine ⟨hStore.1, fun j => ?_⟩
              have horig := hStore.2 j
              cases hstj : ST[j]? with
              | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
              | some rt =>
                  rw [hstj] at horig
                  cases rt with
                  | freed =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs => cases rs <;> simp [hssj] at horig ⊢
                  | active ctys1 =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs =>
                          cases rs with
                          | freed => rw [hssj] at horig; exact False.elim horig
                          | active cells1 =>
                              rw [hssj] at horig
                              refine ⟨horig.1, fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                              have hp := horig.2 c1 ct1 cell1 hct1 hcell1
                              exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                                lval_mono hp.2.2.2.2 (Nat.le_refl _) (storeMono_refl _ _ _)
                                  (hKMono [] (fun h => nomatch h))⟩
            have hCont' : LContOk ST KT' K' := by
              refine ⟨by unfold K' lContMarkUsed KT' lContEnvMarkUsed; rw [hk, hkt]; simp [hCont.1], fun k1 => ?_⟩
              by_cases heq : k1 = k
              · subst heq
                unfold K' lContMarkUsed KT' lContEnvMarkUsed
                rw [hk, hkt, List.getElem?_set_self hklt, List.getElem?_set_self (by rw [hCont.1]; exact hklt)]
                exact ⟨rfl, hproto', hqD', hbRet', fun h => by cases h⟩
              · have hkt1' : KT'[k1]? = KT[k1]? := by
                  unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm heq)
                have hk1' : K'[k1]? = K[k1]? := by
                  unfold K' lContMarkUsed; rw [hk]; exact List.getElem?_set_ne (Ne.symm heq)
                rw [hkt1', hk1']
                have orig := hCont.2 k1
                cases hkt1 : KT[k1]? with
                | none => rw [hkt1] at orig; cases hkk1 : K[k1]? <;> simp [hkk1] at orig ⊢
                | some ct1 =>
                    rw [hkt1] at orig
                    cases hkk1 : K[k1]? with
                    | none => rw [hkk1] at orig; exact False.elim orig
                    | some cell1 =>
                        rw [hkk1] at orig
                        exact ⟨orig.1, orig.2.1, orig.2.2.1, orig.2.2.2.1, fun hu =>
                          lslice_mono (orig.2.2.2.2 hu) (Nat.le_refl _) (storeMono_refl _ _ _)
                            (hKMono [] (fun h => nomatch h))⟩
            have hContAcc' : ContAccounting KT' (C_v ++ C_F) := by
              refine ⟨(List.nodup_cons.mp hContAcc.1).2, fun k1 ct1 hkt1 hu => ?_⟩
              by_cases heq : k1 = k
              · subst heq; unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_self hklt] at hkt1; cases hkt1; simp at hu
              · unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_ne (Ne.symm heq)] at hkt1
                have hm := hContAcc.2 k1 ct1 hkt1 hu
                rcases List.mem_cons.mp hm with hEq | hTail
                · exact absurd hEq heq
                · exact hTail
            have hv' : LValTyping ST KT' bound v ct.bRet O_e C_v := by
              rw [← hpay]
              exact lval_mono hv (Nat.le_refl _) (storeMono_refl _ _ _)
                (hKMono _ (fun h => hNotIn (List.mem_append_left _ h)))
            have hF' := lstack_mono hStack (Nat.le_refl _) (storeMono_refl _ _ _)
              (hKMono _ (fun h => hNotIn (List.mem_append_right _ h)))
            exact LConfigTyping.mk hbound hact hStore' hCont' (.eVal hv') hF' hLin hContAcc'

    | resumeReentered hk hused0 =>
        cases hExpr with
        | eResume hvK hkt hused _ _ _ =>
            have ⟨hkEq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            obtain ⟨cell0, hk0, hused', _, _, _, _⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            rw [hused] at hused'; rw [hused0] at hused'; cases hused'

    | @dropContOk k _ _ _ _ hk hused0 _ =>
        cases hExpr with
        | @eDropCont _ _ _ _ _ ct hvK hkt hused _ =>
            have ⟨hkEq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            obtain ⟨cell0, hk0, hused', hproto', hqD', hbRet', _⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            let KT' := lContEnvMarkUsed KT k
            let K' := lContMarkUsed K k
            have hklt : k < KT.length := list_lt_of_getElem?_eq_some hkt
            have hNotIn : k ∉ C_F := (List.nodup_cons.mp hContAcc.1).1
            have hKMono : ∀ C0, k ∉ C0 → ContMono C0 KT KT' := by
              intro C0 hno k1 hk1
              have hne : k1 ≠ k := fun heq => hno (heq ▸ hk1)
              unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm hne)
            have hStore' : LStoreOk ST KT' S := by
              refine ⟨hStore.1, fun j => ?_⟩
              have horig := hStore.2 j
              cases hstj : ST[j]? with
              | none => rw [hstj] at horig; cases hssj : S[j]? <;> simp [hssj] at horig ⊢
              | some rt =>
                  rw [hstj] at horig
                  cases rt with
                  | freed =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs => cases rs <;> simp [hssj] at horig ⊢
                  | active ctys1 =>
                      cases hssj : S[j]? with
                      | none => rw [hssj] at horig; exact False.elim horig
                      | some rs =>
                          cases rs with
                          | freed => rw [hssj] at horig; exact False.elim horig
                          | active cells1 =>
                              rw [hssj] at horig
                              refine ⟨horig.1, fun c1 ct1 cell1 hct1 hcell1 => ?_⟩
                              have hp := horig.2 c1 ct1 cell1 hct1 hcell1
                              exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                                lval_mono hp.2.2.2.2 (Nat.le_refl _) (storeMono_refl _ _ _)
                                  (hKMono [] (fun h => nomatch h))⟩
            have hCont' : LContOk ST KT' K' := by
              refine ⟨by unfold K' lContMarkUsed KT' lContEnvMarkUsed; rw [hk, hkt]; simp [hCont.1], fun k1 => ?_⟩
              by_cases heq : k1 = k
              · subst heq
                unfold K' lContMarkUsed KT' lContEnvMarkUsed
                rw [hk, hkt, List.getElem?_set_self hklt, List.getElem?_set_self (by rw [hCont.1]; exact hklt)]
                exact ⟨rfl, hproto', hqD', hbRet', fun h => by cases h⟩
              · have hkt1' : KT'[k1]? = KT[k1]? := by
                  unfold KT' lContEnvMarkUsed; rw [hkt]; exact List.getElem?_set_ne (Ne.symm heq)
                have hk1' : K'[k1]? = K[k1]? := by
                  unfold K' lContMarkUsed; rw [hk]; exact List.getElem?_set_ne (Ne.symm heq)
                rw [hkt1', hk1']
                have orig := hCont.2 k1
                cases hkt1 : KT[k1]? with
                | none => rw [hkt1] at orig; cases hkk1 : K[k1]? <;> simp [hkk1] at orig ⊢
                | some ct1 =>
                    rw [hkt1] at orig
                    cases hkk1 : K[k1]? with
                    | none => rw [hkk1] at orig; exact False.elim orig
                    | some cell1 =>
                        rw [hkk1] at orig
                        exact ⟨orig.1, orig.2.1, orig.2.2.1, orig.2.2.2.1, fun hu =>
                          lslice_mono (orig.2.2.2.2 hu) (Nat.le_refl _) (storeMono_refl _ _ _)
                            (hKMono [] (fun h => nomatch h))⟩
            have hContAcc' : ContAccounting KT' C_F := by
              refine ⟨(List.nodup_cons.mp hContAcc.1).2, fun k1 ct1 hkt1 hu => ?_⟩
              by_cases heq : k1 = k
              · subst heq; unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_self hklt] at hkt1; cases hkt1; simp at hu
              · unfold KT' lContEnvMarkUsed at hkt1
                rw [hkt, List.getElem?_set_ne (Ne.symm heq)] at hkt1
                have hm := hContAcc.2 k1 ct1 hkt1 hu
                rcases List.mem_cons.mp hm with hEq | hTail
                · exact absurd hEq heq
                · exact hTail
            have hF' := lstack_mono hStack (Nat.le_refl _) (storeMono_refl _ _ _) (hKMono _ hNotIn)
            exact LConfigTyping.mk hbound hact hStore' hCont' (.eVal .vUnit) hF' hLin hContAcc'

    | @dropContLeaked k cell _ _ _ hk _ hoblig0 =>
        cases hExpr with
        | @eDropCont _ _ _ _ _ ct hvK hkt _ hoblig =>
            have ⟨hkEq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            obtain ⟨cell0, hk0, _, hproto', hqD', _, _⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            cases cell; cases ct
            simp at hproto' hqD' hoblig0 hoblig
            subst hproto'; cases hqD'
            rw [hoblig] at hoblig0; cases hoblig0

    | dropContReentered hk hused0 =>
        cases hExpr with
        | eDropCont hvK hkt hused _ =>
            have ⟨hkEq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
            cases hkEq
            obtain ⟨cell0, hk0, hused', _, _, _, _⟩ := lcontOk_get hCont hkt
            rw [hk] at hk0; cases hk0
            rw [hused] at hused'; rw [hused0] at hused'; cases hused'

/-! ## 6. Progress & Multi-Step Safety (`modality_progress`, `modality_safety_no_trap`) -/

theorem modality_progress {st : LState} {b : LTy}
    (hcfg : LConfigTyping st b) :
    st.isFinal ∨ ∃ st', LStep st st' := by
  cases hcfg with
  | @mk e F S K ST KT bound a _ O_e O_F C_e C_F hbound hact hStore hCont hExpr hStack hLin hContAcc =>
    cases hExpr with
    | eVal hv =>
        cases hStack with
        | sNil => left; trivial
        | sSeqCont _ _ _ =>
            right; exact ⟨_, .seqNext⟩
        | @sLetMark outerBound i ctys _ _ _ _ _ hle hlt hst hfreed hwf hF =>
            right
            obtain ⟨cells, hs, _, _⟩ := lstoreOk_get_active hStore hst
            have hv' := lval_strengthen hv hwf
            have hdis : ∀ (c : Nat) (ct : LCellTy), ctys[c]? = some ct → ct.mod.lower = .l1 → ct.consumed = true := by
              intro c ct hc hl1
              cases hcons : ct.consumed with
              | true => rfl
              | false =>
                  have hmem := (hLin.2 ⟨i, c⟩).mp ⟨ctys, ct, hst, hc, hl1, hcons⟩
                  rcases List.mem_append.mp hmem with h1 | h2
                  · have := (lval_oblig_lt hv').1 _ h1; dsimp at this; omega
                  · have := (lstack_oblig_lt hF).1 _ h2; dsimp at this; omega
            exact ⟨_, .regionExitOk hs (hasUnconsumedLin_false_of_discharged hStore hst hs hdis)⟩
    | eSeq _ _ _ => right; exact ⟨_, .seqPush⟩
    | eNewRegion _ _ _ _ => right; exact ⟨_, .regionEnter⟩
    | eAllocLin _ hst =>
        right
        obtain ⟨cells, hs, _, _⟩ := lstoreOk_get_active hStore hst
        exact ⟨_, .allocLinOk hs⟩
    | eConsumeLin hv =>
        right
        cases hv with
        | vLinLoc _ hst hc _ hcons =>
            obtain ⟨c0, hlook, _, hcons0, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
            exact ⟨_, .consumeLinOk hlook (hcons0.trans hcons)⟩
    | eGet hv _ =>
        right
        cases hv with
        | vRefLoc _ hst hc _ hcons _ _ =>
            obtain ⟨c0, hlook, _, hcons0, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
            exact ⟨_, .getOk hlook (hcons0.trans hcons)⟩
    | eReplace hv1 _ _ _ =>
        right
        cases hv1 with
        | vRefLoc _ hst hc _ hcons _ _ =>
            obtain ⟨c0, hlook, _, hcons0, _, _, _⟩ := lstoreOk_lookup_ok hStore hst hc
            exact ⟨_, .replaceOk hlook (hcons0.trans hcons)⟩
    | @eResume _ _ _ _ _ _ _ ct _ _ hvK hkt hused hAct _ _ =>
        right
        have ⟨hvKeq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
        subst hvKeq
        obtain ⟨cell0, hk0, hused0, hproto0, hqD0, _, _⟩ := lcontOk_get hCont hkt
        rcases cell0 with ⟨used0, proto0, qD0, bRet0, slice0⟩
        rcases ct with ⟨used1, cBound1, proto1, qD1, bRet1⟩
        simp at hproto0 hqD0 hused0 hused hAct
        subst hproto0; cases hqD0
        cases hdelta : proto0.deltaD qD0 ⟨_, hAct⟩ with
        | inl qP' =>
            exact ⟨_, .resumeOk (hAct := hAct) hk0 (hused0.trans hused) hdelta⟩
        | inr exitIdx =>
            exact ⟨_, .resumeFinOk (hAct := hAct) hk0 (hused0.trans hused) hdelta⟩
    | @eDropCont _ _ _ _ _ ct hvK hkt hused hoblig =>
        right
        have ⟨hvKeq, _, _, _, _, _, _, _⟩ := lval_contD_inv hvK
        subst hvKeq
        obtain ⟨cell0, hk0, hused0, hproto0, hqD0, _, _⟩ := lcontOk_get hCont hkt
        cases cell0; cases ct
        simp at hproto0 hqD0 hused0 hused hoblig
        subst hproto0; cases hqD0
        exact ⟨_, .dropContOk hk0 (hused0.trans hused) hoblig⟩

theorem modality_stepStar_preservation {st st' : LState} {b : LTy}
    (hcfg : LConfigTyping st b) (hstar : LStepStar st st') :
    LConfigTyping st' b := by
  induction hstar with
  | refl => exact hcfg
  | tail hstep _ ih => exact ih (modality_step_preservation hcfg hstep)

theorem modality_safety_no_trap {st st' : LState} {b : LTy}
    (hcfg : LConfigTyping st b) (hstar : LStepStar st st') :
    ¬ st'.isTrapped := by
  have hcfg' := modality_stepStar_preservation hcfg hstar
  cases hcfg'
  intro htrap
  exact htrap

end Irinquia.Proofs
