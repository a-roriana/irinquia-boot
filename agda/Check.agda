module Check where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ; suc; _≡ᵇ_; _≤ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.Vec using (Vec; []; _∷_; lookup; map; zipWith)
open import Syntax
open import Modality

Ctx : ℕ → ℕ → ℕ → Set
Ctx r n k = Vec (Ty r n × Mod) k

Usages : ℕ → Set
Usages k = Vec Mod k

zeros : ∀ {k} → Usages k
zeros {ℕ.zero} = []
zeros {suc k} = Zero ∷ zeros {k}

oneHot : ∀ {k} → Fin k → Mod → Usages k
oneHot fzero m = m ∷ zeros
oneHot (fsuc i) m = Zero ∷ oneHot i m

_+V_ : ∀ {k} → Usages k → Usages k → Usages k
_+V_ = zipWith _+_

infixl 20 _+V_

_⊔V_ : ∀ {k} → Usages k → Usages k → Usages k
_⊔V_ = zipWith _⊔_

infixl 20 _⊔V_

_·V_ : ∀ {k} → Upper → Usages k → Usages k
_·V_ u = map (u ·_)

infixl 1 _>>_

_>>_ : ∀ {A B : Set} → Maybe A → Maybe B → Maybe B
nothing >> m = nothing
just _ >> m = m

expect : ∀ {r n} → Ty r n → Maybe (Ty r n) → Maybe (Ty r n)
expect A nothing = just A
expect A (just C) with eqTy A C
... | true = just A
... | false = nothing

mapM : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapM f nothing = nothing
mapM f (just x) = just (f x)

-- Strengthening a type when leaving a lexical region:
-- If the type contains references to fzero (the region being exited), strengthening fails (returns nothing).
strengthenFin : ∀ {r} → Fin (suc r) → Maybe (Fin r)
strengthenFin fzero = nothing
strengthenFin (fsuc i) = just i

strengthenTy : ∀ {r n} → Ty (suc r) n → Maybe (Ty r n)
strengthenTy (tvar i) = just (tvar i)
strengthenTy tunit = just tunit
strengthenTy tnever = just tnever
strengthenTy (tarr reg m A B) =
  strengthenFin reg >>= λ reg' →
  strengthenTy A >>= λ A' →
  strengthenTy B >>= λ B' →
  just (tarr reg' m A' B')
strengthenTy (tall A) =
  strengthenTy A >>= λ A' →
  just (tall A')
strengthenTy (tref reg A) =
  strengthenFin reg >>= λ reg' →
  strengthenTy A >>= λ A' →
  just (tref reg' A')
strengthenTy (tmu A) =
  strengthenTy A >>= λ A' →
  just (tmu A')
strengthenTy (ttag reg m A B) =
  strengthenFin reg >>= λ reg' →
  strengthenTy A >>= λ A' →
  strengthenTy B >>= λ B' →
  just (ttag reg' m A' B')
strengthenTy (tcont reg m A B) =
  strengthenFin reg >>= λ reg' →
  strengthenTy A >>= λ A' →
  strengthenTy B >>= λ B' →
  just (tcont reg' m A' B')

-- Check if actual usage satisfies declared modality contract
checkUsage : Mod → Mod → Bool
checkUsage actual decl = actual ⊑ decl

-- Check that all captured variables used by an escaping closure outlive the closure's region
-- (Normal closures have reg = fzero, where wfAt fzero T is always true)
checkCapturesWf : ∀ {r n k} → Fin r → Ctx r n k → Usages k → Bool
checkCapturesWf reg [] [] = true
checkCapturesWf reg ((T , _) ∷ Γ) (mod l0 u0 ∷ us) = checkCapturesWf reg Γ us
checkCapturesWf reg ((T , _) ∷ Γ) (_ ∷ us) = wfAt reg T ∧ checkCapturesWf reg Γ us

mutual
  tc : ∀ {r n k} → Ctx r n k → Tm r n k → Maybe (Ty r n) → Maybe (Ty r n × Usages k)
  tc Γ (var i) e with lookup Γ i
  ... | (A , m) with expect A e
  ...   | nothing = nothing
  ...   | just A' = just (A' , oneHot i Lin)

  tc Γ unit e = expect tunit e >>= λ T → just (T , zeros)

  tc Γ (lam b) nothing = nothing
  tc {r} {n} {k} Γ (lam b) (just (tarr reg m A B)) =
    let m_arg = tyMod A ⊓ m in
    tc ((A , m_arg) ∷ Γ) b (just B) >>= λ { (_ , (u ∷ U_body)) →
      if checkUsage u m_arg ∧ wfAt reg A ∧ wfAt reg B ∧ checkCapturesWf reg Γ U_body
      then just (tarr reg m A B , _·V_ (upper m) U_body)
      else nothing }
  tc Γ (lam b) (just _) = nothing

  tc Γ (app f a) e =
    tc Γ f nothing >>= λ { (tarr reg m A B , Uf) →
      tc Γ a (just A) >>= λ { (_ , Ua) →
        expect B e >>= λ B' →
        just (B' , (Uf +V Ua)) } ;
      _ → nothing }

  tc Γ (tlam b) nothing = nothing
  tc {r} {n} {k} Γ (tlam b) (just (tall A)) =
    tc (map (λ { (T , m) → (renTy fsuc T , m) }) Γ) b (just A) >>= λ { (_ , U) →
      just (tall A , U) }
  tc Γ (tlam b) (just _) = nothing

  tc Γ (tapp t A) e =
    tc Γ t nothing >>= λ { (tall B , U) →
      expect (inst B A) e >>= λ B' →
      just (B' , U) ;
      _ → nothing }

  tc Γ (loc reg i) _ = nothing

  tc Γ (new reg v) e =
    tc Γ v nothing >>= λ { (A , U) →
      if wfAt reg A
      then (expect (tref reg A) e >>= λ T → just (T , U))
      else nothing }

  tc Γ (get p) e =
    tc Γ p nothing >>= λ { (tref reg A , U) →
      expect A e >>= λ A' →
      just (A' , U) ;
      _ → nothing }

  tc Γ (put p v) e =
    tc Γ p nothing >>= λ { (tref reg A , Up) →
      tc Γ v (just A) >>= λ { (_ , Uv) →
        if wfAt reg A
        then (expect tunit e >>= λ T → just (T , (Up +V Uv)))
        else nothing } ;
      _ → nothing }

  -- Reborrow: explicitly narrow lifetime of reference or continuation to an inner/shorter region
  tc Γ (reborrow dst e) exp =
    tc Γ e nothing >>= λ { (tref src A , U) →
      if toℕ dst ≤ᵇ toℕ src
      then (expect (tref dst A) exp >>= λ T → just (T , U))
      else nothing ;
    (tcont src m A B , U) →
      if toℕ dst ≤ᵇ toℕ src
      then (expect (tcont dst m A B) exp >>= λ T → just (T , U))
      else nothing ;
    _ → nothing }

  -- Lexical region construct: body executes in an extended region level (suc r).
  -- Returned type is strengthened so that no inner-region references can escape.
  tc {r} {n} {k} Γ (region b) e =
    let e' = mapM (renTyR fsuc) e in
    tc (map (λ { (T , m) → (renTyR fsuc T , m) }) Γ) b e' >>= λ { (B , U) →
      strengthenTy B >>= λ B' →
      expect B' e >>= λ B'' →
      just (B'' , U) }

  -- Handler block: the body runs in an extended region context with the
  -- handler tag bound with modality m and type ttag fzero m A B.
  -- The handler clause h binds (cont, arg): cont has type tcont kreg m B B_body,
  -- arg has type A with its intrinsic modality tyMod A.
  -- kreg in Fin (suc r): fzero means downward continuation (local to handler);
  -- fsuc reg means escaping continuation targeting outer region reg.
  -- As in lang.typ: continuations and handlers have 1 usage upper bound always (non-reentrant: upper m ≤U u1).
  -- If kreg is escaping (fsuc reg), checkCapturesWf kreg Γ' U_h ensures h does not capture local region 0 references.
  -- The result is strengthened like `region` so no inner-region reference can escape.
  tc {r} {n} {k} Γ (handle kreg m A B b h) e with (upper m ≤U u1) ∧ wfAt kreg A ∧ wfAt kreg B
  ... | false = nothing
  ... | true =
    let Γ' = map (λ { (T , m') → (renTyR fsuc T , m') }) Γ in
    let e' = mapM (renTyR fsuc) e in
    tc ((ttag fzero m A B , m) ∷ Γ') b e' >>= λ { (B_body , (u_tag ∷ U_b)) →
      if checkUsage u_tag m
      then (tc ((tcont kreg m B B_body , m) ∷ (A , tyMod A) ∷ Γ') h (just B_body) >>= λ { (_ , (u_k ∷ u_arg ∷ U_h)) →
              if checkUsage u_k m ∧ checkUsage u_arg (tyMod A) ∧ checkCapturesWf kreg Γ' U_h ∧ wfAt kreg B_body
              then (strengthenTy B_body >>= λ B_ret →
                    expect B_ret e >>= λ B_final →
                    just (B_final , zipWith (λ (mod l_b u_b) (mod l_h u_h) → mod l_b (u_b +U u_h)) U_b U_h))
              else nothing })
      else nothing }

  -- Perform effect: tag, payload, resume continuation branch, and in-band cleanup branch.
  -- Tag/perform consistency: only the tag bound by the INNERMOST enclosing
  -- handle (ttag fzero m A B) may be performed.  Nested handles weaken outer
  -- tags to fsuc+, so `ttag fzero` picks exactly the nearest delimiter —
  -- the prompt that will actually catch this perform at runtime.
  tc Γ (perform tg a res cln) e =
    tc Γ tg nothing >>= λ { (ttag fzero m A B , Utg) →
      tc Γ a (just A) >>= λ { (_ , Ua) →
        tc ((B , tyMod B) ∷ Γ) res e >>= λ { (Tres , (u_b ∷ Ures)) →
          if checkUsage u_b (tyMod B)
          then (tc Γ cln (just tunit) >>= λ { (_ , Ucln) →
                  just (Tres , (Utg +V Ua +V (Ures ⊔V Ucln))) })
          else nothing } } ;
      _ → nothing }

  -- Symmetric continuation methods: resume and in-band cleanup
  tc Γ (resume k v) e =
    tc Γ k nothing >>= λ { (tcont reg m A B , Uk) →
      tc Γ v (just A) >>= λ { (_ , Uv) →
        expect B e >>= λ B' →
        just (B' , (Uk +V Uv)) } ;
      _ → nothing }

  tc Γ (cleanup k) e =
    tc Γ k nothing >>= λ { (tcont reg m A B , Uk) →
      expect tunit e >>= λ T →
      just (T , Uk) ;
      _ → nothing }

  tc Γ (fix f) nothing = nothing
  -- `fix f` is typed at `tarr fzero Any A A`, which needs a region index;
  -- with zero regions no arrow type exists at all, so fix is untypeable there.
  tc {suc r} {n} {k} Γ (fix f) (just A) =
    tc Γ f (just (tarr fzero Any A A)) >>= λ { (_ , U) →
      just (A , U) }
  tc {_} Γ (fix f) (just A) = nothing

  tc Γ (abort a) nothing = nothing
  tc Γ (abort a) (just A) =
    tc Γ a (just tnever) >>= λ { (_ , U) →
      just (A , U) }

  tc Γ (ann t A) e =
    tc Γ t (just A) >>= λ { (_ , U) →
      expect A e >>= λ A' →
      just (A' , U) }

  tc Γ (roll t) nothing = nothing
  tc Γ (roll t) (just (tmu A)) =
    tc Γ t (just (inst A (tmu A))) >>= λ { (_ , U) →
      just (tmu A , U) }
  tc Γ (roll t) (just _) = nothing

  tc Γ (unroll t) e =
    tc Γ t nothing >>= λ { (tmu A , U) →
      expect (inst A (tmu A)) e >>= λ T →
      just (T , U) ;
      _ → nothing }

typeOf : ∀ {n} → Tm 1 n 0 → Maybe (Ty 1 n)
typeOf t = tc [] t nothing >>= λ { (A , _) → just A }

typeCheck : ∀ {n} → Tm 1 n 0 → Ty 1 n → Bool
typeCheck t A with tc [] t (just A)
... | just _ = true
... | nothing = false
