module Check where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Vec using (Vec; []; _∷_; lookup; head; tail; map; zipWith)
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

-- Context region and type-variable shifts
shiftR : ∀ {r n k} → Ctx r n k → Ctx (suc r) n k
shiftR = map (λ { (T , m) → (renTyR fsuc T , m) })

shiftT : ∀ {r n k} → Ctx r n k → Ctx r (suc n) k
shiftT = map (λ { (T , m) → (renTy fsuc T , m) })

-- Handler usage combination: lower obligation comes from body, upper permission sums body + handler
combineH : ∀ {k} → Usages k → Usages k → Usages k
combineH = zipWith (λ (mod l_b u_b) (mod l_h u_h) → mod l_b (u_b +U u_h))

-- Shared reborrow usage scaling: freezing a reference to shared (uω) scales source usage by uε (Bor)
scaleBorrow : ∀ {k} → Mod → Usages k → Usages k
scaleBorrow (mod _ uω) U = _·V_ uε U
scaleBorrow _          U = U

-- Inductive evidence that all captured variables with non-zero usage outlive `reg`
data CapturesWf {r n : ℕ} (reg : Fin r) : ∀ {k} → Ctx r n k → Usages k → Set where
  cwf-nil  : CapturesWf reg [] []
  cwf-zero : ∀ {k T m} {Γ : Ctx r n k} {us : Usages k}
           → CapturesWf reg Γ us
           → CapturesWf reg ((T , m) ∷ Γ) (mod l0 u0 ∷ us)
  cwf-used : ∀ {k T m u} {Γ : Ctx r n k} {us : Usages k}
           → WfAt reg T
           → CapturesWf reg Γ us
           → CapturesWf reg ((T , m) ∷ Γ) (u ∷ us)

-- At the innermost region fzero, any context and usage vector is trivially well-formed
cwf-fzero : ∀ {r n k} (Γ : Ctx (suc r) n k) (U : Usages k) → CapturesWf fzero Γ U
cwf-fzero [] [] = cwf-nil
cwf-fzero ((T , m) ∷ Γ) (u ∷ us) = cwf-used (wfAt-fzero T) (cwf-fzero Γ us)

-- Inductive Typing Relation (Evidence-Passing)
infix 4 _⊢_∶_⊣_

data _⊢_∶_⊣_ : ∀ {r n k} → Ctx r n k → Tm r n k → Ty r n → Usages k → Set where
  t-var : ∀ {r n k} {Γ : Ctx r n k} (i : Fin k)
        → Γ ⊢ var i ∶ proj₁ (lookup Γ i) ⊣ oneHot i Lin

  t-unit : ∀ {r n k} {Γ : Ctx r n k}
         → Γ ⊢ unit ∶ tunit ⊣ zeros

  t-lam : ∀ {r n k} {Γ : Ctx r n k} {reg m A B b} {U : Usages (suc k)}
        → ((A , tyMod A ⊓ m) ∷ Γ) ⊢ b ∶ B ⊣ U
        → head U ⊑ (tyMod A ⊓ m)
        → WfAt reg A
        → WfAt reg B
        → CapturesWf reg Γ (tail U)
        → Γ ⊢ lam b ∶ tarr reg m A B ⊣ (_·V_ (upper m) (tail U))

  t-app : ∀ {r n k} {Γ : Ctx r n k} {reg m A B f a Uf Ua}
        → Γ ⊢ f ∶ tarr reg m A B ⊣ Uf
        → Γ ⊢ a ∶ A ⊣ Ua
        → Γ ⊢ app f a ∶ B ⊣ (Uf +V Ua)

  t-tlam : ∀ {r n k} {Γ : Ctx r n k} {A b U}
         → shiftT Γ ⊢ b ∶ A ⊣ U
         → Γ ⊢ tlam b ∶ tall A ⊣ U

  t-tapp : ∀ {r n k} {Γ : Ctx r n k} {B t U} (A : Ty r n)
         → Γ ⊢ t ∶ tall B ⊣ U
         → Γ ⊢ tapp t A ∶ inst B A ⊣ U

  -- Bounded Region Quantification: ∀ (ρ ≤F bound). A
  t-rlam : ∀ {r n k} {Γ : Ctx r n k} {bound : Fin r} {A b U}
         → shiftR Γ ⊢ b ∶ A ⊣ U
         → Γ ⊢ rlam bound b ∶ trall bound A ⊣ U

  t-rapp : ∀ {r n k} {Γ : Ctx r n k} {bound : Fin r} {B t U} (reg : Fin r)
         → Γ ⊢ t ∶ trall bound B ⊣ U
         → reg ≤F bound
         → Γ ⊢ rapp t reg ∶ instR B reg ⊣ U

  -- Region allocation requires referent type A to outlive reg and be droppable (lower ≤ l0)
  t-new : ∀ {r n k} {Γ : Ctx r n k} {m A v U} (reg : Fin r)
        → Γ ⊢ v ∶ A ⊣ U
        → WfAt reg A
        → lower (tyMod A) ≤L l0
        → Γ ⊢ new reg v ∶ tref reg m A ⊣ U

  -- Dereferencing requires referent type A to be copyable (uω ≤U upper (tyMod A))
  t-get : ∀ {r n k} {Γ : Ctx r n k} {reg m A p U}
        → Γ ⊢ p ∶ tref reg m A ⊣ U
        → uω ≤U upper (tyMod A)
        → Γ ⊢ get p ∶ A ⊣ U

  -- Mutation requires an exclusive reference (upper m ≤U u1) and a droppable referent (lower (tyMod A) ≤L l0)
  t-put : ∀ {r n k} {Γ : Ctx r n k} {reg m A p v Up Uv}
        → Γ ⊢ p ∶ tref reg m A ⊣ Up
        → Γ ⊢ v ∶ A ⊣ Uv
        → WfAt reg A
        → upper m ≤U u1
        → lower (tyMod A) ≤L l0
        → Γ ⊢ put p v ∶ tunit ⊣ (Up +V Uv)

  -- Reference reborrow: narrows lifetime (dst ≤F src) and degrades uniqueness (m_src ⊑ m_dst)
  t-reborrow-ref : ∀ {r n k} {Γ : Ctx r n k} {src m_src A e U} (dst : Fin r) (m_dst : Mod)
                 → Γ ⊢ e ∶ tref src m_src A ⊣ U
                 → dst ≤F src
                 → m_src ⊑ m_dst
                 → Γ ⊢ reborrow dst m_dst e ∶ tref dst m_dst A ⊣ scaleBorrow m_dst U

  -- Continuation reborrow: narrows lifetime (dst ≤F src) and weakens capability (m_src ⊑ m_dst)
  t-reborrow-cont : ∀ {r n k} {Γ : Ctx r n k} {src m_src A B e U} (dst : Fin r) (m_dst : Mod)
                  → Γ ⊢ e ∶ tcont src m_src A B ⊣ U
                  → dst ≤F src
                  → m_src ⊑ m_dst
                  → Γ ⊢ reborrow dst m_dst e ∶ tcont dst m_dst A B ⊣ U

  -- Lexical region: body type B_body lowers to outer scope B via StrengthenTy
  t-region : ∀ {r n k} {Γ : Ctx r n k} {b B_body B U}
           → shiftR Γ ⊢ b ∶ B_body ⊣ U
           → StrengthenTy B_body B
           → Γ ⊢ region b ∶ B ⊣ U

  -- Delimited effect handler
  t-handle : ∀ {r n k} {Γ : Ctx r n k} {b h B_body B}
             {U_b : Usages (suc k)} {U_h : Usages (suc (suc k))}
             (kreg : Fin (suc r)) (m : Mod) (A B_eff : Ty (suc r) n)
           → upper m ≤U u1
           → WfAt kreg A
           → WfAt kreg B_eff
           → WfAt kreg B_body
           → ((ttag fzero m A B_eff , m) ∷ shiftR Γ) ⊢ b ∶ B_body ⊣ U_b
           → head U_b ⊑ m
           → ((tcont kreg m B_eff B_body , m) ∷ (A , tyMod A) ∷ shiftR Γ) ⊢ h ∶ B_body ⊣ U_h
           → head U_h ⊑ m
           → head (tail U_h) ⊑ tyMod A
           → CapturesWf kreg (shiftR Γ) (combineH (tail U_b) (tail (tail U_h)))
           → StrengthenTy B_body B
           → Γ ⊢ handle kreg m A B_eff b h ∶ B ⊣ combineH (tail U_b) (tail (tail U_h))

  -- Effect invocation (on innermost enclosing handler tag fzero)
  t-perform : ∀ {r n k} {Γ : Ctx (suc r) n k} {m A B Tres tg a res cln Utg Ua Ures Ucln}
            → Γ ⊢ tg ∶ ttag fzero m A B ⊣ Utg
            → Γ ⊢ a ∶ A ⊣ Ua
            → ((B , tyMod B) ∷ Γ) ⊢ res ∶ Tres ⊣ Ures
            → head Ures ⊑ tyMod B
            → Γ ⊢ cln ∶ tunit ⊣ Ucln
            → Γ ⊢ perform tg a res cln ∶ Tres ⊣ (Utg +V Ua +V (tail Ures ⊔V Ucln))

  t-resume : ∀ {r n k} {Γ : Ctx r n k} {reg m A B k_cont v Uk Uv}
           → Γ ⊢ k_cont ∶ tcont reg m A B ⊣ Uk
           → Γ ⊢ v ∶ A ⊣ Uv
           → Γ ⊢ resume k_cont v ∶ B ⊣ (Uk +V Uv)

  t-cleanup : ∀ {r n k} {Γ : Ctx r n k} {reg m A B k_cont Uk}
            → Γ ⊢ k_cont ∶ tcont reg m A B ⊣ Uk
            → Γ ⊢ cleanup k_cont ∶ tunit ⊣ Uk

  t-fix : ∀ {r n k} {Γ : Ctx (suc r) n k} {A f U}
        → Γ ⊢ f ∶ tarr fzero Any A A ⊣ U
        → Γ ⊢ fix f ∶ A ⊣ U

  t-abort : ∀ {r n k} {Γ : Ctx r n k} {a U} (A : Ty r n)
          → Γ ⊢ a ∶ tnever ⊣ U
          → Γ ⊢ abort a ∶ A ⊣ U

  t-ann : ∀ {r n k} {Γ : Ctx r n k} {t U} (A : Ty r n)
        → Γ ⊢ t ∶ A ⊣ U
        → Γ ⊢ ann t A ∶ A ⊣ U

  t-roll : ∀ {r n k} {Γ : Ctx r n k} {A t U}
         → Γ ⊢ t ∶ inst A (tmu A) ⊣ U
         → Γ ⊢ roll t ∶ tmu A ⊣ U

  t-unroll : ∀ {r n k} {Γ : Ctx r n k} {A t U}
           → Γ ⊢ t ∶ tmu A ⊣ U
           → Γ ⊢ unroll t ∶ inst A (tmu A) ⊣ U

WellTyped : ∀ {r n} → Tm r n 0 → Ty r n → Set
WellTyped t A = [] ⊢ t ∶ A ⊣ []
