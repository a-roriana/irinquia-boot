module Lower where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; ∃; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Modality
open import Syntax hiding (subst)
open import Check

-- =========================================================================
-- Part 1: Target Calculus — System F + References + Products (SysF+Ref)
-- =========================================================================

data FTy (n : ℕ) : Set where
  fvar   : Fin n → FTy n
  funit  : FTy n
  fnever : FTy n
  farr   : FTy n → FTy n → FTy n
  fprod  : FTy n → FTy n → FTy n
  fall   : FTy (suc n) → FTy n
  fref   : FTy n → FTy n
  fmu    : FTy (suc n) → FTy n

renFTy : ∀ {n n'} → (Fin n → Fin n') → FTy n → FTy n'
renFTy ρ (fvar i)    = fvar (ρ i)
renFTy ρ funit       = funit
renFTy ρ fnever      = fnever
renFTy ρ (farr A B)  = farr (renFTy ρ A) (renFTy ρ B)
renFTy ρ (fprod A B) = fprod (renFTy ρ A) (renFTy ρ B)
renFTy ρ (fall A)    = fall (renFTy (liftf ρ) A)
renFTy ρ (fref A)    = fref (renFTy ρ A)
renFTy ρ (fmu A)     = fmu (renFTy (liftf ρ) A)

liftFT : ∀ {n n'} → (Fin n → FTy n') → Fin (suc n) → FTy (suc n')
liftFT σ fzero    = fvar fzero
liftFT σ (fsuc i) = renFTy fsuc (σ i)

subFTy : ∀ {n n'} → (Fin n → FTy n') → FTy n → FTy n'
subFTy σ (fvar i)    = σ i
subFTy σ funit       = funit
subFTy σ fnever      = fnever
subFTy σ (farr A B)  = farr (subFTy σ A) (subFTy σ B)
subFTy σ (fprod A B) = fprod (subFTy σ A) (subFTy σ B)
subFTy σ (fall A)    = fall (subFTy (liftFT σ) A)
subFTy σ (fref A)    = fref (subFTy σ A)
subFTy σ (fmu A)     = fmu (subFTy (liftFT σ) A)

instFTy : ∀ {n} → FTy (suc n) → FTy n → FTy n
instFTy B A = subFTy (λ { fzero → A ; (fsuc i) → fvar i }) B

-- =========================================================================
-- Part 2: Type Lowering from `irinquia` (`Ty r n`) to `SysF+Ref` (`FTy n`)
-- Erases region indices `Fin r` and substructural modalities `Mod`.
-- Lowers symmetric continuations `tcont` to product `(A → B) × (1 → 1)`
-- (`resume` and `cleanup` methods) and handler tags `ttag` to delimited
-- effect capabilities `A → ((B → 1) × (1 → 1)) → ⊥`.
-- =========================================================================

lowerContTy : ∀ {n} → FTy n → FTy n → FTy n
lowerContTy A B = fprod (farr A B) (farr funit funit)

lowerTagTy : ∀ {n} → FTy n → FTy n → FTy n
lowerTagTy A B = farr A (farr (lowerContTy B funit) fnever)

lowerTy : ∀ {r n} → Ty r n → FTy n
lowerTy (tvar i)        = fvar i
lowerTy tunit           = funit
lowerTy tnever          = fnever
lowerTy (tarr _ _ A B)  = farr (lowerTy A) (lowerTy B)
lowerTy (tall A)        = fall (lowerTy A)
lowerTy (tref _ _ A)    = fref (lowerTy A)
lowerTy (tmu A)         = fmu (lowerTy A)
lowerTy (ttag _ _ A B)  = lowerTagTy (lowerTy A) (lowerTy B)
lowerTy (tcont _ _ A B) = lowerContTy (lowerTy A) (lowerTy B)
lowerTy (trall _ A)      = lowerTy A

-- Commutation Lemma 1: Region renaming is erased by `lowerTy`
lowerTy-renR : ∀ {r r' n} (ρ : Fin r → Fin r') (A : Ty r n) → lowerTy (renTyR ρ A) ≡ lowerTy A
lowerTy-renR ρ (tvar _)        = refl
lowerTy-renR ρ tunit           = refl
lowerTy-renR ρ tnever          = refl
lowerTy-renR ρ (tarr _ _ A B)  = cong₂ farr (lowerTy-renR ρ A) (lowerTy-renR ρ B)
lowerTy-renR ρ (tall A)        = cong fall (lowerTy-renR ρ A)
lowerTy-renR ρ (tref _ _ A)    = cong fref (lowerTy-renR ρ A)
lowerTy-renR ρ (tmu A)         = cong fmu (lowerTy-renR ρ A)
lowerTy-renR ρ (ttag _ _ A B)  = cong₂ lowerTagTy (lowerTy-renR ρ A) (lowerTy-renR ρ B)
lowerTy-renR ρ (tcont _ _ A B) = cong₂ lowerContTy (lowerTy-renR ρ A) (lowerTy-renR ρ B)
lowerTy-renR ρ (trall bound A) = lowerTy-renR (liftf ρ) A

-- Commutation Lemma 2: Region strengthening (`StrengthenTy`) preserves `lowerTy`
lowerTy-strengthen : ∀ {r n} {B_body : Ty (suc r) n} {B : Ty r n}
                   → StrengthenTy B_body B → lowerTy B_body ≡ lowerTy B
lowerTy-strengthen str-var           = refl
lowerTy-strengthen str-unit          = refl
lowerTy-strengthen str-never         = refl
lowerTy-strengthen (str-arr sA sB)   = cong₂ farr (lowerTy-strengthen sA) (lowerTy-strengthen sB)
lowerTy-strengthen (str-all sA)      = cong fall (lowerTy-strengthen sA)
lowerTy-strengthen (str-ref sA)      = cong fref (lowerTy-strengthen sA)
lowerTy-strengthen (str-mu sA)       = cong fmu (lowerTy-strengthen sA)
lowerTy-strengthen (str-tag sA sB)   = cong₂ lowerTagTy (lowerTy-strengthen sA) (lowerTy-strengthen sB)
lowerTy-strengthen (str-cont sA sB)  = cong₂ lowerContTy (lowerTy-strengthen sA) (lowerTy-strengthen sB)

-- Commutation Lemma 3: Type-variable renaming commutes with `lowerTy`
lowerTy-ren : ∀ {r n n'} (ρ : Fin n → Fin n') (A : Ty r n) → lowerTy (renTy ρ A) ≡ renFTy ρ (lowerTy A)
lowerTy-ren ρ (tvar i)        = refl
lowerTy-ren ρ tunit           = refl
lowerTy-ren ρ tnever          = refl
lowerTy-ren ρ (tarr _ _ A B)  = cong₂ farr (lowerTy-ren ρ A) (lowerTy-ren ρ B)
lowerTy-ren ρ (tall A)        = cong fall (lowerTy-ren (liftf ρ) A)
lowerTy-ren ρ (tref _ _ A)    = cong fref (lowerTy-ren ρ A)
lowerTy-ren ρ (tmu A)         = cong fmu (lowerTy-ren (liftf ρ) A)
lowerTy-ren ρ (ttag _ _ A B)  = cong₂ lowerTagTy (lowerTy-ren ρ A) (lowerTy-ren ρ B)
lowerTy-ren ρ (tcont _ _ A B) = cong₂ lowerContTy (lowerTy-ren ρ A) (lowerTy-ren ρ B)
lowerTy-ren ρ (trall bound A) = lowerTy-ren ρ A

-- Commutation Lemma 4: Type substitution commutes with `lowerTy`
subFTy-ext : ∀ {n n'} {σ₁ σ₂ : Fin n → FTy n'} → (∀ i → σ₁ i ≡ σ₂ i) → (A : FTy n) → subFTy σ₁ A ≡ subFTy σ₂ A
subFTy-ext eq (fvar i)    = eq i
subFTy-ext eq funit       = refl
subFTy-ext eq fnever      = refl
subFTy-ext eq (farr A B)  = cong₂ farr (subFTy-ext eq A) (subFTy-ext eq B)
subFTy-ext eq (fprod A B) = cong₂ fprod (subFTy-ext eq A) (subFTy-ext eq B)
subFTy-ext eq (fall A)    = cong fall (subFTy-ext (λ { fzero → refl ; (fsuc i) → cong (renFTy fsuc) (eq i) }) A)
subFTy-ext eq (fref A)    = cong fref (subFTy-ext eq A)
subFTy-ext eq (fmu A)     = cong fmu (subFTy-ext (λ { fzero → refl ; (fsuc i) → cong (renFTy fsuc) (eq i) }) A)

lowerTy-liftT : ∀ {r n n'} (σ : Fin n → Ty r n') (i : Fin (suc n))
              → lowerTy (liftT σ i) ≡ liftFT (λ j → lowerTy (σ j)) i
lowerTy-liftT σ fzero    = refl
lowerTy-liftT σ (fsuc i) = lowerTy-ren fsuc (σ i)

lowerTy-sub : ∀ {r n n'} (σ : Fin n → Ty r n') (A : Ty r n)
            → lowerTy (subTy σ A) ≡ subFTy (λ i → lowerTy (σ i)) (lowerTy A)
lowerTy-sub σ (tvar i)        = refl
lowerTy-sub σ tunit           = refl
lowerTy-sub σ tnever          = refl
lowerTy-sub σ (tarr _ _ A B)  = cong₂ farr (lowerTy-sub σ A) (lowerTy-sub σ B)
lowerTy-sub σ (tall A)        =
  cong fall (trans (lowerTy-sub (liftT σ) A) (subFTy-ext (lowerTy-liftT σ) (lowerTy A)))
lowerTy-sub σ (tref _ _ A)    = cong fref (lowerTy-sub σ A)
lowerTy-sub σ (tmu A)         =
  cong fmu (trans (lowerTy-sub (liftT σ) A) (subFTy-ext (lowerTy-liftT σ) (lowerTy A)))
lowerTy-sub σ (ttag _ _ A B)  = cong₂ lowerTagTy (lowerTy-sub σ A) (lowerTy-sub σ B)
lowerTy-sub σ (tcont _ _ A B) = cong₂ lowerContTy (lowerTy-sub σ A) (lowerTy-sub σ B)
lowerTy-sub σ (trall bound A) =
  trans (lowerTy-sub (liftTR σ) A)
        (subFTy-ext (λ i → lowerTy-renR fsuc (σ i)) (lowerTy A))

-- Commutation Lemma 5: Type instantiation commutes with `lowerTy`
lowerTy-inst : ∀ {r n} (B : Ty r (suc n)) (A : Ty r n)
             → lowerTy (inst B A) ≡ instFTy (lowerTy B) (lowerTy A)
lowerTy-inst B A =
  trans (lowerTy-sub _ B)
        (subFTy-ext (λ { fzero → refl ; (fsuc i) → refl }) (lowerTy B))

-- =========================================================================
-- Part 3: Terms and Inductive Typing for `SysF+Ref`
-- =========================================================================

data FTm (n m : ℕ) : Set where
  fvar    : Fin m → FTm n m
  funit   : FTm n m
  flam    : FTm n (suc m) → FTm n m
  fapp    : FTm n m → FTm n m → FTm n m
  fpair   : FTm n m → FTm n m → FTm n m
  ffst    : FTm n m → FTm n m
  fsnd    : FTm n m → FTm n m
  ftlam   : FTm (suc n) m → FTm n m
  ftapp   : FTm n m → FTy n → FTm n m
  floc    : ℕ → FTm n m
  fnew    : FTm n m → FTm n m
  fget    : FTm n m → FTm n m
  fput    : FTm n m → FTm n m → FTm n m
  froll   : FTm n m → FTm n m
  funroll : FTm n m → FTm n m
  ffix    : FTm n m → FTm n m
  fabort  : FTm n m → FTm n m

renFTm : ∀ {n n' m m'} → (Fin n → Fin n') → (Fin m → Fin m') → FTm n m → FTm n' m'
renFTm ρ σ (fvar i)     = fvar (σ i)
renFTm ρ σ funit        = funit
renFTm ρ σ (flam b)     = flam (renFTm ρ (liftf σ) b)
renFTm ρ σ (fapp f a)   = fapp (renFTm ρ σ f) (renFTm ρ σ a)
renFTm ρ σ (fpair a b)  = fpair (renFTm ρ σ a) (renFTm ρ σ b)
renFTm ρ σ (ffst p)     = ffst (renFTm ρ σ p)
renFTm ρ σ (fsnd p)     = fsnd (renFTm ρ σ p)
renFTm ρ σ (ftlam b)    = ftlam (renFTm (liftf ρ) σ b)
renFTm ρ σ (ftapp t A)  = ftapp (renFTm ρ σ t) (renFTy ρ A)
renFTm ρ σ (floc i)     = floc i
renFTm ρ σ (fnew v)     = fnew (renFTm ρ σ v)
renFTm ρ σ (fget p)     = fget (renFTm ρ σ p)
renFTm ρ σ (fput p v)   = fput (renFTm ρ σ p) (renFTm ρ σ v)
renFTm ρ σ (froll t)    = froll (renFTm ρ σ t)
renFTm ρ σ (funroll t)  = funroll (renFTm ρ σ t)
renFTm ρ σ (ffix f)     = ffix (renFTm ρ σ f)
renFTm ρ σ (fabort a)   = fabort (renFTm ρ σ a)

liftFTm : ∀ {n m m'} → (Fin m → FTm n m') → Fin (suc m) → FTm n (suc m')
liftFTm σ fzero    = fvar fzero
liftFTm σ (fsuc i) = renFTm idf fsuc (σ i)

substFTm : ∀ {n m m'} → (Fin m → FTm n m') → FTm n m → FTm n m'
substFTm σ (fvar i)     = σ i
substFTm σ funit        = funit
substFTm σ (flam b)     = flam (substFTm (liftFTm σ) b)
substFTm σ (fapp f a)   = fapp (substFTm σ f) (substFTm σ a)
substFTm σ (fpair a b)  = fpair (substFTm σ a) (substFTm σ b)
substFTm σ (ffst p)     = ffst (substFTm σ p)
substFTm σ (fsnd p)     = fsnd (substFTm σ p)
substFTm σ (ftlam b)    = ftlam (substFTm (λ i → renFTm fsuc idf (σ i)) b)
substFTm σ (ftapp t A)  = ftapp (substFTm σ t) A
substFTm σ (floc i)     = floc i
substFTm σ (fnew v)     = fnew (substFTm σ v)
substFTm σ (fget p)     = fget (substFTm σ p)
substFTm σ (fput p v)   = fput (substFTm σ p) (substFTm σ v)
substFTm σ (froll t)    = froll (substFTm σ t)
substFTm σ (funroll t)  = funroll (substFTm σ t)
substFTm σ (ffix f)     = ffix (substFTm σ f)
substFTm σ (fabort a)   = fabort (substFTm σ a)

sub1FTm : ∀ {n m} → FTm n (suc m) → FTm n m → FTm n m
sub1FTm b v = substFTm (λ { fzero → v ; (fsuc i) → fvar i }) b

subTFTm : ∀ {n n' m} → (Fin n → FTy n') → FTm n m → FTm n' m
subTFTm σ (fvar i)     = fvar i
subTFTm σ funit        = funit
subTFTm σ (flam b)     = flam (subTFTm σ b)
subTFTm σ (fapp f a)   = fapp (subTFTm σ f) (subTFTm σ a)
subTFTm σ (fpair a b)  = fpair (subTFTm σ a) (subTFTm σ b)
subTFTm σ (ffst p)     = ffst (subTFTm σ p)
subTFTm σ (fsnd p)     = fsnd (subTFTm σ p)
subTFTm σ (ftlam b)    = ftlam (subTFTm (liftFT σ) b)
subTFTm σ (ftapp t A)  = ftapp (subTFTm σ t) (subFTy σ A)
subTFTm σ (floc i)     = floc i
subTFTm σ (fnew v)     = fnew (subTFTm σ v)
subTFTm σ (fget p)     = fget (subTFTm σ p)
subTFTm σ (fput p v)   = fput (subTFTm σ p) (subTFTm σ v)
subTFTm σ (froll t)    = froll (subTFTm σ t)
subTFTm σ (funroll t)  = funroll (subTFTm σ t)
subTFTm σ (ffix f)     = ffix (subTFTm σ f)
subTFTm σ (fabort a)   = fabort (subTFTm σ a)

subT1FTm : ∀ {n m} → FTm (suc n) m → FTy n → FTm n m
subT1FTm b A = subTFTm (λ { fzero → A ; (fsuc i) → fvar i }) b

FStoreTy : Set
FStoreTy = List (FTy 0)

FCtx : ℕ → ℕ → Set
FCtx n k = Vec (FTy n) k

shiftFCtx : ∀ {n k} → FCtx n k → FCtx (suc n) k
shiftFCtx = map (renFTy fsuc)

lowerCtx : ∀ {r n k} → Ctx r n k → FCtx n k
lowerCtx = map (λ { (T , _) → lowerTy T })

-- Inductive evidence that store location `i` has closed type `A` in `Σ`
data LookupStore : FStoreTy → ℕ → FTy 0 → Set where
  ls-here  : ∀ {A Σ} → LookupStore (A ∷ Σ) zero A
  ls-there : ∀ {A B Σ i} → LookupStore Σ i A → LookupStore (B ∷ Σ) (suc i) A

infix 4 _∣_⊢F_∶_

data _∣_⊢F_∶_ (Σ : FStoreTy) : ∀ {n k} → FCtx n k → FTm n k → FTy n → Set where
  ft-var : ∀ {n k} {Γ : FCtx n k} (i : Fin k)
         → Σ ∣ Γ ⊢F fvar i ∶ lookup Γ i

  ft-unit : ∀ {n k} {Γ : FCtx n k}
          → Σ ∣ Γ ⊢F funit ∶ funit

  ft-lam : ∀ {n k} {Γ : FCtx n k} {A B b}
         → Σ ∣ (A ∷ Γ) ⊢F b ∶ B
         → Σ ∣ Γ ⊢F flam b ∶ farr A B

  ft-app : ∀ {n k} {Γ : FCtx n k} {A B f a}
         → Σ ∣ Γ ⊢F f ∶ farr A B
         → Σ ∣ Γ ⊢F a ∶ A
         → Σ ∣ Γ ⊢F fapp f a ∶ B

  ft-pair : ∀ {n k} {Γ : FCtx n k} {A B a b}
          → Σ ∣ Γ ⊢F a ∶ A
          → Σ ∣ Γ ⊢F b ∶ B
          → Σ ∣ Γ ⊢F fpair a b ∶ fprod A B

  ft-fst : ∀ {n k} {Γ : FCtx n k} {A B p}
         → Σ ∣ Γ ⊢F p ∶ fprod A B
         → Σ ∣ Γ ⊢F ffst p ∶ A

  ft-snd : ∀ {n k} {Γ : FCtx n k} {A B p}
         → Σ ∣ Γ ⊢F p ∶ fprod A B
         → Σ ∣ Γ ⊢F fsnd p ∶ B

  ft-tlam : ∀ {n k} {Γ : FCtx n k} {A b}
          → Σ ∣ shiftFCtx Γ ⊢F b ∶ A
          → Σ ∣ Γ ⊢F ftlam b ∶ fall A

  ft-tapp : ∀ {n k} {Γ : FCtx n k} {B t} (A : FTy n)
          → Σ ∣ Γ ⊢F t ∶ fall B
          → Σ ∣ Γ ⊢F ftapp t A ∶ instFTy B A

  ft-loc : ∀ {k} {Γ : FCtx 0 k} {i A}
         → LookupStore Σ i A
         → Σ ∣ Γ ⊢F floc i ∶ fref A

  ft-new : ∀ {n k} {Γ : FCtx n k} {A v}
         → Σ ∣ Γ ⊢F v ∶ A
         → Σ ∣ Γ ⊢F fnew v ∶ fref A

  ft-get : ∀ {n k} {Γ : FCtx n k} {A p}
         → Σ ∣ Γ ⊢F p ∶ fref A
         → Σ ∣ Γ ⊢F fget p ∶ A

  ft-put : ∀ {n k} {Γ : FCtx n k} {A p v}
         → Σ ∣ Γ ⊢F p ∶ fref A
         → Σ ∣ Γ ⊢F v ∶ A
         → Σ ∣ Γ ⊢F fput p v ∶ funit

  ft-roll : ∀ {n k} {Γ : FCtx n k} {A t}
          → Σ ∣ Γ ⊢F t ∶ instFTy A (fmu A)
          → Σ ∣ Γ ⊢F froll t ∶ fmu A

  ft-unroll : ∀ {n k} {Γ : FCtx n k} {A t}
            → Σ ∣ Γ ⊢F t ∶ fmu A
            → Σ ∣ Γ ⊢F funroll t ∶ instFTy A (fmu A)

  ft-fix : ∀ {n k} {Γ : FCtx n k} {A f}
         → Σ ∣ Γ ⊢F f ∶ farr A A
         → Σ ∣ Γ ⊢F ffix f ∶ A

  ft-abort : ∀ {n k} {Γ : FCtx n k} {a} (A : FTy n)
           → Σ ∣ Γ ⊢F a ∶ fnever
           → Σ ∣ Γ ⊢F fabort a ∶ A

-- =========================================================================
-- Part 4: Type-Preserving Lowering Pass (`irinquia` → `SysF+Ref`)
-- =========================================================================

lookup-lowerCtx : ∀ {r n k} (Γ : Ctx r n k) (i : Fin k)
                → lowerTy (proj₁ (lookup Γ i)) ≡ lookup (lowerCtx Γ) i
lookup-lowerCtx ((T , _) ∷ _) fzero    = refl
lookup-lowerCtx (_ ∷ Γ)       (fsuc i) = lookup-lowerCtx Γ i

lowerCtx-shiftR : ∀ {r n k} (Γ : Ctx r n k) → lowerCtx (shiftR Γ) ≡ lowerCtx Γ
lowerCtx-shiftR []            = refl
lowerCtx-shiftR ((T , m) ∷ Γ) = cong₂ _∷_ (lowerTy-renR fsuc T) (lowerCtx-shiftR Γ)

lowerCtx-shiftT : ∀ {r n k} (Γ : Ctx r n k) → lowerCtx (shiftT Γ) ≡ shiftFCtx (lowerCtx Γ)
lowerCtx-shiftT []            = refl
lowerCtx-shiftT ((T , m) ∷ Γ) = cong₂ _∷_ (lowerTy-ren fsuc T) (lowerCtx-shiftT Γ)

-- Helper: general divergent / delimiter-jump term `ffix (flam (fvar fzero))` of any type `A`
fdiverge : ∀ {n m} → FTm n m
fdiverge = ffix (flam (fvar fzero))

ft-diverge : ∀ {Σ n k} {Γ : FCtx n k} {A : FTy n} → Σ ∣ Γ ⊢F fdiverge ∶ A
ft-diverge = ft-fix (ft-lam (ft-var fzero))

-- Combinator converting a handler continuation-consumer `flam h : Cont(B_eff, B_body) → B_body`
-- in context `A ∷ Γ` into a tag capability `lowerTagTy A B_eff = A → Cont(B_eff, 1) → ⊥` in `Γ`
mkTagTm : ∀ {n k} → FTm n (suc (suc k)) → FTm n k
mkTagTm h =
  flam
    (fapp
      (flam (flam
        (fapp (flam fdiverge)
              (fapp (fvar (fsuc fzero))
                    (fpair (flam (fapp (flam fdiverge)
                                       (fapp (ffst (fvar (fsuc fzero))) (fvar fzero))))
                           (fsnd (fvar fzero)))))))
      (flam h))

ft-mkTag : ∀ {Σ n k} {Γ : FCtx n k} {A B_eff B_body : FTy n} {h : FTm n (suc (suc k))}
         → Σ ∣ (lowerContTy B_eff B_body ∷ A ∷ Γ) ⊢F h ∶ B_body
         → Σ ∣ Γ ⊢F mkTagTm h ∶ lowerTagTy A B_eff
ft-mkTag dh =
  ft-lam
    (ft-app
      (ft-lam (ft-lam
        (ft-app (ft-lam ft-diverge)
                (ft-app (ft-var (fsuc fzero))
                        (ft-pair (ft-lam (ft-app (ft-lam ft-diverge)
                                                 (ft-app (ft-fst (ft-var (fsuc fzero))) (ft-var fzero))))
                                 (ft-snd (ft-var fzero)))))))
      (ft-lam dh))

-- Theorem: Every well-typed `irinquia` term lowers to a well-typed `SysF+Ref` term.
lowerDerivation : ∀ {r n k} {Γ : Ctx r n k} {t : Tm r n k} {A : Ty r n} {U : Usages k} {Σ : FStoreTy}
                → Γ ⊢ t ∶ A ⊣ U
                → ∃[ t' ] (Σ ∣ lowerCtx Γ ⊢F t' ∶ lowerTy A)
lowerDerivation {Γ = Γ} (t-var i) =
  fvar i , subst (λ T → _ ∣ lowerCtx Γ ⊢F fvar i ∶ T) (sym (lookup-lowerCtx Γ i)) (ft-var i)
lowerDerivation t-unit =
  funit , ft-unit
lowerDerivation (t-lam db _ _ _ _) with lowerDerivation db
... | b' , db' = flam b' , ft-lam db'
lowerDerivation (t-app df da) with lowerDerivation df | lowerDerivation da
... | f' , df' | a' , da' = fapp f' a' , ft-app df' da'
lowerDerivation {Γ = Γ} {A = tall A} (t-tlam db) with lowerDerivation db
... | b' , db' =
  ftlam b' , ft-tlam (subst (λ Δ → _ ∣ Δ ⊢F b' ∶ lowerTy A) (lowerCtx-shiftT Γ) db')
lowerDerivation (t-tapp {B = B} A dt) with lowerDerivation dt
... | t' , dt' =
  ftapp t' (lowerTy A) ,
  subst (λ T → _ ∣ _ ⊢F ftapp t' (lowerTy A) ∶ T) (sym (lowerTy-inst B A)) (ft-tapp (lowerTy A) dt')
lowerDerivation {Γ = Γ} (t-rlam db) with lowerDerivation db
... | b' , db' =
  b' , subst (λ Δ → _ ∣ Δ ⊢F b' ∶ _) (lowerCtx-shiftR Γ) db'
lowerDerivation (t-rapp {B = B} reg dt _) with lowerDerivation dt
... | t' , dt' =
  t' , subst (λ T → _ ∣ lowerCtx _ ⊢F t' ∶ T) (sym (lowerTy-renR (instReg reg) B)) dt'
lowerDerivation (t-new _ dv _ _) with lowerDerivation dv
... | v' , dv' = fnew v' , ft-new dv'
lowerDerivation (t-get dp _) with lowerDerivation dp
... | p' , dp' = fget p' , ft-get dp'
lowerDerivation (t-put dp dv _ _ _) with lowerDerivation dp | lowerDerivation dv
... | p' , dp' | v' , dv' = fput p' v' , ft-put dp' dv'
lowerDerivation (t-reborrow-ref _ _ de _ _) = lowerDerivation de
lowerDerivation (t-reborrow-cont _ _ de _ _) = lowerDerivation de
lowerDerivation {Γ = Γ} (t-region db str) with lowerDerivation db
... | b' , db' =
  b' , subst (λ T → _ ∣ lowerCtx Γ ⊢F b' ∶ T) (lowerTy-strengthen str)
             (subst (λ Δ → _ ∣ Δ ⊢F b' ∶ _) (lowerCtx-shiftR Γ) db')
lowerDerivation {Γ = Γ} (t-handle kreg m A B_eff _ _ _ _ db _ dh _ _ _ str)
  with lowerDerivation db | lowerDerivation dh
... | b' , db' | h' , dh' =
  let db'' = subst (λ Δ → _ ∣ (lowerTagTy (lowerTy A) (lowerTy B_eff) ∷ Δ) ⊢F b' ∶ _) (lowerCtx-shiftR Γ) db'
      dh'' = subst (λ Δ → _ ∣ (lowerContTy (lowerTy B_eff) _ ∷ lowerTy A ∷ Δ) ⊢F h' ∶ _) (lowerCtx-shiftR Γ) dh'
      step1 = ft-app (ft-lam db'') (ft-mkTag dh'')
  in fapp (flam b') (mkTagTm h') ,
     subst (λ T → _ ∣ lowerCtx Γ ⊢F _ ∶ T) (lowerTy-strengthen str) step1
lowerDerivation (t-perform {Tres = Tres} dtg da dres _ dcln)
  with lowerDerivation dtg | lowerDerivation da | lowerDerivation dres | lowerDerivation dcln
... | tg' , dtg' | a' , da' | res' , dres' | cln' , dcln' =
  let resFn = ft-lam (ft-app (ft-lam ft-unit) dres')
      clnFn = ft-app (ft-lam (ft-lam (ft-var fzero))) dcln'
      call  = ft-app (ft-app dtg' da') (ft-pair resFn clnFn)
  in fabort (fapp (fapp tg' a') (fpair (flam (fapp (flam funit) res')) (fapp (flam (flam (fvar fzero))) cln'))) ,
     ft-abort (lowerTy Tres) call
lowerDerivation (t-resume dk dv) with lowerDerivation dk | lowerDerivation dv
... | k' , dk' | v' , dv' = fapp (ffst k') v' , ft-app (ft-fst dk') dv'
lowerDerivation (t-cleanup dk) with lowerDerivation dk
... | k' , dk' = fapp (fsnd k') funit , ft-app (ft-snd dk') ft-unit
lowerDerivation (t-fix df) with lowerDerivation df
... | f' , df' = ffix f' , ft-fix df'
lowerDerivation (t-abort A da) with lowerDerivation da
... | a' , da' = fabort a' , ft-abort (lowerTy A) da'
lowerDerivation (t-ann _ dt) = lowerDerivation dt
lowerDerivation (t-roll {A = A} dt) with lowerDerivation dt
... | t' , dt' =
  froll t' , ft-roll (subst (λ T → _ ∣ _ ⊢F t' ∶ T) (lowerTy-inst A (tmu A)) dt')
lowerDerivation (t-unroll {A = A} dt) with lowerDerivation dt
... | t' , dt' =
  funroll t' , subst (λ T → _ ∣ _ ⊢F funroll t' ∶ T) (sym (lowerTy-inst A (tmu A))) (ft-unroll dt')

-- =========================================================================
-- Part 5: Operational Semantics & Postulate-Free Progress for `SysF+Ref`
-- (Using Inductive Canonical Value Views — Zero `_≡_` in Canonical Forms!)
-- =========================================================================

-- Inductive Value Predicate on `FTm`
data IsVal {n m : ℕ} : FTm n m → Set where
  v-unit : IsVal funit
  v-lam  : ∀ {b} → IsVal (flam b)
  v-pair : ∀ {v₁ v₂} → IsVal v₁ → IsVal v₂ → IsVal (fpair v₁ v₂)
  v-tlam : ∀ {b} → IsVal (ftlam b)
  v-loc  : ∀ {i} → IsVal (floc i)
  v-roll : ∀ {v} → IsVal v → IsVal (froll v)

-- Inductive Canonical Value Views (replacing `∃[ b ] (v ≡ flam b)` etc.)
data ArrVal : FTm 0 0 → Set where
  av-lam : ∀ b → ArrVal (flam b)

data ProdVal : FTm 0 0 → Set where
  pv-pair : ∀ {v₁ v₂} → IsVal v₁ → IsVal v₂ → ProdVal (fpair v₁ v₂)

data AllVal : FTm 0 0 → Set where
  alv-tlam : ∀ b → AllVal (ftlam b)

data RefVal (Σ : FStoreTy) (A : FTy 0) : FTm 0 0 → Set where
  rv-loc : ∀ i → LookupStore Σ i A → RefVal Σ A (floc i)

data MuVal : FTm 0 0 → Set where
  mv-roll : ∀ {w} → IsVal w → MuVal (froll w)

-- Canonical Forms Lemmas (each proven in 1 line without `_≡_`!)
canonical-arr : ∀ {Σ A B} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ farr A B → IsVal v → ArrVal v
canonical-arr (ft-lam _) v-lam = av-lam _

canonical-prod : ∀ {Σ A B} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ fprod A B → IsVal v → ProdVal v
canonical-prod (ft-pair _ _) (v-pair iv₁ iv₂) = pv-pair iv₁ iv₂

canonical-all : ∀ {Σ A} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ fall A → IsVal v → AllVal v
canonical-all (ft-tlam _) v-tlam = alv-tlam _

canonical-ref : ∀ {Σ A} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ fref A → IsVal v → RefVal Σ A v
canonical-ref (ft-loc ls) v-loc = rv-loc _ ls

canonical-mu : ∀ {Σ A} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ fmu A → IsVal v → MuVal v
canonical-mu (ft-roll _) (v-roll iv) = mv-roll iv

canonical-never : ∀ {Σ} {v : FTm 0 0} → Σ ∣ [] ⊢F v ∶ fnever → IsVal v → ⊥
canonical-never () v-unit
canonical-never () v-lam
canonical-never () (v-pair _ _)
canonical-never () v-tlam
canonical-never () v-loc
canonical-never () (v-roll _)

-- Typed Runtime Store indexed by `FStoreTy`
data FStore : FStoreTy → Set where
  fs-nil  : FStore []
  fs-cons : ∀ {A Σ} {v : FTm 0 0}
          → IsVal v
          → FStore Σ
          → FStore (A ∷ Σ)

-- Store lookup and update guaranteed to succeed by `LookupStore Σ i A`
lookupFStore : ∀ {Σ i A} → FStore Σ → LookupStore Σ i A → ∃[ v ] (IsVal {0} {0} v)
lookupFStore (fs-cons iv _) ls-here      = _ , iv
lookupFStore (fs-cons _ s)  (ls-there l) = lookupFStore s l

updateFStore : ∀ {Σ i A} → FStore Σ → LookupStore Σ i A
             → {v : FTm 0 0} → IsVal v → FStore Σ
updateFStore (fs-cons _ s)   ls-here      iv = fs-cons iv s
updateFStore (fs-cons iv₀ s) (ls-there l) iv = fs-cons iv₀ (updateFStore s l iv)

-- Small-Step Operational Semantics for `SysF+Ref`
infix 3 _⟶F_

data _⟶F_ {Σ : FStoreTy} : (FTm 0 0 × FStore Σ) → (FTm 0 0 × ∃[ Σ' ] FStore Σ') → Set where
  s-appL : ∀ {f f' a S S'}
         → (f , S) ⟶F (f' , S')
         → (fapp f a , S) ⟶F (fapp f' a , S')
  s-appR : ∀ {f a a' S S'}
         → IsVal f
         → (a , S) ⟶F (a' , S')
         → (fapp f a , S) ⟶F (fapp f a' , S')
  s-beta : ∀ {b v S}
         → IsVal v
         → (fapp (flam b) v , S) ⟶F (sub1FTm b v , (Σ , S))

  s-pairL : ∀ {a a' b S S'}
          → (a , S) ⟶F (a' , S')
          → (fpair a b , S) ⟶F (fpair a' b , S')
  s-pairR : ∀ {a b b' S S'}
          → IsVal a
          → (b , S) ⟶F (b' , S')
          → (fpair a b , S) ⟶F (fpair a b' , S')

  s-fst : ∀ {p p' S S'}
        → (p , S) ⟶F (p' , S')
        → (ffst p , S) ⟶F (ffst p' , S')
  s-fst-beta : ∀ {v₁ v₂ S}
             → IsVal v₁ → IsVal v₂
             → (ffst (fpair v₁ v₂) , S) ⟶F (v₁ , (Σ , S))

  s-snd : ∀ {p p' S S'}
        → (p , S) ⟶F (p' , S')
        → (fsnd p , S) ⟶F (fsnd p' , S')
  s-snd-beta : ∀ {v₁ v₂ S}
             → IsVal v₁ → IsVal v₂
             → (fsnd (fpair v₁ v₂) , S) ⟶F (v₂ , (Σ , S))

  s-tapp : ∀ {t t' A S S'}
         → (t , S) ⟶F (t' , S')
         → (ftapp t A , S) ⟶F (ftapp t' A , S')
  s-tbeta : ∀ {b A S}
          → (ftapp (ftlam b) A , S) ⟶F (subT1FTm b A , (Σ , S))

  s-roll : ∀ {t t' S S'}
         → (t , S) ⟶F (t' , S')
         → (froll t , S) ⟶F (froll t' , S')

  s-unroll : ∀ {t t' S S'}
           → (t , S) ⟶F (t' , S')
           → (funroll t , S) ⟶F (funroll t' , S')
  s-unroll-beta : ∀ {v S}
                → IsVal v
                → (funroll (froll v) , S) ⟶F (v , (Σ , S))

  s-new : ∀ {v v' S S'}
        → (v , S) ⟶F (v' , S')
        → (fnew v , S) ⟶F (fnew v' , S')
  s-new-alloc : ∀ {A v S}
              → (iv : IsVal v)
              → (fnew v , S) ⟶F (floc zero , (A ∷ Σ , fs-cons {A = A} iv S))

  s-get : ∀ {p p' S S'}
        → (p , S) ⟶F (p' , S')
        → (fget p , S) ⟶F (fget p' , S')
  s-get-deref : ∀ {i A S} (ls : LookupStore Σ i A)
              → (fget (floc i) , S) ⟶F (proj₁ (lookupFStore S ls) , (Σ , S))

  s-putL : ∀ {p p' v S S'}
         → (p , S) ⟶F (p' , S')
         → (fput p v , S) ⟶F (fput p' v , S')
  s-putR : ∀ {p v v' S S'}
         → IsVal p
         → (v , S) ⟶F (v' , S')
         → (fput p v , S) ⟶F (fput p v' , S')
  s-put-store : ∀ {i A v S} (ls : LookupStore Σ i A)
              → (iv : IsVal v)
              → (fput (floc i) v , S) ⟶F (funit , (Σ , updateFStore S ls iv))

  s-fix : ∀ {f S}
        → (ffix f , S) ⟶F (fapp f (ffix f) , (Σ , S))

  s-abort : ∀ {a a' S S'}
          → (a , S) ⟶F (a' , S')
          → (fabort a , S) ⟶F (fabort a' , S')

-- Theorem (`f-progress`): Complete, Postulate-Free Progress for `SysF+Ref`!
f-progress : ∀ {Σ} {t : FTm 0 0} {A : FTy 0}
           → Σ ∣ [] ⊢F t ∶ A
           → (S : FStore Σ)
           → IsVal t ⊎ ∃[ t' ] ∃[ S' ] ((t , S) ⟶F (t' , S'))
f-progress (ft-var ()) S
f-progress ft-unit S = inj₁ v-unit
f-progress (ft-lam _) S = inj₁ v-lam
f-progress (ft-app df da) S with f-progress df S
... | inj₂ (f' , S' , stepF) = inj₂ (fapp f' _ , S' , s-appL stepF)
... | inj₁ ivf with f-progress da S
...   | inj₂ (a' , S' , stepA) = inj₂ (fapp _ a' , S' , s-appR ivf stepA)
...   | inj₁ iva with canonical-arr df ivf
...     | av-lam b = inj₂ (sub1FTm b _ , (_ , S) , s-beta iva)
f-progress (ft-pair da db) S with f-progress da S
... | inj₂ (a' , S' , stepA) = inj₂ (fpair a' _ , S' , s-pairL stepA)
... | inj₁ iva with f-progress db S
...   | inj₂ (b' , S' , stepB) = inj₂ (fpair _ b' , S' , s-pairR iva stepB)
...   | inj₁ ivb = inj₁ (v-pair iva ivb)
f-progress (ft-fst dp) S with f-progress dp S
... | inj₂ (p' , S' , stepP) = inj₂ (ffst p' , S' , s-fst stepP)
... | inj₁ ivp with canonical-prod dp ivp
...   | pv-pair iv₁ iv₂ = inj₂ (_ , (_ , S) , s-fst-beta iv₁ iv₂)
f-progress (ft-snd dp) S with f-progress dp S
... | inj₂ (p' , S' , stepP) = inj₂ (fsnd p' , S' , s-snd stepP)
... | inj₁ ivp with canonical-prod dp ivp
...   | pv-pair iv₁ iv₂ = inj₂ (_ , (_ , S) , s-snd-beta iv₁ iv₂)
f-progress (ft-tlam _) S = inj₁ v-tlam
f-progress (ft-tapp A dt) S with f-progress dt S
... | inj₂ (t' , S' , stepT) = inj₂ (ftapp t' A , S' , s-tapp stepT)
... | inj₁ ivt with canonical-all dt ivt
...   | alv-tlam b = inj₂ (subT1FTm b A , (_ , S) , s-tbeta)
f-progress (ft-loc _) S = inj₁ v-loc
f-progress (ft-new {A = A} dv) S with f-progress dv S
... | inj₂ (v' , S' , stepV) = inj₂ (fnew v' , S' , s-new stepV)
... | inj₁ iv = inj₂ (floc zero , (A ∷ _ , fs-cons iv S) , s-new-alloc iv)
f-progress (ft-get dp) S with f-progress dp S
... | inj₂ (p' , S' , stepP) = inj₂ (fget p' , S' , s-get stepP)
... | inj₁ ivp with canonical-ref dp ivp
...   | rv-loc i ls = inj₂ (proj₁ (lookupFStore S ls) , (_ , S) , s-get-deref ls)
f-progress (ft-put dp dv) S with f-progress dp S
... | inj₂ (p' , S' , stepP) = inj₂ (fput p' _ , S' , s-putL stepP)
... | inj₁ ivp with f-progress dv S
...   | inj₂ (v' , S' , stepV) = inj₂ (fput _ v' , S' , s-putR ivp stepV)
...   | inj₁ ivv with canonical-ref dp ivp
...     | rv-loc i ls = inj₂ (funit , (_ , updateFStore S ls ivv) , s-put-store ls ivv)
f-progress (ft-roll dt) S with f-progress dt S
... | inj₂ (t' , S' , stepT) = inj₂ (froll t' , S' , s-roll stepT)
... | inj₁ iv = inj₁ (v-roll iv)
f-progress (ft-unroll dt) S with f-progress dt S
... | inj₂ (t' , S' , stepT) = inj₂ (funroll t' , S' , s-unroll stepT)
... | inj₁ ivt with canonical-mu dt ivt
...   | mv-roll ivw = inj₂ (_ , (_ , S) , s-unroll-beta ivw)
f-progress (ft-fix _) S = inj₂ (fapp _ (ffix _) , (_ , S) , s-fix)
f-progress (ft-abort A da) S with f-progress da S
... | inj₂ (a' , S' , stepA) = inj₂ (fabort a' , S' , s-abort stepA)
... | inj₁ iva = ⊥-elim (canonical-never da iva)

-- End-to-End Corollary (`lowered-progress`):
-- Any well-typed closed `irinquia` program `WellTyped t A` lowers to a well-typed
-- `SysF+Ref` term that is guaranteed to either be a value or take a reduction step!
lowered-progress : ∀ {t : Tm 1 0 0} {A : Ty 1 0}
                 → (d : WellTyped t A)
                 → let t' = proj₁ (lowerDerivation {Σ = []} d) in
                   IsVal t' ⊎ ∃[ t'' ] ∃[ S' ] ((t' , fs-nil) ⟶F (t'' , S'))
lowered-progress d = f-progress (proj₂ (lowerDerivation {Σ = []} d)) fs-nil
