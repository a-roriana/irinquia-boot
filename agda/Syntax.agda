module Syntax where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; suc)
open import Modality public

data Ty (r n : ℕ) : Set where
  tvar   : Fin n → Ty r n
  tunit  : Ty r n
  tnever : Ty r n
  tarr   : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Region-scoped function with usage modality
  tall   : Ty r (suc n) → Ty r n
  tref   : Fin r → Mod → Ty r n → Ty r n                -- Reference tied to region r with aliasing modality
  tmu    : Ty r (suc n) → Ty r n
  ttag   : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Handler prompt/tag (arg → ret)
  tcont  : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Continuation with dynamic obligation modality
  trall  : Fin r → Ty (suc r) n → Ty r n                -- Bounded region quantification: ∀ (ρ ≤F bound). A

liftf : ∀ {m m'} → (Fin m → Fin m') → Fin (suc m) → Fin (suc m')
liftf ρ fzero = fzero
liftf ρ (fsuc i) = fsuc (ρ i)

-- Region renaming on types
renTyR : ∀ {r r' n} → (Fin r → Fin r') → Ty r n → Ty r' n
renTyR ρ (tvar i) = tvar i
renTyR ρ tunit = tunit
renTyR ρ tnever = tnever
renTyR ρ (tarr reg m A B) = tarr (ρ reg) m (renTyR ρ A) (renTyR ρ B)
renTyR ρ (tall A) = tall (renTyR ρ A)
renTyR ρ (tref reg m A) = tref (ρ reg) m (renTyR ρ A)
renTyR ρ (tmu A) = tmu (renTyR ρ A)
renTyR ρ (ttag reg m A B) = ttag (ρ reg) m (renTyR ρ A) (renTyR ρ B)
renTyR ρ (tcont reg m A B) = tcont (ρ reg) m (renTyR ρ A) (renTyR ρ B)
renTyR ρ (trall bound A) = trall (ρ bound) (renTyR (liftf ρ) A)

-- Type variable renaming on types
renTy : ∀ {r n n'} → (Fin n → Fin n') → Ty r n → Ty r n'
renTy ρ (tvar i) = tvar (ρ i)
renTy ρ tunit = tunit
renTy ρ tnever = tnever
renTy ρ (tarr reg m A B) = tarr reg m (renTy ρ A) (renTy ρ B)
renTy ρ (tall A) = tall (renTy (liftf ρ) A)
renTy ρ (tref reg m A) = tref reg m (renTy ρ A)
renTy ρ (tmu A) = tmu (renTy (liftf ρ) A)
renTy ρ (ttag reg m A B) = ttag reg m (renTy ρ A) (renTy ρ B)
renTy ρ (tcont reg m A B) = tcont reg m (renTy ρ A) (renTy ρ B)
renTy ρ (trall bound A) = trall bound (renTy ρ A)

liftT : ∀ {r n n'} → (Fin n → Ty r n') → Fin (suc n) → Ty r (suc n')
liftT σ fzero = tvar fzero
liftT σ (fsuc i) = renTy fsuc (σ i)

liftTR : ∀ {r n n'} → (Fin n → Ty r n') → Fin n → Ty (suc r) n'
liftTR σ i = renTyR fsuc (σ i)

subTy : ∀ {r n n'} → (Fin n → Ty r n') → Ty r n → Ty r n'
subTy σ (tvar i) = σ i
subTy σ tunit = tunit
subTy σ tnever = tnever
subTy σ (tarr reg m A B) = tarr reg m (subTy σ A) (subTy σ B)
subTy σ (tall A) = tall (subTy (liftT σ) A)
subTy σ (tref reg m A) = tref reg m (subTy σ A)
subTy σ (tmu A) = tmu (subTy (liftT σ) A)
subTy σ (ttag reg m A B) = ttag reg m (subTy σ A) (subTy σ B)
subTy σ (tcont reg m A B) = tcont reg m (subTy σ A) (subTy σ B)
subTy σ (trall bound A) = trall bound (subTy (liftTR σ) A)

inst : ∀ {r n} → Ty r (suc n) → Ty r n → Ty r n
inst B A = subTy (λ { fzero → A ; (fsuc i) → tvar i }) B

instReg : ∀ {r} → Fin r → Fin (suc r) → Fin r
instReg reg fzero = reg
instReg reg (fsuc i) = i

instR : ∀ {r n} → Ty (suc r) n → Fin r → Ty r n
instR A reg = renTyR (instReg reg) A

-- Intrinsic modality of concrete types (lang.typ: concrete types have intrinsic modalities)
tyMod : ∀ {r n} → Ty r n → Mod
tyMod (tvar _) = Any
tyMod tunit = Any
tyMod tnever = Any
tyMod (tarr _ m _ _) = m
tyMod (tall _) = Any
tyMod (tref _ m _) = m
tyMod (tmu _) = Any
tyMod (ttag _ m _ _) = m
tyMod (tcont _ m _ _) = m
tyMod (trall _ _) = Any

regId : ∀ {r} → Fin r → ℕ
regId {suc k} fzero = k
regId {suc k} (fsuc i) = regId i

-- Inductive region ordering: i ≤F j means region j outlives (≥) region i
data _≤F_ : ∀ {r} → Fin r → Fin r → Set where
  fzero≤ : ∀ {r} {j : Fin (suc r)} → fzero ≤F j
  fsuc≤  : ∀ {r} {i j : Fin r} → i ≤F j → fsuc i ≤F fsuc j

≤F-refl : ∀ {r} {i : Fin r} → i ≤F i
≤F-refl {i = fzero} = fzero≤
≤F-refl {i = fsuc i} = fsuc≤ ≤F-refl

≤F-trans : ∀ {r} {i j k : Fin r} → i ≤F j → j ≤F k → i ≤F k
≤F-trans fzero≤ _ = fzero≤
≤F-trans (fsuc≤ p1) (fsuc≤ p2) = fsuc≤ (≤F-trans p1 p2)

topReg : ∀ {r} → Fin (suc r)
topReg {Data.Nat.zero} = fzero
topReg {suc r} = fsuc topReg

topRegion-outlives : ∀ {r} (i : Fin (suc r)) → i ≤F topReg
topRegion-outlives fzero = fzero≤
topRegion-outlives {suc r} (fsuc i) = fsuc≤ (topRegion-outlives i)

-- Inductive region outlives predicate on types: all region references outlive (≥) reg
data WfAt {r : ℕ} (reg : Fin r) : ∀ {n} → Ty r n → Set where
  wf-var   : ∀ {n} {i : Fin n} → WfAt reg (tvar i)
  wf-unit  : ∀ {n} → WfAt reg {n} tunit
  wf-never : ∀ {n} → WfAt reg {n} tnever
  wf-arr   : ∀ {n} {reg' m} {A B : Ty r n} → reg ≤F reg' → WfAt reg A → WfAt reg B → WfAt reg (tarr reg' m A B)
  wf-all   : ∀ {n} {A : Ty r (suc n)} → WfAt reg A → WfAt reg (tall A)
  wf-ref   : ∀ {n} {reg' m} {A : Ty r n} → reg ≤F reg' → WfAt reg A → WfAt reg (tref reg' m A)
  wf-mu    : ∀ {n} {A : Ty r (suc n)} → WfAt reg A → WfAt reg (tmu A)
  wf-tag   : ∀ {n} {reg' m} {A B : Ty r n} → reg ≤F reg' → WfAt reg A → WfAt reg B → WfAt reg (ttag reg' m A B)
  wf-cont  : ∀ {n} {reg' m} {A B : Ty r n} → reg ≤F reg' → WfAt reg A → WfAt reg B → WfAt reg (tcont reg' m A B)
  wf-rall  : ∀ {n} {bound : Fin r} {A : Ty (suc r) n} → reg ≤F bound → WfAt reg (trall bound A)

-- Every type is unconditionally well-formed at the innermost region fzero
wfAt-fzero : ∀ {r n} (A : Ty (suc r) n) → WfAt fzero A
wfAt-fzero (tvar _) = wf-var
wfAt-fzero tunit = wf-unit
wfAt-fzero tnever = wf-never
wfAt-fzero (tarr _ _ A B) = wf-arr fzero≤ (wfAt-fzero A) (wfAt-fzero B)
wfAt-fzero (tall A) = wf-all (wfAt-fzero A)
wfAt-fzero (tref _ _ A) = wf-ref fzero≤ (wfAt-fzero A)
wfAt-fzero (tmu A) = wf-mu (wfAt-fzero A)
wfAt-fzero (ttag _ _ A B) = wf-tag fzero≤ (wfAt-fzero A) (wfAt-fzero B)
wfAt-fzero (tcont _ _ A B) = wf-cont fzero≤ (wfAt-fzero A) (wfAt-fzero B)
wfAt-fzero (trall bound A) = wf-rall fzero≤

-- Inductive region-strengthening relation: witnesses that a type in scope `suc r`
-- contains no references to `fzero` and lowers cleanly to scope `r`.
data StrengthenTy : ∀ {r n} → Ty (suc r) n → Ty r n → Set where
  str-var   : ∀ {r n} {i : Fin n} → StrengthenTy {r} {n} (tvar i) (tvar i)
  str-unit  : ∀ {r n} → StrengthenTy {r} {n} tunit tunit
  str-never : ∀ {r n} → StrengthenTy {r} {n} tnever tnever
  str-arr   : ∀ {r n reg m} {A : Ty (suc r) n} {A' : Ty r n} {B : Ty (suc r) n} {B' : Ty r n}
            → StrengthenTy A A' → StrengthenTy B B'
            → StrengthenTy (tarr (fsuc reg) m A B) (tarr reg m A' B')
  str-all   : ∀ {r n} {A : Ty (suc r) (suc n)} {A' : Ty r (suc n)}
            → StrengthenTy A A' → StrengthenTy (tall A) (tall A')
  str-ref   : ∀ {r n reg m} {A : Ty (suc r) n} {A' : Ty r n}
            → StrengthenTy A A' → StrengthenTy (tref (fsuc reg) m A) (tref reg m A')
  str-mu    : ∀ {r n} {A : Ty (suc r) (suc n)} {A' : Ty r (suc n)}
            → StrengthenTy A A' → StrengthenTy (tmu A) (tmu A')
  str-tag   : ∀ {r n reg m} {A : Ty (suc r) n} {A' : Ty r n} {B : Ty (suc r) n} {B' : Ty r n}
            → StrengthenTy A A' → StrengthenTy B B'
            → StrengthenTy (ttag (fsuc reg) m A B) (ttag reg m A' B')
  str-cont  : ∀ {r n reg m} {A : Ty (suc r) n} {A' : Ty r n} {B : Ty (suc r) n} {B' : Ty r n}
            → StrengthenTy A A' → StrengthenTy B B'
            → StrengthenTy (tcont (fsuc reg) m A B) (tcont reg m A' B')

data Tm (r n m : ℕ) : Set where
  var     : Fin m → Tm r n m
  unit    : Tm r n m
  lam     : Tm r n (suc m) → Tm r n m
  app     : Tm r n m → Tm r n m → Tm r n m
  tlam    : Tm r (suc n) m → Tm r n m
  tapp    : Tm r n m → Ty r n → Tm r n m
  rlam    : Fin r → Tm (suc r) n m → Tm r n m
  rapp    : Tm r n m → Fin r → Tm r n m
  -- Region-scoped memory references:
  loc     : Fin r → ℕ → Tm r n m
  new     : Fin r → Tm r n m → Tm r n m
  get     : Tm r n m → Tm r n m
  put     : Tm r n m → Tm r n m → Tm r n m
  -- Explicit lifetime narrowing and modality freezing (reborrowing):
  reborrow : Fin r → Mod → Tm r n m → Tm r n m
  -- Lexical Region Scope:
  region  : Tm (suc r) n m → Tm r n m
  -- Delimited Effect Handlers & Symmetric Continuations:
  handle  : Fin (suc r) → Mod → Ty (suc r) n → Ty (suc r) n → Tm (suc r) n (suc m) → Tm (suc r) n (suc (suc m)) → Tm r n m
  perform : Tm r n m → Tm r n m → Tm r n (suc m) → Tm r n m → Tm r n m
  -- Continuation Multi-Method Invocations:
  resume  : Tm r n m → Tm r n m → Tm r n m
  cleanup : Tm r n m → Tm r n m
  -- Standard extensions:
  fix     : Tm r n m → Tm r n m
  abort   : Tm r n m → Tm r n m
  ann     : Tm r n m → Ty r n → Tm r n m
  roll    : Tm r n m → Tm r n m
  unroll  : Tm r n m → Tm r n m

idf : ∀ {m} → Fin m → Fin m
idf i = i

renR : ∀ {r r' n m} → (Fin r → Fin r') → Tm r n m → Tm r' n m
renR ρ (var i) = var i
renR ρ unit = unit
renR ρ (lam b) = lam (renR ρ b)
renR ρ (app f a) = app (renR ρ f) (renR ρ a)
renR ρ (tlam b) = tlam (renR ρ b)
renR ρ (tapp t A) = tapp (renR ρ t) (renTyR ρ A)
renR ρ (rlam bound b) = rlam (ρ bound) (renR (liftf ρ) b)
renR ρ (rapp t reg) = rapp (renR ρ t) (ρ reg)
renR ρ (loc reg i) = loc (ρ reg) i
renR ρ (new reg v) = new (ρ reg) (renR ρ v)
renR ρ (get p) = get (renR ρ p)
renR ρ (put p v) = put (renR ρ p) (renR ρ v)
renR ρ (reborrow reg m e) = reborrow (ρ reg) m (renR ρ e)
renR ρ (region b) = region (renR (liftf ρ) b)
renR ρ (handle kreg m A B b h) = handle (liftf ρ kreg) m (renTyR (liftf ρ) A) (renTyR (liftf ρ) B) (renR (liftf ρ) b) (renR (liftf ρ) h)
renR ρ (perform tg a res cln) = perform (renR ρ tg) (renR ρ a) (renR ρ res) (renR ρ cln)
renR ρ (resume k v) = resume (renR ρ k) (renR ρ v)
renR ρ (cleanup k) = cleanup (renR ρ k)
renR ρ (fix f) = fix (renR ρ f)
renR ρ (abort a) = abort (renR ρ a)
renR ρ (ann t A) = ann (renR ρ t) (renTyR ρ A)
renR ρ (roll t) = roll (renR ρ t)
renR ρ (unroll t) = unroll (renR ρ t)

ren : ∀ {r n n' m m'} → (Fin n → Fin n') → (Fin m → Fin m') → Tm r n m → Tm r n' m'
ren ρ σ (var i) = var (σ i)
ren ρ σ unit = unit
ren ρ σ (lam b) = lam (ren ρ (liftf σ) b)
ren ρ σ (app f a) = app (ren ρ σ f) (ren ρ σ a)
ren ρ σ (tlam b) = tlam (ren (liftf ρ) σ b)
ren ρ σ (tapp t A) = tapp (ren ρ σ t) (renTy ρ A)
ren ρ σ (rlam bound b) = rlam bound (ren ρ σ b)
ren ρ σ (rapp t reg) = rapp (ren ρ σ t) reg
ren ρ σ (loc reg i) = loc reg i
ren ρ σ (new reg v) = new reg (ren ρ σ v)
ren ρ σ (get p) = get (ren ρ σ p)
ren ρ σ (put p v) = put (ren ρ σ p) (ren ρ σ v)
ren ρ σ (reborrow reg m e) = reborrow reg m (ren ρ σ e)
ren ρ σ (region b) = region (ren ρ σ b)
ren ρ σ (handle kreg m A B b h) = handle kreg m (renTy ρ A) (renTy ρ B) (ren ρ (liftf σ) b) (ren ρ (liftf (liftf σ)) h)
ren ρ σ (perform tg a res cln) = perform (ren ρ σ tg) (ren ρ σ a) (ren ρ (liftf σ) res) (ren ρ σ cln)
ren ρ σ (resume k v) = resume (ren ρ σ k) (ren ρ σ v)
ren ρ σ (cleanup k) = cleanup (ren ρ σ k)
ren ρ σ (fix f) = fix (ren ρ σ f)
ren ρ σ (abort a) = abort (ren ρ σ a)
ren ρ σ (ann t A) = ann (ren ρ σ t) (renTy ρ A)
ren ρ σ (roll t) = roll (ren ρ σ t)
ren ρ σ (unroll t) = unroll (ren ρ σ t)

liftTm : ∀ {r n m m'} → (Fin m → Tm r n m') → Fin (suc m) → Tm r n (suc m')
liftTm σ fzero = var fzero
liftTm σ (fsuc i) = ren idf fsuc (σ i)

subst : ∀ {r n m m'} → (Fin m → Tm r n m') → Tm r n m → Tm r n m'
subst σ (var i) = σ i
subst σ unit = unit
subst σ (lam b) = lam (subst (liftTm σ) b)
subst σ (app f a) = app (subst σ f) (subst σ a)
subst σ (tlam b) = tlam (subst (λ i → ren fsuc idf (σ i)) b)
subst σ (tapp t A) = tapp (subst σ t) A
subst σ (rlam bound b) = rlam bound (subst (λ i → renR fsuc (σ i)) b)
subst σ (rapp t reg) = rapp (subst σ t) reg
subst σ (loc reg i) = loc reg i
subst σ (new reg v) = new reg (subst σ v)
subst σ (get p) = get (subst σ p)
subst σ (put p v) = put (subst σ p) (subst σ v)
subst σ (reborrow reg m e) = reborrow reg m (subst σ e)
subst σ (region b) = region (subst (λ i → renR fsuc (σ i)) b)
subst σ (handle kreg m A B b h) = handle kreg m A B (subst (liftTm (λ i → renR fsuc (σ i))) b) (subst (liftTm (liftTm (λ i → renR fsuc (σ i)))) h)
subst σ (perform tg a res cln) = perform (subst σ tg) (subst σ a) (subst (liftTm σ) res) (subst σ cln)
subst σ (resume k v) = resume (subst σ k) (subst σ v)
subst σ (cleanup k) = cleanup (subst σ k)
subst σ (fix f) = fix (subst σ f)
subst σ (abort a) = abort (subst σ a)
subst σ (ann t A) = ann (subst σ t) A
subst σ (roll t) = roll (subst σ t)
subst σ (unroll t) = unroll (subst σ t)

sub1 : ∀ {r n m} → Tm r n (suc m) → Tm r n m → Tm r n m
sub1 b v = subst (λ { fzero → v ; (fsuc i) → var i }) b
