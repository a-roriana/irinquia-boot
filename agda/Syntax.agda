module Syntax where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; suc; _≡ᵇ_; _≤ᵇ_)
open import Modality public

data Ty (r n : ℕ) : Set where
  tvar   : Fin n → Ty r n
  tunit  : Ty r n
  tnever : Ty r n
  tarr   : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Region-scoped function with usage modality
  tall   : Ty r (suc n) → Ty r n
  tref   : Fin r → Ty r n → Ty r n                      -- Reference tied to region r
  tmu    : Ty r (suc n) → Ty r n
  ttag   : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Handler prompt/tag (arg → ret)
  tcont  : Fin r → Mod → Ty r n → Ty r n → Ty r n       -- Continuation with dynamic obligation modality, resume arg → ret, and cleanup method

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
renTyR ρ (tref reg A) = tref (ρ reg) (renTyR ρ A)
renTyR ρ (tmu A) = tmu (renTyR ρ A)
renTyR ρ (ttag reg m A B) = ttag (ρ reg) m (renTyR ρ A) (renTyR ρ B)
renTyR ρ (tcont reg m A B) = tcont (ρ reg) m (renTyR ρ A) (renTyR ρ B)

-- Type variable renaming on types
renTy : ∀ {r n n'} → (Fin n → Fin n') → Ty r n → Ty r n'
renTy ρ (tvar i) = tvar (ρ i)
renTy ρ tunit = tunit
renTy ρ tnever = tnever
renTy ρ (tarr reg m A B) = tarr reg m (renTy ρ A) (renTy ρ B)
renTy ρ (tall A) = tall (renTy (liftf ρ) A)
renTy ρ (tref reg A) = tref reg (renTy ρ A)
renTy ρ (tmu A) = tmu (renTy (liftf ρ) A)
renTy ρ (ttag reg m A B) = ttag reg m (renTy ρ A) (renTy ρ B)
renTy ρ (tcont reg m A B) = tcont reg m (renTy ρ A) (renTy ρ B)

liftT : ∀ {r n n'} → (Fin n → Ty r n') → Fin (suc n) → Ty r (suc n')
liftT σ fzero = tvar fzero
liftT σ (fsuc i) = renTy fsuc (σ i)

subTy : ∀ {r n n'} → (Fin n → Ty r n') → Ty r n → Ty r n'
subTy σ (tvar i) = σ i
subTy σ tunit = tunit
subTy σ tnever = tnever
subTy σ (tarr reg m A B) = tarr reg m (subTy σ A) (subTy σ B)
subTy σ (tall A) = tall (subTy (liftT σ) A)
subTy σ (tref reg A) = tref reg (subTy σ A)
subTy σ (tmu A) = tmu (subTy (liftT σ) A)
subTy σ (ttag reg m A B) = ttag reg m (subTy σ A) (subTy σ B)
subTy σ (tcont reg m A B) = tcont reg m (subTy σ A) (subTy σ B)

inst : ∀ {r n} → Ty r (suc n) → Ty r n → Ty r n
inst B A = subTy (λ { fzero → A ; (fsuc i) → tvar i }) B

-- Intrinsic modality of concrete types (lang.typ: concrete types have intrinsic modalities)
tyMod : ∀ {r n} → Ty r n → Mod
tyMod (tvar _) = Any
tyMod tunit = Any
tyMod tnever = Any
tyMod (tarr _ m _ _) = m
tyMod (tall _) = Any
tyMod (tref _ _) = Any
tyMod (tmu _) = Any
tyMod (ttag _ m _ _) = m
tyMod (tcont _ m _ _) = m

regId : ∀ {r} → Fin r → ℕ
regId {suc k} fzero = k
regId {suc k} (fsuc i) = regId i

-- Region outlives check on types: whether all region references outlive (≥) reg
wfAt : ∀ {r n} → Fin r → Ty r n → Bool
wfAt reg (tvar _) = true
wfAt reg tunit = true
wfAt reg tnever = true
wfAt reg (tarr reg' _ A B) = (toℕ reg ≤ᵇ toℕ reg') ∧ wfAt reg A ∧ wfAt reg B
wfAt reg (tall A) = wfAt reg A
wfAt reg (tref reg' A) = (toℕ reg ≤ᵇ toℕ reg') ∧ wfAt reg A
wfAt reg (tmu A) = wfAt reg A
wfAt reg (ttag reg' _ A B) = (toℕ reg ≤ᵇ toℕ reg') ∧ wfAt reg A ∧ wfAt reg B
wfAt reg (tcont reg' _ A B) = (toℕ reg ≤ᵇ toℕ reg') ∧ wfAt reg A ∧ wfAt reg B

data Tm (r n m : ℕ) : Set where
  var     : Fin m → Tm r n m
  unit    : Tm r n m
  lam     : Tm r n (suc m) → Tm r n m
  app     : Tm r n m → Tm r n m → Tm r n m
  tlam    : Tm r (suc n) m → Tm r n m
  tapp    : Tm r n m → Ty r n → Tm r n m
  -- Region-scoped memory references:
  loc     : Fin r → ℕ → Tm r n m
  new     : Fin r → Tm r n m → Tm r n m
  get     : Tm r n m → Tm r n m
  put     : Tm r n m → Tm r n m → Tm r n m
  -- Explicit lifetime narrowing (reborrowing) to an inner/shorter region:
  reborrow : Fin r → Tm r n m → Tm r n m
  -- Lexical Region Scope:
  region  : Tm (suc r) n m → Tm r n m
  -- Delimited Effect Handlers & Symmetric Continuations:
  -- handle cont_region modality eff_arg eff_ret body handler_clause
  -- cont_region is in Fin (suc r): fzero means downward continuation (local to handler);
  -- fsuc reg means escaping continuation targeting outer region reg.
  -- handler_clause has 2 bound vars: cont (var 0) and arg (var 1)
  handle  : Fin (suc r) → Mod → Ty (suc r) n → Ty (suc r) n → Tm (suc r) n (suc m) → Tm (suc r) n (suc (suc m)) → Tm r n m
  -- perform tag arg resume_branch cleanup_branch
  -- resume_branch has 1 bound var (the resumed value)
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
renR ρ (loc reg i) = loc (ρ reg) i
renR ρ (new reg v) = new (ρ reg) (renR ρ v)
renR ρ (get p) = get (renR ρ p)
renR ρ (put p v) = put (renR ρ p) (renR ρ v)
renR ρ (reborrow reg e) = reborrow (ρ reg) (renR ρ e)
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
ren ρ σ (loc reg i) = loc reg i
ren ρ σ (new reg v) = new reg (ren ρ σ v)
ren ρ σ (get p) = get (ren ρ σ p)
ren ρ σ (put p v) = put (ren ρ σ p) (ren ρ σ v)
ren ρ σ (reborrow reg e) = reborrow reg (ren ρ σ e)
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
subst σ (loc reg i) = loc reg i
subst σ (new reg v) = new reg (subst σ v)
subst σ (get p) = get (subst σ p)
subst σ (put p v) = put (subst σ p) (subst σ v)
subst σ (reborrow reg e) = reborrow reg (subst σ e)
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

eqTy : ∀ {r n} → Ty r n → Ty r n → Bool
eqTy (tvar i) (tvar j) = toℕ i ≡ᵇ toℕ j
eqTy tunit tunit = true
eqTy tnever tnever = true
eqTy (tarr r1 m1 A1 B1) (tarr r2 m2 A2 B2) =
  (toℕ r1 ≡ᵇ toℕ r2) ∧ eqMod m1 m2 ∧ eqTy A1 A2 ∧ eqTy B1 B2
eqTy (tall A) (tall B) = eqTy A B
eqTy (tref r1 A) (tref r2 B) = (toℕ r1 ≡ᵇ toℕ r2) ∧ eqTy A B
eqTy (tmu A) (tmu B) = eqTy A B
eqTy (ttag r1 m1 A1 B1) (ttag r2 m2 A2 B2) =
  (toℕ r1 ≡ᵇ toℕ r2) ∧ eqMod m1 m2 ∧ eqTy A1 A2 ∧ eqTy B1 B2
eqTy (tcont r1 m1 A1 B1) (tcont r2 m2 A2 B2) =
  (toℕ r1 ≡ᵇ toℕ r2) ∧ eqMod m1 m2 ∧ eqTy A1 A2 ∧ eqTy B1 B2
eqTy _ _ = false
