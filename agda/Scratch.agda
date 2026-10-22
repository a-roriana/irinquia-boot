-- Scratch: candidate counterexamples to StuckFreedom / RegionSafety.
-- Not part of the build; used to verify by refl before moving into Theory.
module Scratch where

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)

open import Modality
open import Syntax
open import Check
open import Machine

-- =========================================================================
-- Counterexample 1: a well-typed program that gets stuck.
--
-- handle fzero Lin tunit tunit body clause
--   body   = perform tag unit unit cln        (tag = var 0)
--   cln    = app (ann (lam inner) (tarr fzero Zero tunit tunit)) unit
--   inner  = perform tag' unit (var 0) unit   (tag' = var 1, var 0 = lambda arg)
--   clause = cleanup (var 0)                  (var 0 = continuation)
--
-- The lambda in cln is declared with modality Zero, so its captured use of
-- the tag is scaled to Zero by `_·V_` and the linear tag contract still
-- holds statically, while at runtime the lambda body still runs.
--
-- Runtime: handle installs prompt; perform is caught by the prompt and
-- jumps to the clause; clause does cleanup k, which runs cln with the
-- prompt already consumed (stack = []); cln applies the Zero-lambda,
-- performing the tag again with NO prompt left on the stack ->
-- consume (fPerformA ...) with splitPrompt [] = nothing -> stuck.
-- =========================================================================

inner1 : Tm 2 0 2
inner1 = perform (var (fsuc fzero)) unit (var fzero) unit

cln1 : Tm 2 0 1
cln1 = app (ann (lam inner1) (tarr fzero Zero tunit tunit)) unit

body1 : Tm 2 0 1
body1 = perform (var fzero) unit unit cln1

clause1 : Tm 2 0 2
clause1 = cleanup (var fzero)

t1 : Tm 1 0 0
t1 = handle fzero Lin tunit tunit body1 clause1

_ : tc [] t1 (just tunit) ≡ just (tunit , [])
_ = refl

_ : run 30 (init t1) ≡ gotStuck
_ = refl

-- =========================================================================
-- Counterexample 2: a well-typed program that dangles.
--
-- region (app (lam hb) (new fzero unit))
--   hb       = handle fzero Lin tunit tunit body2 clause2   (inside the lam,
--              so its context has the local ref l : tref fzero tunit)
--   body2    = perform tag unit (var 0) unit                (var 0 = effect ret)
--   clause2  = app (ann (lam (get l)) (tarr fzero Any tunit tunit))
--                  (resume (var 0) unit)
--              where in clause2: var 0 = cont, var 1 = arg, var 2 = l
--              and in the inner lam body: l is var 3
--
-- Runtime: region pushes fRegion 1; the lam is applied to the fresh ref
-- (cell id 1); handle installs its prompt ABOVE fRegion 1; body performs,
-- prompt catches it, control jumps to clause2 with the stack
-- [fRegion 1]; clause2 evaluates resume k unit, which splices
-- [fPrompt, fAppL(lam), fRegion 1]; the resume branch returns unit; the
-- prompt is popped; unit pops fRegion 1 -> freeRegion 1 frees cell id 1;
-- then the fAppL frame applies lam (get l) to unit -> get (loc 1 0) with
-- cell 0 = cFreed 1 -> dangled.
-- =========================================================================

gbody2 : Tm 3 0 4
gbody2 = get (var (fsuc (fsuc (fsuc fzero))))

clause2 : Tm 3 0 3
clause2 = app (ann (lam gbody2) (tarr fzero Any tunit tunit))
              (resume (var fzero) unit)

body2 : Tm 3 0 2
body2 = perform (var fzero) unit (var fzero) unit

t2 : Tm 1 0 0
t2 = region (app (ann (lam (handle fzero Lin tunit tunit body2 clause2))
                      (tarr fzero Any (tref fzero tunit) tunit))
                 (new fzero unit))

_ : tc [] t2 (just tunit) ≡ just (tunit , [])
_ = refl

-- temporarily disabled while debugging
-- _ : run 40 (init t2) ≡ gotDangled
-- _ = refl

-- Debug: state after n steps (dummy = init t2 for non-next outcomes)
nextOf : Outcome → State → State
nextOf (next s') _ = s'
nextOf _ s = s

dbg : ℕ → State
dbg zero = init t2
dbg (suc n) = nextOf (step (dbg n)) (dbg n)

-- probes (deliberately wrong RHS to read actual states from error messages)
_ : length (State.stack (dbg 15)) ≡ 2
_ = refl
