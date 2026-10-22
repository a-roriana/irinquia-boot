module Test where

open import Data.Bool using (Bool; true; false)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Data.List using (_∷_; [])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Modality
open import Syntax
open import Check
open import Machine

-- Convenience shorthands for closed top-level terms & types (in global region fzero)
ty : Tm 1 0 0 → Maybe (Ty 1 0)
ty = typeOf

chk : Tm 1 0 0 → Ty 1 0 → Bool
chk = typeCheck

ev : ℕ → Tm 1 0 0 → Run
ev k t = run k (init t)

arr : Ty 1 0 → Ty 1 0 → Ty 1 0
arr = tarr fzero Any

pid : Tm 1 0 0
pid = ann (tlam (lam (var fzero))) (tall (tarr fzero Any (tvar fzero) (tvar fzero)))

endo : Ty 1 0
endo = tmu (tarr fzero Any (tvar fzero) (tvar fzero))

_ : ty unit ≡ just tunit
_ = refl

_ : ty (lam (var fzero)) ≡ nothing
_ = refl

_ : ty (app unit unit) ≡ nothing
_ = refl

_ : chk (lam (var fzero)) (arr tunit tunit) ≡ true
_ = refl

_ : chk (lam (var fzero)) (arr tunit tnever) ≡ false
_ = refl

_ : chk (app (ann (lam (var fzero)) (arr tunit tunit)) unit) tunit ≡ true
_ = refl

_ : chk (tapp pid tunit) (arr tunit tunit) ≡ true
_ = refl

_ : chk (tapp pid tunit) (arr tunit tnever) ≡ false
_ = refl

_ : chk (app (tapp pid tunit) unit) tunit ≡ true
_ = refl

_ : ty (get (new fzero unit)) ≡ just tunit
_ = refl

_ : ty (put (new fzero unit) unit) ≡ just tunit
_ = refl

_ : ty (fix (lam (var fzero))) ≡ nothing
_ = refl

_ : chk (fix (lam (var fzero))) tunit ≡ true
_ = refl

_ : chk (roll (lam (var fzero))) endo ≡ true
_ = refl

_ : chk (roll (lam (var fzero))) (arr endo endo) ≡ false
_ = refl

_ : ty (unroll (ann (roll (lam (var fzero))) endo)) ≡ just (arr endo endo)
_ = refl

_ : ty (unroll (roll (lam (var fzero)))) ≡ nothing
_ = refl

-- Operational semantics evaluations with Store cells
_ : ev 20 (app (lam (var fzero)) unit) ≡ finished unit []
_ = refl

_ : ev 20 (get (new fzero unit)) ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

_ : ev 20 (app (tapp pid tunit) unit) ≡ finished unit []
_ = refl

_ : ev 20 (app (unroll (roll (lam (var fzero)))) unit) ≡ finished unit []
_ = refl

_ : ev 20 unit ≡ finished unit []
_ = refl

_ : ev 5 (fix (lam (var fzero))) ≡ outOfFuel
_ = refl

_ : ev 5 (app unit unit) ≡ gotStuck
_ = refl

-- Delimited effect handling tests:
-- 1. Handler catches effect and resumes the captured continuation:
testResume : Tm 1 0 0
testResume = handle fzero Lin tunit tunit (perform (var fzero) unit (var fzero) unit) (resume (var fzero) unit)

_ : ty testResume ≡ just tunit
_ = refl

_ : chk testResume tunit ≡ true
_ = refl

_ : ev 30 testResume ≡ finished unit []
_ = refl

-- 2. Handler catches effect, aborts, and invokes in-band cleanup on the continuation:
testCleanup : Tm 1 0 0
testCleanup = handle fzero Lin tunit tunit (perform (var fzero) unit (var fzero) unit) (cleanup (var fzero))

_ : ty testCleanup ≡ just tunit
_ = refl

_ : chk testCleanup tunit ≡ true
_ = refl

_ : ev 30 testCleanup ≡ finished unit []
_ = refl

-- =========================================================================
-- Modality enforcement tests
-- =========================================================================

idLin : Tm 1 0 0
idLin = lam (var fzero)

dropLin : Tm 1 0 0
dropLin = lam unit

dupLin : Tm 1 0 0
dupLin = lam (app (ann (lam (var fzero)) (tarr fzero Any tunit tunit))
                  (app (ann (lam (var (fsuc fzero))) (tarr fzero Any tunit tunit))
                       (var fzero)))

-- Linear modality: exactly once
_ : chk idLin (tarr fzero Lin tunit tunit) ≡ true
_ = refl

_ : chk dropLin (tarr fzero Lin tunit tunit) ≡ false
_ = refl

_ : chk dupLin (tarr fzero Lin tunit tunit) ≡ false
_ = refl

-- Affine modality: at most once (can be dropped, cannot be duplicated)
_ : chk idLin (tarr fzero Aff tunit tunit) ≡ true
_ = refl

_ : chk dropLin (tarr fzero Aff tunit tunit) ≡ true
_ = refl

_ : chk dupLin (tarr fzero Aff tunit tunit) ≡ false
_ = refl

-- Relevant modality: at least once (can be duplicated, cannot be dropped)
_ : chk idLin (tarr fzero Rel tunit tunit) ≡ true
_ = refl

_ : chk dropLin (tarr fzero Rel tunit tunit) ≡ false
_ = refl

_ : chk dupLin (tarr fzero Rel tunit tunit) ≡ true
_ = refl

-- =========================================================================
-- Region safety & isolation tests
-- =========================================================================

-- 1. Outer reference is NOT corrupted/freed by inner region exit (Region Isolation)
testRegionIsolation : Tm 1 0 0
testRegionIsolation =
  app (ann (lam (app (ann (lam (get (var (fsuc fzero)))) (tarr fzero Any tunit tunit))
                     (region unit)))
           (tarr fzero Any (tref fzero tunit) tunit))
      (new fzero unit)

_ : chk testRegionIsolation tunit ≡ true
_ = refl

_ : ev 30 testRegionIsolation ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

-- 2. Local reference cannot escape its enclosing region (Strengthening rejects it)
testRegionEscape : Tm 1 0 0
testRegionEscape = region (new fzero unit)

_ : ty testRegionEscape ≡ nothing
_ = refl

-- 3. Non-escaping closure (default fzero) cannot escape its region (lang.typ line 38)
testClosureEscape : Tm 1 0 0
testClosureEscape = region (ann (lam (var fzero)) (tarr fzero Any tunit tunit))

_ : ty testClosureEscape ≡ nothing
_ = refl

-- 4. Escaping closure (explicitly declared at outer region) CAN escape (lang.typ line 38)
testEscapingClosure : Tm 1 0 0
testEscapingClosure = region (ann (lam (var fzero)) (tarr (fsuc fzero) Any tunit tunit))

_ : ty testEscapingClosure ≡ just (tarr fzero Any tunit tunit)
_ = refl

-- 5. Non-reentrant handler (upper > 1, e.g. Any) is statically rejected (lang.typ line 66)
testReentrantHandler : Tm 1 0 0
testReentrantHandler = handle fzero Any tunit tunit (perform (var fzero) unit (var fzero) unit) (resume (var fzero) unit)

_ : ty testReentrantHandler ≡ nothing
_ = refl

-- 6. Escaping closure attempting to capture a local stack reference is rejected (checkCapturesWf)
testEscapingCaptureLocal : Tm 1 0 0
testEscapingCaptureLocal =
  region (app (ann (lam (ann (lam (get (var (fsuc fzero)))) (tarr (fsuc fzero) Any tunit tunit)))
                   (tarr fzero Any (tref fzero tunit) (tarr (fsuc fzero) Any tunit tunit)))
              (new fzero unit))

_ : ty testEscapingCaptureLocal ≡ nothing
_ = refl

-- 7. Non-escaping closure CAN capture local stack reference directly (lang.typ line 38 footnote)
testNonEscapingCaptureLocal : Tm 1 0 0
testNonEscapingCaptureLocal =
  region (app (app (ann (lam (ann (lam (get (var (fsuc fzero)))) (tarr fzero Any tunit tunit)))
                        (tarr fzero Any (tref fzero tunit) (tarr fzero Any tunit tunit)))
                   (new fzero unit))
              unit)

_ : ty testNonEscapingCaptureLocal ≡ just tunit
_ = refl

_ : ev 30 testNonEscapingCaptureLocal ≡ finished unit (cFreed 1 ∷ [])
_ = refl

-- 8. Unrestricted closure (Any) cannot capture a Linear variable
testAnyClosureCapturesLin : Tm 1 0 0
testAnyClosureCapturesLin =
  lam (ann (lam (var (fsuc fzero))) (tarr fzero Any tunit (tarr fzero Lin tunit tunit)))

_ : chk testAnyClosureCapturesLin (tarr fzero Any (tarr fzero Lin tunit tunit) (tarr fzero Any tunit (tarr fzero Lin tunit tunit))) ≡ false
_ = refl

-- 9. Handler clause receiving a Linear effect payload cannot drop it
testHandlerDropsLinearPayload : Tm 1 0 0
testHandlerDropsLinearPayload =
  handle fzero Lin (tarr (fsuc fzero) Lin tunit tunit) tunit
    (perform (var fzero) (ann (lam (var fzero)) (tarr (fsuc fzero) Lin tunit tunit)) (var fzero) unit)
    (resume (var fzero) unit)  -- Dropped var 1 (the linear payload)

_ : ty testHandlerDropsLinearPayload ≡ nothing
_ = refl

-- 10. Handler clause consuming the Linear effect payload is accepted
testHandlerConsumesLinearPayload : Tm 1 0 0
testHandlerConsumesLinearPayload =
  handle fzero Lin (tarr (fsuc fzero) Lin tunit tunit) tunit
    (perform (var fzero) (ann (lam (var fzero)) (tarr (fsuc fzero) Lin tunit tunit)) (var fzero) unit)
    (app (var (fsuc fzero)) (resume (var fzero) unit))

_ : ty testHandlerConsumesLinearPayload ≡ just tunit
_ = refl

-- 11. Escaping continuation can be passed to an outer consumer (e.g. scheduler/callback)
testEscapingContinuation : Tm 1 0 0
testEscapingContinuation =
  app (ann (lam (region (handle (fsuc (fsuc fzero)) Lin tunit tunit
                          (perform (var fzero) unit (var fzero) unit)
                          (app (var (fsuc (fsuc fzero))) (var fzero)))))
           (tarr fzero Any (tarr fzero Any (tcont fzero Lin tunit tunit) tunit) tunit))
      (lam (resume (var fzero) unit))

_ : ty testEscapingContinuation ≡ just tunit
_ = refl

_ : ev 30 testEscapingContinuation ≡ finished unit []
_ = refl

-- 12. Downward continuation cannot escape to an outer consumer (type mismatch between fzero and fsuc)
testDownwardContinuationCannotEscape : Tm 1 0 0
testDownwardContinuationCannotEscape =
  app (ann (lam (region (handle fzero Lin tunit tunit
                          (perform (var fzero) unit (var fzero) unit)
                          (app (var (fsuc (fsuc fzero))) (var fzero)))))
           (tarr fzero Any (tarr fzero Any (tcont fzero Lin tunit tunit) tunit) tunit))
      (lam (resume (var fzero) unit))

_ : ty testDownwardContinuationCannotEscape ≡ nothing
_ = refl

-- 13. Escaping handler attempting to receive a local stack reference payload is rejected (wfAt kreg A)
testEscapingHandlerLocalPayloadRejected : Tm 1 0 0
testEscapingHandlerLocalPayloadRejected =
  handle (fsuc fzero) Lin (tref fzero tunit) tunit
    (perform (var fzero) (new fzero unit) (var fzero) unit)
    (resume (var fzero) unit)

_ : ty testEscapingHandlerLocalPayloadRejected ≡ nothing
_ = refl

-- 14. Downward handler CAN receive and dereference a local stack reference payload
testDownwardHandlerLocalPayloadAccepted : Tm 1 0 0
testDownwardHandlerLocalPayloadAccepted =
  handle fzero Lin (tref fzero tunit) tunit
    (perform (var fzero) (new fzero unit) (var fzero) unit)
    (resume (var fzero) (get (var (fsuc fzero))))

_ : ty testDownwardHandlerLocalPayloadAccepted ≡ just tunit
_ = refl

_ : ev 30 testDownwardHandlerLocalPayloadAccepted ≡ finished unit (cRef 1 unit ∷ [])
_ = refl

-- =========================================================================
-- Reborrow tests: explicit lifetime narrowing & coercion
-- =========================================================================

-- 15. Reborrow outer reference to local inner region and dereference it
testReborrowNarrowRef : Tm 1 0 0
testReborrowNarrowRef =
  app (ann (lam (region (get (reborrow fzero (var fzero)))))
           (tarr fzero Any (tref fzero tunit) tunit))
      (new fzero unit)

_ : ty testReborrowNarrowRef ≡ just tunit
_ = refl

_ : chk testReborrowNarrowRef tunit ≡ true
_ = refl

_ : ev 30 testReborrowNarrowRef ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

-- 16. Attempting to expand lifetime (reborrow local ref to outer region) is rejected
testReborrowExpandRefRejected : Tm 1 0 0
testReborrowExpandRefRejected =
  region (reborrow (fsuc fzero) (new fzero unit))

_ : ty testReborrowExpandRefRejected ≡ nothing
_ = refl

-- 17. Reborrow escaping continuation to local downward region and resume
testReborrowCont : Tm 1 0 0
testReborrowCont =
  handle (fsuc fzero) Lin tunit tunit
    (perform (var fzero) unit (var fzero) unit)
    (resume (reborrow fzero (var fzero)) unit)

_ : ty testReborrowCont ≡ just tunit
_ = refl

_ : chk testReborrowCont tunit ≡ true
_ = refl

_ : ev 30 testReborrowCont ≡ finished unit []
_ = refl

-- 18. Attempting to reborrow non-reference / non-continuation is rejected
testReborrowNonRefRejected : Tm 1 0 0
testReborrowNonRefRejected = reborrow fzero unit

_ : ty testReborrowNonRefRejected ≡ nothing
_ = refl

-- 19. Reborrow reference at same region level succeeds (identity narrowing)
testReborrowSameRegion : Tm 1 0 0
testReborrowSameRegion = get (reborrow fzero (new fzero unit))

_ : ty testReborrowSameRegion ≡ just tunit
_ = refl

_ : ev 30 testReborrowSameRegion ≡ finished unit (cRef 0 unit ∷ [])
_ = refl




