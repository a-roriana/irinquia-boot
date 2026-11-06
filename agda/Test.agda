module Test where

open import Data.Empty using (⊥)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Data.List using (_∷_; [])
open import Data.Nat using (ℕ)
open import Data.Vec using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (_,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Modality
open import Syntax
open import Check hiding (WellTyped)
open import Machine
open import Lower

-- Convenience shorthands for closed top-level terms & types (in global region fzero)
WellTyped : Tm 1 0 0 → Ty 1 0 → Set
WellTyped t A = [] ⊢ t ∶ A ⊣ []

IllTyped : Tm 1 0 0 → Ty 1 0 → Set
IllTyped t A = ∀ {U} → [] ⊢ t ∶ A ⊣ U → ⊥

ev : ℕ → Tm 1 0 0 → Run
ev k t = run k (init t)

arr : Ty 1 0 → Ty 1 0 → Ty 1 0
arr = tarr fzero Any

pid : Tm 1 0 0
pid = ann (tlam (lam (var fzero))) (tall (tarr fzero Any (tvar fzero) (tvar fzero)))

endo : Ty 1 0
endo = tmu (tarr fzero Any (tvar fzero) (tvar fzero))

-- Basic well-typed and ill-typed tests
_ : WellTyped unit tunit
_ = t-unit

_ : ∀ {A} → IllTyped (app unit unit) A
_ = λ { (t-app () _) }

_ : WellTyped (lam (var fzero)) (arr tunit tunit)
_ = t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit cwf-nil

_ : IllTyped (lam (var fzero)) (arr tunit tnever)
_ = λ { (t-lam () _ _ _ _) }

_ : WellTyped (app (ann (lam (var fzero)) (arr tunit tunit)) unit) tunit
_ = t-app (t-ann (arr tunit tunit) (t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit cwf-nil)) t-unit

d-pid : WellTyped pid (tall (tarr fzero Any (tvar fzero) (tvar fzero)))
d-pid = t-ann (tall (tarr fzero Any (tvar fzero) (tvar fzero)))
              (t-tlam (t-lam (t-var fzero) (submod l0≤ ≤uω) wf-var wf-var cwf-nil))

_ : WellTyped (tapp pid tunit) (arr tunit tunit)
_ = t-tapp tunit d-pid

data IsArrUnitNever : Ty 1 0 → Set where
  is-arr-unit-never : IsArrUnitNever (arr tunit tnever)

_ : ∀ {C U} → [] ⊢ tapp pid tunit ∶ C ⊣ U → IsArrUnitNever C → ⊥
_ = λ { (t-tapp .tunit (t-ann _ _)) () }

_ : WellTyped (app (tapp pid tunit) unit) tunit
_ = t-app (t-tapp tunit d-pid) t-unit

_ : WellTyped (get (new fzero unit)) tunit
_ = t-get (t-new {m = Aff} fzero t-unit wf-unit l0≤) ≤uω

_ : WellTyped (put (new fzero unit) unit) tunit
_ = t-put (t-new {m = Aff} fzero t-unit wf-unit l0≤) t-unit wf-unit u1≤1 l0≤

_ : WellTyped (fix (lam (var fzero))) tunit
_ = t-fix (t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit cwf-nil)

d-endo-wf : WfAt fzero endo
d-endo-wf = wf-mu (wf-arr fzero≤ wf-var wf-var)

_ : WellTyped (roll (lam (var fzero))) endo
_ = t-roll (t-lam (t-var fzero) (submod l0≤ ≤uω) d-endo-wf d-endo-wf cwf-nil)

_ : IllTyped (roll (lam (var fzero))) (arr endo endo)
_ = λ ()

_ : WellTyped (unroll (ann (roll (lam (var fzero))) endo)) (arr endo endo)
_ = t-unroll (t-ann endo (t-roll (t-lam (t-var fzero) (submod l0≤ ≤uω) d-endo-wf d-endo-wf cwf-nil)))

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

-- =========================================================================
-- Delimited effect handling tests
-- =========================================================================

-- 1. Handler catches effect and resumes the captured continuation:
testResume : Tm 1 0 0
testResume = handle fzero Lin tunit tunit (perform (var fzero) unit (var fzero) unit) (resume (var fzero) unit)

_ : WellTyped testResume tunit
_ = t-handle fzero Lin tunit tunit u1≤1 wf-unit wf-unit wf-unit
      (t-perform (t-var fzero) t-unit (t-var fzero) (submod l0≤ ≤uω) t-unit)
      ⊑-refl
      (t-resume (t-var fzero) t-unit)
      ⊑-refl
      (submod l0≤ ≤uω)
      cwf-nil
      str-unit

_ : ev 30 testResume ≡ finished unit []
_ = refl

-- 2. Handler catches effect, aborts, and invokes in-band cleanup on the continuation:
testCleanup : Tm 1 0 0
testCleanup = handle fzero Lin tunit tunit (perform (var fzero) unit (var fzero) unit) (cleanup (var fzero))

_ : WellTyped testCleanup tunit
_ = t-handle fzero Lin tunit tunit u1≤1 wf-unit wf-unit wf-unit
      (t-perform (t-var fzero) t-unit (t-var fzero) (submod l0≤ ≤uω) t-unit)
      ⊑-refl
      (t-cleanup (t-var fzero))
      ⊑-refl
      (submod l0≤ ≤uω)
      cwf-nil
      str-unit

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
_ : WellTyped idLin (tarr fzero Lin tunit tunit)
_ = t-lam (t-var fzero) ⊑-refl wf-unit wf-unit cwf-nil

_ : IllTyped dropLin (tarr fzero Lin tunit tunit)
_ = λ { (t-lam t-unit (submod () _) _ _ _) }

_ : IllTyped dupLin (tarr fzero Lin tunit tunit)
_ = λ { (t-lam (t-app (t-ann _ (t-lam (t-var fzero) _ _ _ _))
                      (t-app (t-ann _ (t-lam (t-var (fsuc fzero)) _ _ _ _))
                             (t-var fzero)))
               (submod _ ()) _ _ _) }

-- Affine modality: at most once (can be dropped, cannot be duplicated)
_ : WellTyped idLin (tarr fzero Aff tunit tunit)
_ = t-lam (t-var fzero) (submod l0≤ u1≤1) wf-unit wf-unit cwf-nil

_ : WellTyped dropLin (tarr fzero Aff tunit tunit)
_ = t-lam t-unit (submod l0≤ u0≤) wf-unit wf-unit cwf-nil

_ : IllTyped dupLin (tarr fzero Aff tunit tunit)
_ = λ { (t-lam (t-app (t-ann _ (t-lam (t-var fzero) _ _ _ _))
                      (t-app (t-ann _ (t-lam (t-var (fsuc fzero)) _ _ _ _))
                             (t-var fzero)))
               (submod _ ()) _ _ _) }

-- Relevant modality: at least once (can be duplicated, cannot be dropped)
_ : WellTyped idLin (tarr fzero Rel tunit tunit)
_ = t-lam (t-var fzero) (submod l1≤ ≤uω) wf-unit wf-unit cwf-nil

_ : IllTyped dropLin (tarr fzero Rel tunit tunit)
_ = λ { (t-lam t-unit (submod () _) _ _ _) }

_ : WellTyped dupLin (tarr fzero Rel tunit tunit)
_ = t-lam (t-app (t-ann (arr tunit tunit) (t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit (cwf-zero cwf-nil)))
                 (t-app (t-ann (arr tunit tunit) (t-lam (t-var (fsuc fzero)) (submod l0≤ ≤uω) wf-unit wf-unit (cwf-used wf-unit cwf-nil)))
                        (t-var fzero)))
          (submod l1≤ ≤uω) wf-unit wf-unit cwf-nil

-- =========================================================================
-- Region safety & isolation tests
-- =========================================================================

-- 1. Outer reference is NOT corrupted/freed by inner region exit (Region Isolation)
testRegionIsolation : Tm 1 0 0
testRegionIsolation =
  app (ann (lam (app (ann (lam (get (var (fsuc fzero)))) (tarr fzero Any tunit tunit))
                     (region unit)))
           (tarr fzero Any (tref fzero Any tunit) tunit))
      (new fzero unit)

_ : WellTyped testRegionIsolation tunit
_ = t-app (t-ann (tarr fzero Any (tref fzero Any tunit) tunit)
                 (t-lam (t-app (t-ann (arr tunit tunit)
                                      (t-lam (t-get (t-var (fsuc fzero)) ≤uω)
                                             (submod l0≤ ≤uω) wf-unit wf-unit (cwf-used (wf-ref fzero≤ wf-unit) cwf-nil)))
                               (t-region t-unit str-unit))
                        (submod l0≤ ≤uω) (wf-ref fzero≤ wf-unit) wf-unit cwf-nil))
          (t-new fzero t-unit wf-unit l0≤)

_ : ev 30 testRegionIsolation ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

-- 2. Local reference cannot escape its enclosing region (StrengthenTy rejects tref fzero in 1 line!)
testRegionEscape : Tm 1 0 0
testRegionEscape = region (new fzero unit)

_ : ∀ {B} → IllTyped testRegionEscape B
_ = λ { (t-region (t-new fzero _ _ _) ()) }

-- 3. Non-escaping closure (default fzero) cannot escape its region (StrengthenTy rejects tarr fzero in 1 line!)
testClosureEscape : Tm 1 0 0
testClosureEscape = region (ann (lam (var fzero)) (tarr fzero Any tunit tunit))

_ : ∀ {B} → IllTyped testClosureEscape B
_ = λ { (t-region (t-ann _ _) ()) }

-- 4. Escaping closure (explicitly declared at outer region fsuc fzero) CAN escape
testEscapingClosure : Tm 1 0 0
testEscapingClosure = region (ann (lam (var fzero)) (tarr (fsuc fzero) Any tunit tunit))

_ : WellTyped testEscapingClosure (tarr fzero Any tunit tunit)
_ = t-region (t-ann (tarr (fsuc fzero) Any tunit tunit)
                    (t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit cwf-nil))
             (str-arr str-unit str-unit)

-- 5. Non-reentrant handler (upper > 1, e.g. Any) is statically rejected
testReentrantHandler : Tm 1 0 0
testReentrantHandler = handle fzero Any tunit tunit (perform (var fzero) unit (var fzero) unit) (resume (var fzero) unit)

_ : ∀ {B} → IllTyped testReentrantHandler B
_ = λ { (t-handle fzero Any tunit tunit () _ _ _ _ _ _ _ _ _ _) }

-- 6. Escaping closure attempting to capture a local stack reference is rejected (CapturesWf)
testEscapingCaptureLocal : Tm 1 0 0
testEscapingCaptureLocal =
  region (app (ann (lam (ann (lam (get (var (fsuc fzero)))) (tarr (fsuc fzero) Any tunit tunit)))
                   (tarr fzero Any (tref fzero Any tunit) (tarr (fsuc fzero) Any tunit tunit)))
              (new fzero unit))

_ : ∀ {B} → IllTyped testEscapingCaptureLocal B
_ = λ { (t-region (t-app (t-ann _ (t-lam (t-ann _ (t-lam (t-get (t-var (fsuc fzero)) _) _ _ _ (cwf-used (wf-ref () _) _))) _ _ _ _)) _) _) }

-- 7. Non-escaping closure CAN capture local stack reference directly
testNonEscapingCaptureLocal : Tm 1 0 0
testNonEscapingCaptureLocal =
  region (app (app (ann (lam (ann (lam (get (var (fsuc fzero)))) (tarr fzero Any tunit tunit)))
                        (tarr fzero Any (tref fzero Any tunit) (tarr fzero Any tunit tunit)))
                   (new fzero unit))
              unit)

_ : WellTyped testNonEscapingCaptureLocal tunit
_ = t-region (t-app (t-app (t-ann (tarr fzero Any (tref fzero Any tunit) (tarr fzero Any tunit tunit))
                                  (t-lam (t-ann (tarr fzero Any tunit tunit)
                                                (t-lam (t-get (t-var (fsuc fzero)) ≤uω)
                                                       (submod l0≤ ≤uω) wf-unit wf-unit (cwf-used (wf-ref fzero≤ wf-unit) cwf-nil)))
                                         (submod l0≤ ≤uω) (wf-ref fzero≤ wf-unit) (wf-arr fzero≤ wf-unit wf-unit) cwf-nil))
                           (t-new fzero t-unit wf-unit l0≤))
                    t-unit)
             str-unit

_ : ev 30 testNonEscapingCaptureLocal ≡ finished unit (cFreed 1 ∷ [])
_ = refl

-- 8. Unrestricted closure (Any) cannot capture a Linear variable
testAnyClosureCapturesLin : Tm 1 0 0
testAnyClosureCapturesLin =
  lam (ann (lam (var (fsuc fzero))) (tarr fzero Any tunit (tarr fzero Lin tunit tunit)))

_ : IllTyped testAnyClosureCapturesLin (tarr fzero Any (tarr fzero Lin tunit tunit) (tarr fzero Any tunit (tarr fzero Lin tunit tunit)))
_ = λ { (t-lam (t-ann _ (t-lam (t-var (fsuc fzero)) _ _ _ _)) (submod _ ()) _ _ _) }

-- 9. Handler clause receiving a Linear effect payload cannot drop it
testHandlerDropsLinearPayload : Tm 1 0 0
testHandlerDropsLinearPayload =
  handle fzero Lin (tarr (fsuc fzero) Lin tunit tunit) tunit
    (perform (var fzero) (ann (lam (var fzero)) (tarr (fsuc fzero) Lin tunit tunit)) (var fzero) unit)
    (resume (var fzero) unit)

_ : IllTyped testHandlerDropsLinearPayload tunit
_ = λ { (t-handle fzero Lin _ tunit _ _ _ _ _ _ (t-resume (t-var fzero) t-unit) _ (submod () _) _ _) }

-- 10. Handler clause consuming the Linear effect payload is accepted
testHandlerConsumesLinearPayload : Tm 1 0 0
testHandlerConsumesLinearPayload =
  handle fzero Lin (tarr (fsuc fzero) Lin tunit tunit) tunit
    (perform (var fzero) (ann (lam (var fzero)) (tarr (fsuc fzero) Lin tunit tunit)) (var fzero) unit)
    (app (var (fsuc fzero)) (resume (var fzero) unit))

_ : WellTyped testHandlerConsumesLinearPayload tunit
_ = t-handle fzero Lin (tarr (fsuc fzero) Lin tunit tunit) tunit
      u1≤1 (wf-arr fzero≤ wf-unit wf-unit) wf-unit wf-unit
      (t-perform (t-var fzero)
                 (t-ann (tarr (fsuc fzero) Lin tunit tunit) (t-lam (t-var fzero) ⊑-refl wf-unit wf-unit (cwf-zero cwf-nil)))
                 (t-var fzero) (submod l0≤ ≤uω) t-unit)
      ⊑-refl
      (t-app (t-var (fsuc fzero)) (t-resume (t-var fzero) t-unit))
      ⊑-refl ⊑-refl cwf-nil str-unit

-- 11. Escaping continuation can be passed to an outer consumer
testEscapingContinuation : Tm 1 0 0
testEscapingContinuation =
  app (ann (lam (region (handle (fsuc (fsuc fzero)) Lin tunit tunit
                          (perform (var fzero) unit (var fzero) unit)
                          (app (var (fsuc (fsuc fzero))) (var fzero)))))
           (tarr fzero Any (tarr fzero Any (tcont fzero Lin tunit tunit) tunit) tunit))
      (lam (resume (var fzero) unit))

_ : WellTyped testEscapingContinuation tunit
_ = t-app (t-ann (tarr fzero Any (tarr fzero Any (tcont fzero Lin tunit tunit) tunit) tunit)
                 (t-lam (t-region (t-handle (fsuc (fsuc fzero)) Lin tunit tunit
                                    u1≤1 wf-unit wf-unit wf-unit
                                    (t-perform (t-var fzero) t-unit (t-var fzero) (submod l0≤ ≤uω) t-unit)
                                    ⊑-refl
                                    (t-app (t-var (fsuc (fsuc fzero))) (t-var fzero))
                                    ⊑-refl (submod l0≤ ≤uω)
                                    (cwf-used (wf-arr (fsuc≤ (fsuc≤ fzero≤))
                                                      (wf-cont (fsuc≤ (fsuc≤ fzero≤)) wf-unit wf-unit)
                                                      wf-unit)
                                              cwf-nil)
                                    str-unit)
                                  str-unit)
                        (submod l0≤ ≤uω)
                        (wf-arr fzero≤ (wf-cont fzero≤ wf-unit wf-unit) wf-unit)
                        wf-unit cwf-nil))
          (t-lam (t-resume (t-var fzero) t-unit) ⊑-refl (wf-cont fzero≤ wf-unit wf-unit) wf-unit cwf-nil)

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

_ : IllTyped testDownwardContinuationCannotEscape tunit
_ = λ { (t-app (t-ann _ (t-lam (t-region (t-handle fzero Lin tunit tunit _ _ _ _ _ _ (t-app (t-var (fsuc (fsuc fzero))) ()) _ _ _ _) _) _ _ _ _)) _) }

-- 13. Escaping handler attempting to receive a local stack reference payload is rejected (WfAt kreg A)
testEscapingHandlerLocalPayloadRejected : Tm 1 0 0
testEscapingHandlerLocalPayloadRejected =
  handle (fsuc fzero) Lin (tref fzero Any tunit) tunit
    (perform (var fzero) (new fzero unit) (var fzero) unit)
    (resume (var fzero) unit)

_ : IllTyped testEscapingHandlerLocalPayloadRejected tunit
_ = λ { (t-handle (fsuc fzero) Lin (tref fzero Any tunit) tunit _ (wf-ref () _) _ _ _ _ _ _ _ _ _) }

-- 14. Downward handler CAN receive and dereference a local stack reference payload
testDownwardHandlerLocalPayloadAccepted : Tm 1 0 0
testDownwardHandlerLocalPayloadAccepted =
  handle fzero Lin (tref fzero Any tunit) tunit
    (perform (var fzero) (new fzero unit) (var fzero) unit)
    (resume (var fzero) (get (var (fsuc fzero))))

_ : WellTyped testDownwardHandlerLocalPayloadAccepted tunit
_ = t-handle fzero Lin (tref fzero Any tunit) tunit
      u1≤1 (wf-ref fzero≤ wf-unit) wf-unit wf-unit
      (t-perform (t-var fzero) (t-new fzero t-unit wf-unit l0≤) (t-var fzero) (submod l0≤ ≤uω) t-unit)
      ⊑-refl
      (t-resume (t-var fzero) (t-get (t-var (fsuc fzero)) ≤uω))
      ⊑-refl (submod l0≤ ≤uω) cwf-nil str-unit

_ : ev 30 testDownwardHandlerLocalPayloadAccepted ≡ finished unit (cRef 1 unit ∷ [])
_ = refl

-- =========================================================================
-- Reborrow & Reference Mutability / Aliasing Tests
-- =========================================================================

-- 15. Reborrow outer mutable reference to local inner region as shared and dereference it
testReborrowNarrowRef : Tm 1 0 0
testReborrowNarrowRef =
  app (ann (lam (region (get (reborrow fzero Any (var fzero)))))
           (tarr fzero Aff (tref fzero Aff tunit) tunit))
      (new fzero unit)

_ : WellTyped testReborrowNarrowRef tunit
_ = t-app (t-ann (tarr fzero Aff (tref fzero Aff tunit) tunit)
                 (t-lam (t-region (t-get (t-reborrow-ref fzero Any (t-var fzero) fzero≤ (submod l0≤ ≤uω)) ≤uω) str-unit)
                        (submod l0≤ uε≤1) (wf-ref fzero≤ wf-unit) wf-unit cwf-nil))
          (t-new fzero t-unit wf-unit l0≤)

_ : ev 30 testReborrowNarrowRef ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

-- 16. Attempting to expand lifetime (reborrow local ref to outer region) is rejected
testReborrowExpandRefRejected : Tm 1 0 0
testReborrowExpandRefRejected =
  region (reborrow (fsuc fzero) Any (new fzero unit))

_ : ∀ {B} → IllTyped testReborrowExpandRefRejected B
_ = λ { (t-region (t-reborrow-ref (fsuc fzero) Any (t-new fzero _ _ _) () _) _) }

-- 17. Reborrow escaping continuation to local downward region and resume
testReborrowCont : Tm 1 0 0
testReborrowCont =
  handle (fsuc fzero) Lin tunit tunit
    (perform (var fzero) unit (var fzero) unit)
    (resume (reborrow fzero Lin (var fzero)) unit)

_ : WellTyped testReborrowCont tunit
_ = t-handle (fsuc fzero) Lin tunit tunit
      u1≤1 wf-unit wf-unit wf-unit
      (t-perform (t-var fzero) t-unit (t-var fzero) (submod l0≤ ≤uω) t-unit)
      ⊑-refl
      (t-resume (t-reborrow-cont fzero Lin (t-var fzero) fzero≤ ⊑-refl) t-unit)
      ⊑-refl (submod l0≤ ≤uω) cwf-nil str-unit

_ : ev 30 testReborrowCont ≡ finished unit []
_ = refl

-- 18. Attempting to reborrow non-reference / non-continuation is rejected
testReborrowNonRefRejected : Tm 1 0 0
testReborrowNonRefRejected = reborrow fzero Any unit

_ : ∀ {B} → IllTyped testReborrowNonRefRejected B
_ = λ { (t-reborrow-ref _ _ () _ _) ; (t-reborrow-cont _ _ () _ _) }

-- 19. Reborrow reference at same region level succeeds (identity narrowing)
testReborrowSameRegion : Tm 1 0 0
testReborrowSameRegion = get (reborrow fzero Aff (new fzero unit))

_ : WellTyped testReborrowSameRegion tunit
_ = t-get (t-reborrow-ref fzero Aff (t-new {m = Aff} fzero t-unit wf-unit l0≤) fzero≤ ⊑-refl) ≤uω

_ : ev 30 testReborrowSameRegion ≡ finished unit (cRef 0 unit ∷ [])
_ = refl

-- 20. Multiple shared borrows of an exclusive mutable reference (`Aff`) succeed via `Bor` idempotence (`uε +U uε = uε ≤U u1`)
testMultiSharedBorrowOfMutRef : Tm 1 0 0
testMultiSharedBorrowOfMutRef =
  lam (app (ann (lam (get (reborrow fzero Any (var (fsuc fzero))))) (tarr fzero Any tunit tunit))
           (get (reborrow fzero Any (var fzero))))

_ : WellTyped testMultiSharedBorrowOfMutRef (tarr fzero Aff (tref fzero Aff tunit) tunit)
_ = t-lam (t-app (t-ann (arr tunit tunit)
                        (t-lam (t-get (t-reborrow-ref fzero Any (t-var (fsuc fzero)) fzero≤ (submod l0≤ ≤uω)) ≤uω)
                               (submod l0≤ ≤uω) wf-unit wf-unit (cwf-used (wf-ref fzero≤ wf-unit) cwf-nil)))
                 (t-get (t-reborrow-ref fzero Any (t-var fzero) fzero≤ (submod l0≤ ≤uω)) ≤uω))
          (submod l0≤ uε≤1) (wf-ref fzero≤ wf-unit) wf-unit cwf-nil

-- 21. Concurrent shared borrow (`Bor`) + mutation (`put`, consuming `Lin`) on `Aff` reference is rejected (`uε +U u1 = uω ≰ u1`)
testSharedBorrowPlusPutRejected : Tm 1 0 0
testSharedBorrowPlusPutRejected =
  lam (app (ann (lam (put (var (fsuc fzero)) unit)) (tarr fzero Aff tunit tunit))
           (get (reborrow fzero Any (var fzero))))

_ : IllTyped testSharedBorrowPlusPutRejected (tarr fzero Aff (tref fzero Aff tunit) tunit)
_ = λ { (t-lam (t-app (t-ann _ (t-lam (t-put (t-var (fsuc fzero)) t-unit _ _ _) _ _ _ _))
                      (t-get (t-reborrow-ref fzero Any (t-var fzero) _ _) _))
               (submod _ ()) _ _ _) }

-- 22. Mutating (`put`) a shared reference (`tref fzero Any tunit`) is rejected
testPutSharedRefRejected : Tm 1 0 0
testPutSharedRefRejected =
  lam (put (var fzero) unit)

_ : IllTyped testPutSharedRefRejected (tarr fzero Any (tref fzero Any tunit) tunit)
_ = λ { (t-lam (t-put (t-var fzero) t-unit _ () _) _ _ _ _) }

-- 23. Escalating a shared reference (`Any`) to a mutable reference (`Aff`) via `reborrow` is rejected
testEscalateSharedToMutRejected : Tm 1 0 0
testEscalateSharedToMutRejected =
  lam (reborrow fzero Aff (var fzero))

_ : IllTyped testEscalateSharedToMutRejected (tarr fzero Any (tref fzero Any tunit) (tref fzero Aff tunit))
_ = λ { (t-lam (t-reborrow-ref fzero Aff (t-var fzero) _ (submod _ ())) _ _ _ _) }

-- 24. Dereferencing (`get`) a reference to a non-copyable (`Lin` or `Aff`) value is rejected
testGetNonCopyableRejected : Tm 1 0 0
testGetNonCopyableRejected =
  lam (get (var fzero))

_ : IllTyped testGetNonCopyableRejected
      (tarr fzero Any (tref fzero Any (tarr fzero Aff tunit tunit)) (tarr fzero Aff tunit tunit))
_ = λ { (t-lam (t-get (t-var fzero) ()) _ _ _ _) }

-- 25. Allocating (`new`) or overwriting (`put`) a reference containing a strict `Lin` resource is rejected
testNewLinearRejected : Tm 1 0 0
testNewLinearRejected =
  lam (new fzero (var fzero))

_ : IllTyped testNewLinearRejected
      (tarr fzero Lin (tarr fzero Lin tunit tunit) (tref fzero Aff (tarr fzero Lin tunit tunit)))
_ = λ { (t-lam (t-new fzero (t-var fzero) _ ()) _ _ _ _) }

-- =========================================================================
-- Lowering to `SysF+Ref` & Postulate-Free Progress Tests (`Lower.agda`)
-- =========================================================================

-- 26. Lowering a closed value (`lam (var fzero)`) produces a `SysF+Ref` value (`inj₁ v-lam`)
wtId : WellTyped (lam (var fzero)) (arr tunit tunit)
wtId = t-lam (t-var fzero) (submod l0≤ ≤uω) wf-unit wf-unit cwf-nil

_ : lowered-progress wtId ≡ inj₁ v-lam
_ = refl

-- 27. Lowering a reference allocation & reborrow (`testReborrowNarrowRef`) produces a stepping `SysF+Ref` redex
wtReborrowNarrow : WellTyped testReborrowNarrowRef tunit
wtReborrowNarrow =
  t-app (t-ann (tarr fzero Aff (tref fzero Aff tunit) tunit)
               (t-lam (t-region (t-get (t-reborrow-ref fzero Any (t-var fzero) fzero≤ (submod l0≤ ≤uω)) ≤uω) str-unit)
                      (submod l0≤ uε≤1) (wf-ref fzero≤ wf-unit) wf-unit cwf-nil))
        (t-new fzero t-unit wf-unit l0≤)

_ : ∃[ t'' ] ∃[ S' ] ((proj₁ (lowerDerivation {Σ = []} wtReborrowNarrow) , fs-nil) ⟶F (t'' , S'))
_ = fapp (flam (fget (fvar fzero))) (floc 0) ,
    (funit ∷ [] , fs-cons v-unit fs-nil) ,
    s-appR v-lam (s-new-alloc v-unit)

-- 28. Lowering an effect handler & perform (`testReborrowCont`) produces a stepping `SysF+Ref` term
wtReborrowCont : WellTyped testReborrowCont tunit
wtReborrowCont =
  t-handle (fsuc fzero) Lin tunit tunit
    u1≤1 wf-unit wf-unit wf-unit
    (t-perform (t-var fzero) t-unit (t-var fzero) (submod l0≤ ≤uω) t-unit)
    ⊑-refl
    (t-resume (t-reborrow-cont fzero Lin (t-var fzero) fzero≤ ⊑-refl) t-unit)
    ⊑-refl (submod l0≤ ≤uω) cwf-nil str-unit

_ : IsVal (proj₁ (lowerDerivation {Σ = []} wtReborrowCont))
  ⊎ ∃[ t'' ] ∃[ S' ] ((proj₁ (lowerDerivation {Σ = []} wtReborrowCont) , fs-nil) ⟶F (t'' , S'))
_ = lowered-progress wtReborrowCont

-- =========================================================================
-- Bounded Region Quantification & Outlives Proof Tests
-- =========================================================================

-- 29. Polymorphic reborrow abstraction with an explicit outlives bound:
--     Λ (ρ ≤F fzero). λ (x : &^fzero Aff 1). (&* x : &^ρ Any 1)
testPolyReborrow : Tm 1 0 0
testPolyReborrow =
  rlam fzero (lam (reborrow fzero Any (var fzero)))

tyPolyReborrow : Ty 1 0
tyPolyReborrow =
  trall fzero (tarr fzero Any (tref (fsuc fzero) Aff tunit) (tref fzero Any tunit))

wtPolyReborrow : WellTyped testPolyReborrow tyPolyReborrow
wtPolyReborrow =
  t-rlam (t-lam (t-reborrow-ref fzero Any (t-var fzero) fzero≤ (submod l0≤ ≤uω))
                (submod l0≤ uε≤1)
                (wf-ref fzero≤ wf-unit)
                (wf-ref fzero≤ wf-unit)
                cwf-nil)

-- 30. Instantiating the bounded polymorphic reborrow with `fzero` using evidence `≤F-refl`:
testInstPolyReborrow : Tm 1 0 0
testInstPolyReborrow =
  rapp testPolyReborrow fzero

tyInstPolyReborrow : Ty 1 0
tyInstPolyReborrow =
  tarr fzero Any (tref fzero Aff tunit) (tref fzero Any tunit)

wtInstPolyReborrow : WellTyped testInstPolyReborrow tyInstPolyReborrow
wtInstPolyReborrow =
  t-rapp fzero wtPolyReborrow ≤F-refl

-- 31. Calling instantiated bounded region reborrow on an allocated reference lowers to `SysF+Ref`
testCallPolyReborrow : Tm 1 0 0
testCallPolyReborrow =
  app testInstPolyReborrow (new fzero unit)

wtCallPolyReborrow : WellTyped testCallPolyReborrow (tref fzero Any tunit)
wtCallPolyReborrow =
  t-app wtInstPolyReborrow (t-new fzero t-unit wf-unit l0≤)

_ : ∃[ t'' ] ∃[ S' ] ((proj₁ (lowerDerivation {Σ = []} wtCallPolyReborrow) , fs-nil) ⟶F (t'' , S'))
_ = fapp (flam (fvar fzero)) (floc 0) ,
    (funit ∷ [] , fs-cons v-unit fs-nil) ,
    s-appR v-lam (s-new-alloc v-unit)

-- 32. Outlives bound lemma: top region (`topReg`) outlives every region
_ : fzero ≤F topReg {0}
_ = topRegion-outlives fzero

_ : ≤F-trans (fzero≤ {0} {fzero}) (topRegion-outlives fzero) ≡ fzero≤
_ = refl

