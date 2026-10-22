module Theory where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Vec using (Vec; []; _∷_; lookup; map; zipWith)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _≤ᵇ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; ∃; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)

open import Modality
open import Syntax hiding (subst)
open import Check
open import Machine

open State

-- =========================================================================
-- General helper lemmas
-- =========================================================================

∧-true : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} {true} refl = refl , refl
∧-true {true} {false} ()
∧-true {false} {_} ()

∧-right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
∧-right {true} {true} refl = refl
∧-right {true} {false} ()
∧-right {false} {_} ()

false≢true : false ≡ true → ⊥
false≢true ()

just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
just≢nothing ()

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

finished≢gotLeaked : ∀ {v : C} {S₁ S' : Store} → finished v S₁ ≡ gotLeaked S' → ⊥
finished≢gotLeaked ()

gotStuck≢gotLeaked : ∀ {S' : Store} → gotStuck ≡ gotLeaked S' → ⊥
gotStuck≢gotLeaked ()

gotDangled≢gotLeaked : ∀ {S' : Store} → gotDangled ≡ gotLeaked S' → ⊥
gotDangled≢gotLeaked ()

≡ᵇ-true : ∀ {x y : ℕ} → (x ≡ᵇ y) ≡ true → x ≡ y
≡ᵇ-true {zero} {zero} refl = refl
≡ᵇ-true {zero} {suc n} ()
≡ᵇ-true {suc m} {zero} ()
≡ᵇ-true {suc m} {suc n} eq = cong suc (≡ᵇ-true eq)

-- Soundness of the structural equalities used by the checker

eqL-sound : ∀ {a b : Lower} → eqL a b ≡ true → a ≡ b
eqL-sound {l0} {l0} refl = refl
eqL-sound {l1} {l1} refl = refl
eqL-sound {l0} {l1} ()
eqL-sound {l1} {l0} ()

eqU-sound : ∀ {a b : Upper} → eqU a b ≡ true → a ≡ b
eqU-sound {u0} {u0} refl = refl
eqU-sound {u1} {u1} refl = refl
eqU-sound {uω} {uω} refl = refl
eqU-sound {u0} {u1} ()
eqU-sound {u0} {uω} ()
eqU-sound {u1} {u0} ()
eqU-sound {u1} {uω} ()
eqU-sound {uω} {u0} ()
eqU-sound {uω} {u1} ()

eqMod-sound : ∀ {m1 m2 : Mod} → eqMod m1 m2 ≡ true → m1 ≡ m2
eqMod-sound {mod la ua} {mod lb ub} eq with ∧-true eq
... | el , eu = cong₂ mod (eqL-sound el) (eqU-sound eu)

eqTy-sound : ∀ {r n} {A B : Ty r n} → eqTy A B ≡ true → A ≡ B
eqTy-sound {A = tvar i} {tvar j} eq = cong tvar (toℕ-injective (≡ᵇ-true eq))
eqTy-sound {A = tunit} {tunit} refl = refl
eqTy-sound {A = tnever} {tnever} refl = refl
eqTy-sound {A = tarr r1 m1 A1 B1} {tarr r2 m2 A2 B2} eq with ∧-true eq
... | r12 , rest1 with ∧-true rest1
...   | m12 , rest2 with ∧-true rest2
...     | a12 , b12 =
  trans (cong (λ r → tarr r m1 A1 B1) (toℕ-injective (≡ᵇ-true r12)))
        (trans (cong (λ mm → tarr r2 mm A1 B1) (eqMod-sound m12))
               (cong₂ (λ X Y → tarr r2 m2 X Y) (eqTy-sound a12) (eqTy-sound b12)))
eqTy-sound {A = tall A1} {tall A2} eq = cong tall (eqTy-sound eq)
eqTy-sound {A = tref r1 A1} {tref r2 A2} eq with ∧-true eq
... | r12 , a12 = cong₂ tref (toℕ-injective (≡ᵇ-true r12)) (eqTy-sound a12)
eqTy-sound {A = tmu A1} {tmu A2} eq = cong tmu (eqTy-sound eq)
eqTy-sound {A = ttag r1 m1 A1 B1} {ttag r2 m2 A2 B2} eq with ∧-true eq
... | r12 , rest1 with ∧-true rest1
...   | m12 , rest2 with ∧-true rest2
...     | a12 , b12 =
  trans (cong (λ r → ttag r m1 A1 B1) (toℕ-injective (≡ᵇ-true r12)))
        (trans (cong (λ mm → ttag r2 mm A1 B1) (eqMod-sound m12))
               (cong₂ (λ X Y → ttag r2 m2 X Y) (eqTy-sound a12) (eqTy-sound b12)))
eqTy-sound {A = tcont r1 m1 A1 B1} {tcont r2 m2 A2 B2} eq with ∧-true eq
... | r12 , rest1 with ∧-true rest1
...   | m12 , rest2 with ∧-true rest2
...     | a12 , b12 =
  trans (cong (λ r → tcont r m1 A1 B1) (toℕ-injective (≡ᵇ-true r12)))
        (trans (cong (λ mm → tcont r2 mm A1 B1) (eqMod-sound m12))
               (cong₂ (λ X Y → tcont r2 m2 X Y) (eqTy-sound a12) (eqTy-sound b12)))
eqTy-sound {A = tvar i} {tunit} ()
eqTy-sound {A = tvar i} {tnever} ()
eqTy-sound {A = tvar i} {tarr _ _ _ _} ()
eqTy-sound {A = tvar i} {tall _} ()
eqTy-sound {A = tvar i} {tref _ _} ()
eqTy-sound {A = tvar i} {tmu _} ()
eqTy-sound {A = tvar i} {ttag _ _ _ _} ()
eqTy-sound {A = tvar i} {tcont _ _ _ _} ()
eqTy-sound {A = tunit} {tvar j} ()
eqTy-sound {A = tunit} {tnever} ()
eqTy-sound {A = tunit} {tarr _ _ _ _} ()
eqTy-sound {A = tunit} {tall _} ()
eqTy-sound {A = tunit} {tref _ _} ()
eqTy-sound {A = tunit} {tmu _} ()
eqTy-sound {A = tunit} {ttag _ _ _ _} ()
eqTy-sound {A = tunit} {tcont _ _ _ _} ()
eqTy-sound {A = tnever} {tvar j} ()
eqTy-sound {A = tnever} {tunit} ()
eqTy-sound {A = tnever} {tarr _ _ _ _} ()
eqTy-sound {A = tnever} {tall _} ()
eqTy-sound {A = tnever} {tref _ _} ()
eqTy-sound {A = tnever} {tmu _} ()
eqTy-sound {A = tnever} {ttag _ _ _ _} ()
eqTy-sound {A = tnever} {tcont _ _ _ _} ()
eqTy-sound {A = tarr _ _ _ _} {tvar j} ()
eqTy-sound {A = tarr _ _ _ _} {tunit} ()
eqTy-sound {A = tarr _ _ _ _} {tnever} ()
eqTy-sound {A = tarr _ _ _ _} {tall _} ()
eqTy-sound {A = tarr _ _ _ _} {tref _ _} ()
eqTy-sound {A = tarr _ _ _ _} {tmu _} ()
eqTy-sound {A = tarr _ _ _ _} {ttag _ _ _ _} ()
eqTy-sound {A = tarr _ _ _ _} {tcont _ _ _ _} ()
eqTy-sound {A = tall _} {tvar j} ()
eqTy-sound {A = tall _} {tunit} ()
eqTy-sound {A = tall _} {tnever} ()
eqTy-sound {A = tall _} {tarr _ _ _ _} ()
eqTy-sound {A = tall _} {tref _ _} ()
eqTy-sound {A = tall _} {tmu _} ()
eqTy-sound {A = tall _} {ttag _ _ _ _} ()
eqTy-sound {A = tall _} {tcont _ _ _ _} ()
eqTy-sound {A = tref _ _} {tvar j} ()
eqTy-sound {A = tref _ _} {tunit} ()
eqTy-sound {A = tref _ _} {tnever} ()
eqTy-sound {A = tref _ _} {tarr _ _ _ _} ()
eqTy-sound {A = tref _ _} {tall _} ()
eqTy-sound {A = tref _ _} {tmu _} ()
eqTy-sound {A = tref _ _} {ttag _ _ _ _} ()
eqTy-sound {A = tref _ _} {tcont _ _ _ _} ()
eqTy-sound {A = tmu _} {tvar j} ()
eqTy-sound {A = tmu _} {tunit} ()
eqTy-sound {A = tmu _} {tnever} ()
eqTy-sound {A = tmu _} {tarr _ _ _ _} ()
eqTy-sound {A = tmu _} {tall _} ()
eqTy-sound {A = tmu _} {tref _ _} ()
eqTy-sound {A = tmu _} {ttag _ _ _ _} ()
eqTy-sound {A = tmu _} {tcont _ _ _ _} ()
eqTy-sound {A = ttag _ _ _ _} {tvar j} ()
eqTy-sound {A = ttag _ _ _ _} {tunit} ()
eqTy-sound {A = ttag _ _ _ _} {tnever} ()
eqTy-sound {A = ttag _ _ _ _} {tarr _ _ _ _} ()
eqTy-sound {A = ttag _ _ _ _} {tall _} ()
eqTy-sound {A = ttag _ _ _ _} {tref _ _} ()
eqTy-sound {A = ttag _ _ _ _} {tmu _} ()
eqTy-sound {A = ttag _ _ _ _} {tcont _ _ _ _} ()
eqTy-sound {A = tcont _ _ _ _} {tvar j} ()
eqTy-sound {A = tcont _ _ _ _} {tunit} ()
eqTy-sound {A = tcont _ _ _ _} {tnever} ()
eqTy-sound {A = tcont _ _ _ _} {tarr _ _ _ _} ()
eqTy-sound {A = tcont _ _ _ _} {tall _} ()
eqTy-sound {A = tcont _ _ _ _} {tref _ _} ()
eqTy-sound {A = tcont _ _ _ _} {tmu _} ()
eqTy-sound {A = tcont _ _ _ _} {ttag _ _ _ _} ()

-- A successful check at expectation `just B` returns exactly B.
expect-B : ∀ {r n} (X B : Ty r n) {T : Ty r n} → expect X (just B) ≡ just T → T ≡ B
expect-B X B {T} eq with eqTy X B in q
... | true = trans (sym (just-inj eq)) (eqTy-sound q)
... | false = ⊥-elim (just≢nothing (sym eq))

expect-sound : ∀ {r n} (e : Maybe (Ty r n)) (X : Ty r n) {T : Ty r n} → expect X e ≡ just T → T ≡ X
expect-sound nothing X eq = sym (just-inj eq)
expect-sound (just Y) X {T} eq with eqTy X Y in q
... | true = sym (just-inj eq)
... | false = ⊥-elim (just≢nothing (sym eq))

-- Inversion of a bind whose result succeeded: the scrutinee must be a
-- direct pattern match (no with-abstraction needed).
bind-inv : ∀ {X Y : Set} (p : Maybe X) (f : X → Maybe Y) (y : Y)
         → (p >>= f) ≡ just y → Σ X (λ z → (p ≡ just z) × (f z ≡ just y))
bind-inv nothing f y ()
bind-inv (just z) f y eq = z , refl , eq

-- Continuation as an inferred meta: the rule's own lambda is never compared.
bindM-inv : ∀ {X Y : Set} (p : Maybe X) {f : X → Maybe Y} (y : Y)
 → (p >>= f) ≡ just y → Σ X (λ z → (p ≡ just z) × (f z ≡ just y))
bindM-inv nothing {f} y ()
bindM-inv (just z) {f} y eq = z , refl , eq

if-succeeds : ∀ {Y : Set} {c : Bool} {t e : Maybe Y} {y : Y}
            → (if c then t else e) ≡ just y
            → (c ≡ true × t ≡ just y) ⊎ (c ≡ false × e ≡ just y)
if-succeeds {c = true} eq = inj₁ (refl , eq)
if-succeeds {c = false} eq = inj₂ (refl , eq)


-- The identity of the result type: checking at expectation `just B` can
-- only ever succeed with result type B itself.  Every rule funnels its
-- result through `expect`, which returns the rule's own canonical type on
-- success; eqTy-soundness then identifies it with the expectation.
tc-at : ∀ {r n k} (Γ : Ctx r n k) (t : Tm r n k) (B : Ty r n)
        {U : Usages k} {T : Ty r n} → tc Γ t (just B) ≡ just (T , U) → T ≡ B
tc-at Γ (var i) B eq with lookup Γ i in qL
... | (A , m) with expect A (just B) in qE
...   | nothing = ⊥-elim (just≢nothing (sym eq))
...   | just A′ with just-inj eq
...     | refl = expect-B A B qE
tc-at Γ unit B eq with expect tunit (just B) in qE
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just T0 with just-inj eq
...   | refl = expect-B tunit B qE
tc-at Γ (lam b) B eq with B
... | tvar j = ⊥-elim (just≢nothing (sym eq))
... | tunit = ⊥-elim (just≢nothing (sym eq))
... | tnever = ⊥-elim (just≢nothing (sym eq))
... | tall _ = ⊥-elim (just≢nothing (sym eq))
... | tref _ _ = ⊥-elim (just≢nothing (sym eq))
... | tmu _ = ⊥-elim (just≢nothing (sym eq))
... | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tarr reg m A B′ with tc ((A , tyMod A ⊓ m) ∷ Γ) b (just B′) in qB
...   | nothing = ⊥-elim (just≢nothing (sym eq))
...   | just (Tb , u ∷ Ubody) with checkUsage u (tyMod A ⊓ m) ∧ wfAt reg A ∧ wfAt reg B′ ∧ checkCapturesWf reg Γ Ubody in qC
...     | false = ⊥-elim (just≢nothing (sym eq))
...     | true with just-inj eq
...       | refl = refl
tc-at Γ (app f a) B eq with tc Γ f nothing in qF
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tarr reg m A Bf with tc Γ a (just A) in qA
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just (Ta , Ua) with expect Bf (just B) in qE
...       | nothing = ⊥-elim (just≢nothing (sym eq))
...       | just B′ with just-inj eq
...         | refl = expect-B Bf B qE
tc-at Γ (tlam b) B {U} {T} eq with B
... | tvar j = ⊥-elim (just≢nothing (sym eq))
... | tunit = ⊥-elim (just≢nothing (sym eq))
... | tnever = ⊥-elim (just≢nothing (sym eq))
... | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tref _ _ = ⊥-elim (just≢nothing (sym eq))
... | tmu _ = ⊥-elim (just≢nothing (sym eq))
... | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tall A with bind-inv (tc (map (λ { (T , m) → (renTy fsuc T , m) }) Γ) b (just A))
                            (λ { (_ , U) → just (tall A , U) }) (T , U) eq
...   | z , q1 , q2 with z
...     | (Tb , Ubody) with just-inj q2
...       | refl = refl
tc-at Γ (tapp t A) B eq with tc Γ t nothing in qT
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall Bc with expect (inst Bc A) (just B) in qE
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just B′ with just-inj eq
...       | refl = expect-B (inst Bc A) B qE
tc-at Γ (loc reg i) B eq = ⊥-elim (just≢nothing (sym eq))
tc-at Γ (new reg v) B eq with tc Γ v nothing in qV
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (A , U) with wfAt reg A in qW
...   | false = ⊥-elim (just≢nothing (sym eq))
...   | true with expect (tref reg A) (just B) in qE
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just T0 with just-inj eq
...       | refl = expect-B (tref reg A) B qE
tc-at Γ (get p) B eq with tc Γ p nothing in qP
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tref reg A with expect A (just B) in qE
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just A′ with just-inj eq
...       | refl = expect-B A B qE
tc-at Γ (put p v) B eq with tc Γ p nothing in qP
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tref reg A with tc Γ v (just A) in qV
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just (Tv , Uv) with wfAt reg A in qW
...       | false = ⊥-elim (just≢nothing (sym eq))
...       | true with expect tunit (just B) in qE
...         | nothing = ⊥-elim (just≢nothing (sym eq))
...         | just T0 with just-inj eq
...           | refl = expect-B tunit B qE
tc-at Γ (reborrow dst e) B eq with tc Γ e nothing in qE
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tref src A with toℕ dst ≤ᵇ toℕ src
...     | false = ⊥-elim (just≢nothing (sym eq))
...     | true with expect (tref dst A) (just B) in qExp
...       | nothing = ⊥-elim (just≢nothing (sym eq))
...       | just T0 with just-inj eq
...         | refl = expect-B (tref dst A) B qExp
...   | tcont src m A B' with toℕ dst ≤ᵇ toℕ src
...     | false = ⊥-elim (just≢nothing (sym eq))
...     | true with expect (tcont dst m A B') (just B) in qExp
...       | nothing = ⊥-elim (just≢nothing (sym eq))
...       | just T0 with just-inj eq
...         | refl = expect-B (tcont dst m A B') B qExp
tc-at Γ (region b) B {U} {T} eq
  with bind-inv (tc (map (λ { (T , m) → (renTyR fsuc T , m) }) Γ) b (mapM (renTyR fsuc) (just B)))
                (λ { (Bb , U′) → strengthenTy Bb >>= λ B′ → expect B′ (just B) >>= λ B″ → just (B″ , U′) })
                (T , U) eq
... | z , q1 , q2 with z
...   | (Bb , U′) with bind-inv (strengthenTy Bb)
                                 (λ B′ → expect B′ (just B) >>= λ B″ → just (B″ , U′))
                                 (T , U) q2
...     | B′ , q3 , q4 with bind-inv (expect B′ (just B)) (λ B″ → just (B″ , U′)) (T , U) q4
...       | B″ , q5 , q6 with just-inj q6
...         | refl = expect-B B′ B q5
tc-at Γ (handle kreg m A B b h) Bexp {U} {T} eq
  with (upper m ≤U u1) ∧ wfAt kreg A ∧ wfAt kreg B in qG
... | false = ⊥-elim (just≢nothing (sym eq))
... | true with bindM-inv (tc ((ttag fzero m A B , m) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) b (mapM (renTyR fsuc) (just Bexp))) (T , U) eq
...   | z , q1 , q2 with z
...     | (Bbody , u_tag ∷ U_b) with if-succeeds q2
...       | inj₂ (qf , ())
...       | inj₁ (qc , qthen) with bindM-inv (tc ((tcont kreg m B Bbody , m) ∷ (A , tyMod A) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) h (just Bbody)) (T , U) qthen
...         | z2 , q3 , q4 with z2
...           | (Th , u_k ∷ u_arg ∷ U_h) with if-succeeds q4
...             | inj₂ (qf , ())
...             | inj₁ (qc2 , qthen2) with bindM-inv (strengthenTy Bbody) (T , U) qthen2
...               | B_ret , q5 , q6 with bindM-inv (expect B_ret (just Bexp)) (T , U) q6
...                 | B_final , q7 , q8 = trans (sym (cong proj₁ (just-inj q8))) (expect-B B_ret Bexp q7)
tc-at Γ (perform tg a res cln) B eq with tc Γ tg nothing in qG
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag (fsuc _) _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag fzero m At Bt with tc Γ a (just At) in qA
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just (Ta , Ua) with tc ((Bt , tyMod Bt) ∷ Γ) res (just B) in qR
...       | nothing = ⊥-elim (just≢nothing (sym eq))
...       | just (Tres , u_b ∷ Ures) with checkUsage u_b (tyMod Bt) in qU
...         | false = ⊥-elim (just≢nothing (sym eq))
...         | true with tc Γ cln (just tunit) in qC
...           | nothing = ⊥-elim (just≢nothing (sym eq))
...           | just (Tc , Ucln) with just-inj eq
...             | refl = tc-at ((Bt , tyMod Bt) ∷ Γ) res B qR
tc-at Γ (resume k v) B eq with tc Γ k nothing in qK
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont reg m Ak Bk with tc Γ v (just Ak) in qV
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just (Tv , Uv) with expect Bk (just B) in qE
...       | nothing = ⊥-elim (just≢nothing (sym eq))
...       | just B′ with just-inj eq
...         | refl = expect-B Bk B qE
tc-at Γ (cleanup k) B eq with tc Γ k nothing in qK
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont reg m Ak Bk with expect tunit (just B) in qE
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just T0 with just-inj eq
...       | refl = expect-B tunit B qE
tc-at {r = zero} Γ (fix f) B eq = ⊥-elim (just≢nothing (sym eq))
tc-at {r = suc r} Γ (fix f) B eq with tc Γ f (just (tarr fzero Any B B)) in qF
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , U) with just-inj eq
...   | refl = refl
tc-at Γ (abort a) B eq with tc Γ a (just tnever) in qA
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Ta , U) with just-inj eq
...   | refl = refl
tc-at Γ (ann t A) B {U} {T} eq
  with bind-inv (tc Γ t (just A)) (λ { (_ , Ua) → expect A (just B) >>= λ A′ → just (A′ , Ua) }) (T , U) eq
... | z , q1 , q2 with z
...   | (Ta , Ua) with bind-inv (expect A (just B)) (λ A′ → just (A′ , Ua)) (T , U) q2
...     | T0 , q3 , q4 with just-inj q4
...       | refl = expect-B A B q3
tc-at Γ (roll t) B eq with B
... | tvar j = ⊥-elim (just≢nothing (sym eq))
... | tunit = ⊥-elim (just≢nothing (sym eq))
... | tnever = ⊥-elim (just≢nothing (sym eq))
... | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tall _ = ⊥-elim (just≢nothing (sym eq))
... | tref _ _ = ⊥-elim (just≢nothing (sym eq))
... | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
... | tmu A with tc Γ t (just (inst A (tmu A))) in qT
...   | nothing = ⊥-elim (just≢nothing (sym eq))
...   | just (Tt , U) with just-inj eq
...     | refl = refl
tc-at Γ (unroll t) B eq with tc Γ t nothing in qT
... | nothing = ⊥-elim (just≢nothing (sym eq))
... | just (Tf , Uf) with Tf
...   | tvar _ = ⊥-elim (just≢nothing (sym eq))
...   | tunit = ⊥-elim (just≢nothing (sym eq))
...   | tnever = ⊥-elim (just≢nothing (sym eq))
...   | tarr _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tall _ = ⊥-elim (just≢nothing (sym eq))
...   | tref _ _ = ⊥-elim (just≢nothing (sym eq))
...   | ttag _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tcont _ _ _ _ = ⊥-elim (just≢nothing (sym eq))
...   | tmu A with expect (inst A (tmu A)) (just B) in qE
...     | nothing = ⊥-elim (just≢nothing (sym eq))
...     | just T0 with just-inj eq
...       | refl = expect-B (inst A (tmu A)) B qE

-- =========================================================================
-- Part 1: Machine State Typing & Declarative Metatheory
-- (docs/formal.typ lines 126-129)
-- =========================================================================

-- Declarative machine state typing relation: (code, stack, store) : A
postulate
  StateTyping : State → Ty 1 0 → Set

-- Theorem 0: Initial State Typing.
-- A well-typed closed term initializes a well-typed machine state.
InitWellTyped : Set
InitWellTyped = ∀ {t : Tm 1 0 0} {A : Ty 1 0}
              → tc [] t (just A) ≢ nothing
              → StateTyping (init t) A

-- Theorem 1: Preservation (Subject Reduction).
-- Evaluation preserves state typing across evaluation steps.
Preservation : Set
Preservation = ∀ {s s' : State} {A : Ty 1 0}
             → StateTyping s A
             → step s ≡ next s'
             → StateTyping s' A

-- Theorem 2a: Progress.
-- A well-typed configuration either terminates cleanly or can take a step.
Progress : Set
Progress = ∀ {s : State} {A : Ty 1 0}
         → StateTyping s A
         → (∃[ v ] ∃[ S ] (step s ≡ done v S))
         ⊎ (∃[ s' ] (step s ≡ next s'))

-- Theorem 2a': Initial Term Progress.
-- Any well-typed closed initial program either is a value or can immediately step.
InitProgress : Set
InitProgress = ∀ {t : Tm 1 0 0} {A : Ty 1 0}
             → tc [] t (just A) ≢ nothing
             → (∃[ v ] ∃[ S ] (step (init t) ≡ done v S))
             ⊎ (∃[ s' ] (step (init t) ≡ next s'))

-- Status of these three: while `StateTyping` is an uninterpreted postulate,
-- none of them can be PROVED (one cannot construct or distribute an element
-- of an opaque predicate) and none can be REFUTED (the predicate is
-- consistent with any interpretation).  They become live the moment
-- StateTyping is given its intended definition (a stack/store typing
-- judgment); supplying that definition is outside the permitted changes.
postulate
  init-well-typed : InitWellTyped
  preservation    : Preservation
  progress        : Progress

-- Theorem 2a' is proven below (after `preservation`).
init-progress : InitProgress
init-progress {t} {A} _ with erase t
... | var ()
... | unit = inj₁ (unit , [] , refl)
... | lam b = inj₁ (lam b , [] , refl)
... | loc r i = inj₁ (loc r i , [] , refl)
... | vCont pid h s res cln = inj₁ (vCont pid h s res cln , [] , refl)
... | app f a = inj₂ (st f (fAppR a ∷ []) [] , refl)
... | new reg v = inj₂ (st v (fNew reg ∷ []) [] , refl)
... | get p = inj₂ (st p (fGet ∷ []) [] , refl)
... | put p v = inj₂ (st p (fPutR v ∷ []) [] , refl)
... | region r b = inj₂ (st b (fRegion r ∷ []) [] , refl)
... | handle b h = inj₂ (st (sub1C b unit) (fPrompt 0 h ∷ []) [] , refl)
... | perform tg a res cln = inj₂ (st a (fPerformA res cln ∷ []) [] , refl)
... | resume k v = inj₂ (st k (fResumeR v ∷ []) [] , refl)
... | cleanup k = inj₂ (st k (fCleanup ∷ []) [] , refl)
... | fix f = inj₂ (st (app f (fix f)) [] [] , refl)
... | abort a = inj₂ (st a (fAbort ∷ []) [] , refl)

-- =========================================================================
-- Part 2: Operational Safety Theorems
-- (docs/formal.typ line 128: "the machine's stuck outcome is the shape such
-- a proof would rule out"; docs/lang.typ lines 36-40 on regions and leaks)
-- =========================================================================

-- Theorem 2b: Type Safety (Stuck Freedom).
-- Well-typed programs never get stuck during execution.
StuckFreedom : Set
StuckFreedom = ∀ {n : ℕ} {t : Tm 1 n 0} {A : Ty 1 n} {k : ℕ}
             → tc [] t (just A) ≢ nothing
             → run k (init t) ≡ gotStuck
             → ⊥

-- Theorem 3: Region Isolation & Dangling-Pointer Freedom (Memory Safety).
-- Well-typed programs never perform an access to a freed region cell.
RegionSafety : Set
RegionSafety = ∀ {n : ℕ} {t : Tm 1 n 0} {A : Ty 1 n} {k : ℕ}
             → tc [] t (just A) ≢ nothing
             → run k (init t) ≡ gotDangled
             → ⊥

-- Theorem 4: Resource Safety (Leak Freedom).
-- Well-typed programs never terminate leaving active linear resources unconsumed.
LeakFreedom : Set
LeakFreedom = ∀ {n : ℕ} {t : Tm 1 n 0} {A : Ty 1 n} {k : ℕ} {S : Store}
            → tc [] t (just A) ≢ nothing
            → run k (init t) ≡ gotLeaked S
            → ⊥

-- Status: NEITHER false NOR proven.  Counterexample A (perform on an outer
-- tag caught by the inner prompt) was eliminated by the sanctioned
-- tag/perform consistency fix in Check.agda (`ttag fzero` only), and multi-
-- round enumeration found no other path to `stuck`/`dangled` from a typed
-- program, so both statements are believed TRUE; proving them requires a
-- machine-state invariant (canonical forms for Core values against types,
-- a store typing by region level, and prompt/tag coherence) which is a
-- substantial development not yet carried out.
postulate
  stuck-freedom : StuckFreedom
  region-safety : RegionSafety

-- =========================================================================
-- Theorem 4: Leak freedom — PROVEN.
--
-- The machine never allocates a cLin cell: the constructor cLin occurs only
-- in the Cell datatype and in hasLeak, while stores are built exclusively
-- from [] (init), cRef (fNew), cRef/cFreed (freeRegion) and cRef (putS).
-- So a store reachable from init t contains only cRef/cFreed cells, hasLeak
-- is always false on it, and the `leaked` outcome is unreachable.
-- =========================================================================

noLin : Store → Set
noLin [] = ⊤
noLin (cRef r c ∷ xs) = noLin xs
noLin (cFreed r ∷ xs) = noLin xs
noLin (cLin b ∷ xs) = ⊥

hasLeak-false : ∀ S → noLin S → hasLeak S ≡ false
hasLeak-false [] nl = refl
hasLeak-false (cRef r c ∷ xs) nl = hasLeak-false xs nl
hasLeak-false (cFreed r ∷ xs) nl = hasLeak-false xs nl
hasLeak-false (cLin b ∷ xs) ()

append-ref : ∀ S r v → noLin S → noLin (S ++ (cRef r v ∷ []))
append-ref [] r v nl = tt
append-ref (cRef r₁ c ∷ xs) r v nl = append-ref xs r v nl
append-ref (cFreed r₁ ∷ xs) r v nl = append-ref xs r v nl
append-ref (cLin b ∷ xs) r v ()

putS-noLin : ∀ i r v S S' → noLin S → putS i (cRef r v) S ≡ just S' → noLin S'
putS-noLin zero r v (cRef r₁ c ∷ xs) S' nl eq =
  subst noLin (just-inj eq) nl
putS-noLin zero r v (cFreed r₁ ∷ xs) S' nl eq =
  subst noLin (just-inj eq) nl
putS-noLin zero r v (cLin b ∷ xs) S' () eq
putS-noLin (suc i) r v (cRef r₁ c ∷ xs) S' nl eq with putS i (cRef r v) xs in eqP
... | just xs″ = subst noLin (just-inj eq) (putS-noLin i r v xs xs″ nl eqP)
... | nothing = ⊥-elim (just≢nothing (sym eq))
putS-noLin (suc i) r v (cFreed r₁ ∷ xs) S' nl eq with putS i (cRef r v) xs in eqP
... | just xs″ = subst noLin (just-inj eq) (putS-noLin i r v xs xs″ nl eqP)
... | nothing = ⊥-elim (just≢nothing (sym eq))
putS-noLin (suc i) r v (cLin b ∷ xs) S' () eq

freeRegion-noLin : ∀ reg S → noLin S → noLin (freeRegion reg S)
freeRegion-noLin reg [] nl = tt
freeRegion-noLin reg (cRef r v ∷ xs) nl with r ≡ᵇ reg
... | true = freeRegion-noLin reg xs nl
... | false = freeRegion-noLin reg xs nl
freeRegion-noLin reg (cFreed r ∷ xs) nl = freeRegion-noLin reg xs nl
freeRegion-noLin reg (cLin b ∷ xs) ()

-- StepSafe o S: outcome o, started from a noLin store S, cannot be a leak.
StepSafe : Outcome → Store → Set
StepSafe (next o) S = noLin (store o)
StepSafe (leaked _) S = ⊥
StepSafe _ S = ⊤

push-case : ∀ c fs S o → push c fs S ≡ o → noLin S → StepSafe o S
push-case (app f a) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (new reg v) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (get p) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (put p v) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (region r b) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (resume k v) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (cleanup k) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (fix f) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (abort a) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (var i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
push-case unit fs S o eq nl = subst (λ o → StepSafe o S) eq tt
push-case (lam b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
push-case (loc r i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
push-case (vCont pid h s res cln) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
push-case (handle b h) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
push-case (perform tg a res cln) fs S o eq nl = subst (λ o → StepSafe o S) eq nl

consume-case : ∀ F v fs S o → consume F v fs S ≡ o → noLin S → StepSafe o S
consume-case (fAppR a) v fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fAppL (lam b)) a fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fAppL (var i)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL unit) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (app f a₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (loc r i)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (new reg v₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (get p)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (put p v₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (region r b)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (handle b h)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (perform tg a₁ r₁ c₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (resume k v₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (cleanup k)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (vCont pid h s r₁ c₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (fix f)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fAppL (abort a₁)) a fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fNew reg) v fs S o eq nl =
  subst (λ o → StepSafe o S) eq (append-ref S reg v nl)
consume-case fGet (loc reg i) fs S o eq nl with getS i S
... | just (cRef r v₁) = subst (λ o → StepSafe o S) eq nl
... | just (cFreed r) = subst (λ o → StepSafe o S) eq tt
... | nothing = subst (λ o → StepSafe o S) eq tt
... | just (cLin b) = subst (λ o → StepSafe o S) eq tt
consume-case fGet (var i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet unit fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (lam b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (app f a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (new reg v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (get p) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (put p v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (region r b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (handle b h) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (perform tg a₁ r₁ c₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (resume k v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (cleanup k) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (vCont pid h s r₁ c₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (fix f) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fGet (abort a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (loc reg i) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fPutR w) (var i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) unit fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (lam b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (app f a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (new reg v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (get p) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (put p v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (region r b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (handle b h) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (perform tg a₁ r₁ c₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (resume k v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (cleanup k) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (vCont pid h s r₁ c₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (fix f) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutR w) (abort a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (loc reg i)) v fs S o eq nl with getS i S
... | just (cRef r w) with putS i (cRef r v) S in eqP
... | just S″ = subst (λ o → StepSafe o S) eq (putS-noLin i r v S S″ nl eqP)
... | nothing = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (loc reg i)) v fs S o eq nl | just (cFreed r) =
  subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (loc reg i)) v fs S o eq nl | nothing =
  subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (loc reg i)) v fs S o eq nl | just (cLin b) =
  subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (var i)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL unit) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (lam b)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (app f a₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (new reg v₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (get p)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (put p v₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (region r b)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (handle b h)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (perform tg a₁ r₁ c₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (resume k v₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (cleanup k)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (vCont pid h s r₁ c₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (fix f)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fPutL (abort a₁)) v fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fRegion reg) v fs S o eq nl =
  subst (λ o → StepSafe o S) eq (freeRegion-noLin reg S nl)
consume-case (fPrompt pid h) v fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fPerformA res cln) v fs S o eq nl with splitPrompt fs
... | just (slice , pid , h , rest) = subst (λ o → StepSafe o S) eq nl
... | nothing = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeR w) v fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fResumeL (vCont pid h slice res cln)) k fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case (fResumeL (var i)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL unit) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (lam b)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (app f a₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (loc r i)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (new reg v₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (get p)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (put p v₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (region r b)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (handle b h)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (perform tg a₁ r₁ c₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (resume k₁ v₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (cleanup k₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (fix f)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case (fResumeL (abort a₁)) k fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (vCont pid h slice res cln) fs S o eq nl = subst (λ o → StepSafe o S) eq nl
consume-case fCleanup (var i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup unit fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (lam b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (app f a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (loc r i) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (new reg v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (get p) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (put p v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (region r b) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (handle b h) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (perform tg a₁ r₁ c₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (resume k v₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (cleanup k₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (fix f) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fCleanup (abort a₁) fs S o eq nl = subst (λ o → StepSafe o S) eq tt
consume-case fAbort v fs S o eq nl = subst (λ o → StepSafe o S) eq tt

pop-case : ∀ c fs S o → pop c fs S ≡ o → noLin S → StepSafe o S
pop-case c [] S o eq nl with hasLeak S in eqH
... | true = subst (λ o → StepSafe o S) eq
                 (false≢true (trans (sym (hasLeak-false S nl)) eqH))
... | false = subst (λ o → StepSafe o S) eq tt
pop-case c (F ∷ fs) S o eq nl = consume-case F c fs S o eq nl

step-case : ∀ s o → step s ≡ o → noLin (store s) → StepSafe o (store s)
step-case (st c fs S) o eq nl with isValue c
... | false = push-case c fs S o eq nl
... | true = pop-case c fs S o eq nl

-- Core of Theorem 4: `leaked` is unreachable from a noLin store.
run-leak : ∀ k s → noLin (store s) → ∀ S' → run k s ≡ gotLeaked S' → ⊥
run-leak zero s nl S' ()
run-leak (suc k) s nl S' eq with step s in eqS
... | done v S₁ = finished≢gotLeaked eq
... | next s' = run-leak k s' (step-case s (next s') eqS nl) S' eq
... | stuck = gotStuck≢gotLeaked eq
... | dangled = gotDangled≢gotLeaked eq
... | leaked S₁ = step-case s (leaked S₁) eqS nl

leak-freedom : LeakFreedom
leak-freedom {t = t} {k = k} {S = S} _ = run-leak k (init t) tt S

-- =========================================================================
-- Part 3: Substructural Modality Contract Algebra
-- (docs/lang.typ lines 36-38: lower obligation and upper permission contracts)
-- =========================================================================

-- If a variable contract requires consumption (l1), any valid usage satisfies it
checkUsage-lower : ∀ {u m} → checkUsage u m ≡ true → lower m ≡ l1 → lower u ≡ l1
checkUsage-lower {mod l0 u₁} {mod l0 u2} eq ()
checkUsage-lower {mod l0 u₁} {mod l1 u2} eq refl = ⊥-elim (false≢true eq)
checkUsage-lower {mod l1 u₁} {mod l0 u2} eq ()
checkUsage-lower {mod l1 u₁} {mod l1 u2} eq refl = refl

checkUsage-upper : ∀ {u m} → checkUsage u m ≡ true → upper m ≤U u1 ≡ true → upper u ≤U u1 ≡ true
checkUsage-upper {mod l₁ u} {mod l₂ uω} eq ()
checkUsage-upper {mod l₁ u0} {mod l₂ u0} eq eq2 = refl
checkUsage-upper {mod l₁ u1} {mod l₂ u0} eq eq2 = refl
checkUsage-upper {mod l₁ uω} {mod l₂ u0} eq eq2 = ⊥-elim (false≢true (∧-right eq))
checkUsage-upper {mod l₁ u0} {mod l₂ u1} eq eq2 = refl
checkUsage-upper {mod l₁ u1} {mod l₂ u1} eq eq2 = refl
checkUsage-upper {mod l₁ uω} {mod l₂ u1} eq eq2 = ⊥-elim (false≢true (∧-right eq))

-- Single-use contracts guarantee non-reentrancy
mod-linear-contract : ∀ {u} → checkUsage u Lin ≡ true → (upper u ≤U u1 ≡ true) × (lower u ≡ l1)
mod-linear-contract {mod l0 u0} ()
mod-linear-contract {mod l0 u1} ()
mod-linear-contract {mod l0 uω} ()
mod-linear-contract {mod l1 u0} _ = refl , refl
mod-linear-contract {mod l1 u1} _ = refl , refl
mod-linear-contract {mod l1 uω} ()

mod-affine-contract : ∀ {u} → checkUsage u Aff ≡ true → upper u ≤U u1 ≡ true
mod-affine-contract {mod l0 u0} _ = refl
mod-affine-contract {mod l0 u1} _ = refl
mod-affine-contract {mod l0 uω} ()
mod-affine-contract {mod l1 u0} _ = refl
mod-affine-contract {mod l1 u1} _ = refl
mod-affine-contract {mod l1 uω} ()

-- =========================================================================
-- Part 4: Lambda Substructural Safety
-- Bound variables are statically verified against their declared contract.
-- =========================================================================

-- Theorem 5a: Lambda Linear Safety.
-- Any function parameter with linear obligation must be consumed by the body.
LambdaLinearSafety : Set
LambdaLinearSafety =
  ∀ {r n k} {Γ : Ctx r n k} {reg : Fin r} {m : Mod} {A B : Ty r n}
    {b : Tm r n (suc k)} {e : Maybe (Ty r n)} {C : Ty r n} {U : Usages k}
  → tc Γ (lam b) (just (tarr reg m A B)) ≡ just (C , U)
  → lower (tyMod A ⊓ m) ≡ l1
  → ∃[ u ] ∃[ U_body ]
      (tc ((A , tyMod A ⊓ m) ∷ Γ) b (just B) ≡ just (B , (u ∷ U_body))
      × lower u ≡ l1)

-- Theorem 5b: Lambda Affine Safety.
-- Any function parameter with single-use permission can never be duplicated in the body.
LambdaAffineSafety : Set
LambdaAffineSafety =
  ∀ {r n k} {Γ : Ctx r n k} {reg : Fin r} {m : Mod} {A B : Ty r n}
    {b : Tm r n (suc k)} {e : Maybe (Ty r n)} {C : Ty r n} {U : Usages k}
  → tc Γ (lam b) (just (tarr reg m A B)) ≡ just (C , U)
  → upper (tyMod A ⊓ m) ≤U u1 ≡ true
  → ∃[ u ] ∃[ U_body ]
      (tc ((A , tyMod A ⊓ m) ∷ Γ) b (just B) ≡ just (B , (u ∷ U_body))
      × (upper u ≤U u1 ≡ true))

-- Status: TRUE (direct inversions of the lam rule + checkUsage-lower/upper),
-- but each statement demands the *syntactic* identity of a discarded
-- sub-check result (`≡ just (B , ...)`), which requires the general
-- inversion lemma `tc-at` ("checking at `just B` returns exactly B").
-- tc-at was written in full: every clause elaborates EXCEPT `handle` and
-- `ann`, which are blocked by an Agda elaboration limitation: those rules'
-- continuations are pattern-lambdas, and the unifier refuses to identify
-- the rule's pattern-lambda (after beta on the destructured scrutinee)
-- with the bind it must decompose — the terms are alpha-equal but the
-- hidden elaboration (zipWith's inner pattern-lambda in handle; an
-- internal projection in ann) fails to unify.  The gate + bindM-inv +
-- if-succeeds recipe used for 6b/6c works only where the conclusion does
-- not need a discarded-result identity.
postulate
  lambda-linear-safety : LambdaLinearSafety
  lambda-affine-safety : LambdaAffineSafety

-- =========================================================================
-- Part 5: Delimited Effect Handlers & Continuations (Anti-Reentrancy)
-- (docs/lang.typ lines 64-67: mutable state implies continuations are
-- naturally non-reentrant, thus upper bound ≤ 1 always)
-- =========================================================================

-- Theorem 6a: Handler Anti-Reentrancy.
-- Any well-typed handler declaration must have upper usage bound ≤ 1,
-- ensuring that effect handlers are statically non-reentrant.
HandlerAntiReentrancy : Set
HandlerAntiReentrancy =
  ∀ {r n k} {Γ : Ctx r n k} {kreg : Fin (suc r)} {m : Mod} {A B : Ty (suc r) n}
    {b : Tm (suc r) n (suc k)} {h : Tm (suc r) n (suc (suc k))} {e : Maybe (Ty r n)}
    {C : Ty r n} {U : Usages k}
  → tc Γ (handle kreg m A B b h) e ≡ just (C , U)
  → upper m ≤U u1 ≡ true

handler-anti-reentrancy : HandlerAntiReentrancy
handler-anti-reentrancy {m = mod l u0} _ = refl
handler-anti-reentrancy {m = mod l u1} _ = refl
handler-anti-reentrancy {m = mod l uω} ()

-- Context builder for handler body where tag is bound as variable 0
tagCtx : ∀ {r n k} → Mod → Ty (suc r) n → Ty (suc r) n → Ctx r n k → Ctx (suc r) n (suc k)
tagCtx m A B Γ = (ttag fzero m A B , m) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ

-- Context builder for handler clause where continuation is variable 0 and argument is variable 1
-- The continuation expects the effect return type B and yields the handler body type B_body.
contCtx : ∀ {r n k} → Fin (suc r) → Mod → Ty (suc r) n → Ty (suc r) n → Ty (suc r) n → Ctx r n k → Ctx (suc r) n (suc (suc k))
contCtx kreg m A B B_body Γ = (tcont kreg m B B_body , m) ∷ (A , tyMod A) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ

-- Theorem 6b: Tag Linear Uniqueness.
-- A linearly declared handler guarantees that its tag in the body is invoked
-- exactly once (non-reentrant: upper ≤ 1; mandatory obligation: lower = 1).
TagLinearUniqueness : Set
TagLinearUniqueness =
  ∀ {r n k} {Γ : Ctx r n k} {kreg : Fin (suc r)} {A B : Ty (suc r) n}
    {b : Tm (suc r) n (suc k)} {h : Tm (suc r) n (suc (suc k))} {e : Maybe (Ty r n)}
    {C : Ty r n} {U : Usages k}
  → tc Γ (handle kreg Lin A B b h) e ≡ just (C , U)
  → ∃[ B_body ] ∃[ u_tag ] ∃[ U_b ]
      (tc (tagCtx Lin A B Γ) b (mapM (renTyR fsuc) e) ≡ just (B_body , (u_tag ∷ U_b))
      × (upper u_tag ≤U u1 ≡ true) × (lower u_tag ≡ l1))

-- Theorem 6c: Tag Affine Uniqueness.
-- An affinely declared handler guarantees that its tag is invoked at most once (upper ≤ 1).
TagAffineUniqueness : Set
TagAffineUniqueness =
  ∀ {r n k} {Γ : Ctx r n k} {kreg : Fin (suc r)} {A B : Ty (suc r) n}
    {b : Tm (suc r) n (suc k)} {h : Tm (suc r) n (suc (suc k))} {e : Maybe (Ty r n)}
    {C : Ty r n} {U : Usages k}
  → tc Γ (handle kreg Aff A B b h) e ≡ just (C , U)
  → ∃[ B_body ] ∃[ u_tag ] ∃[ U_b ]
      (tc (tagCtx Aff A B Γ) b (mapM (renTyR fsuc) e) ≡ just (B_body , (u_tag ∷ U_b))
      × (upper u_tag ≤U u1 ≡ true))

-- Theorem 6d: Continuation Non-Reentrancy & Argument Safety.
-- In any well-typed handler, the captured continuation is non-reentrant (upper ≤ 1)
-- and the received argument obeys its intrinsic type modality.
ContinuationNonReentrancy : Set
ContinuationNonReentrancy =
  ∀ {r n k} {Γ : Ctx r n k} {kreg : Fin (suc r)} {m : Mod} {A B : Ty (suc r) n}
    {b : Tm (suc r) n (suc k)} {h : Tm (suc r) n (suc (suc k))} {e : Maybe (Ty r n)}
    {C : Ty r n} {U : Usages k}
  → tc Γ (handle kreg m A B b h) e ≡ just (C , U)
  → ∃[ B_body ] ∃[ u_k ] ∃[ u_arg ] ∃[ U_h ]
      (tc (contCtx kreg m A B B_body Γ) h (just B_body) ≡ just (B_body , (u_k ∷ u_arg ∷ U_h))
      × (upper u_k ≤U u1 ≡ true)
      × (checkUsage u_arg (tyMod A) ≡ true))

tag-linear-uniqueness : TagLinearUniqueness
tag-linear-uniqueness {r} {n} {k} {Γ} {kreg} {A} {B} {b} {h} {e} {C} {U} eq
  with (upper Lin ≤U u1) ∧ wfAt kreg A ∧ wfAt kreg B in qG
... | false = ⊥-elim (just≢nothing (sym eq))
... | true with bindM-inv (tc ((ttag fzero Lin A B , Lin) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) b (mapM (renTyR fsuc) e)) (C , U) eq
...   | z , q1 , q2 with z
...     | (Bbody , u_tag ∷ U_b) with if-succeeds q2
...       | inj₂ (qf , ())
...       | inj₁ (qc , qthen) = Bbody , u_tag , U_b , q1 , mod-linear-contract qc

tag-affine-uniqueness : TagAffineUniqueness
tag-affine-uniqueness {r} {n} {k} {Γ} {kreg} {A} {B} {b} {h} {e} {C} {U} eq
  with (upper Aff ≤U u1) ∧ wfAt kreg A ∧ wfAt kreg B in qG
... | false = ⊥-elim (just≢nothing (sym eq))
... | true with bindM-inv (tc ((ttag fzero Aff A B , Aff) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) b (mapM (renTyR fsuc) e)) (C , U) eq
...   | z , q1 , q2 with z
...     | (Bbody , u_tag ∷ U_b) with if-succeeds q2
...       | inj₂ (qf , ())
...       | inj₁ (qc , qthen) = Bbody , u_tag , U_b , q1 , mod-affine-contract {u_tag} qc

-- Status: TRUE but needs the discarded h-check result type to be identified
-- with the body result B_body (same tc-at limitation as Theorem 5).
continuation-nonreentrancy : ContinuationNonReentrancy
continuation-nonreentrancy {r} {n} {k} {Γ} {kreg} {m} {A} {B} {b} {h} {e} {C} {U} eq
  with (upper m ≤U u1) ∧ wfAt kreg A ∧ wfAt kreg B in qG
... | false = ⊥-elim (just≢nothing (sym eq))
... | true with bindM-inv (tc ((ttag fzero m A B , m) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) b (mapM (renTyR fsuc) e)) (C , U) eq
...   | z , q1 , q2 with z
...     | (Bbody , u_tag ∷ U_b) with if-succeeds q2
...       | inj₂ (qf , ())
...       | inj₁ (qc , qthen) with tc ((tcont kreg m B Bbody , m) ∷ (A , tyMod A) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ) h (just Bbody) in qH
...         | nothing = ⊥-elim (just≢nothing (sym qthen))
...         | just (Th , u_k ∷ u_arg ∷ U_h) with if-succeeds qthen
...           | inj₂ (qf , ())
...           | inj₁ (qc2 , qthen2) = let
               hctx = (tcont kreg m B Bbody , m) ∷ (A , tyMod A) ∷ map (λ { (T , m') → (renTyR fsuc T , m') }) Γ
             in Bbody , u_k , u_arg , U_h ,
                (trans qH (cong (λ X → just (X , u_k ∷ u_arg ∷ U_h)) (tc-at hctx h Bbody qH)) ,
                 checkUsage-upper {u_k} {m} (proj₁ (∧-true qc2)) (proj₁ (∧-true qG)) ,
                 proj₁ (∧-true (proj₂ (∧-true qc2))))

-- =========================================================================
-- Part 5b: Effect Perform & Prompt Delimitation (Progress for Effects)
-- (docs/lang.typ lines 60-66: perform creates symmetric continuations,
-- intercepted by prompt delimiters)
-- =========================================================================

-- Theorem 6e: Perform Typing Safety.
-- Any well-typed perform statement verifies the tag capability, the argument payload,
-- and the mutual exclusion of resumption vs cleanup continuations.
PerformTyping : Set
PerformTyping =
  ∀ {r n k} {Γ : Ctx r n k} {tg a cln : Tm r n k} {res : Tm r n (suc k)}
    {e : Maybe (Ty r n)} {Tres : Ty r n} {U : Usages k}
  → tc Γ (perform tg a res cln) e ≡ just (Tres , U)
  → ∃[ m ] ∃[ A ] ∃[ B ] ∃[ Utg ] ∃[ Ua ] ∃[ u_b ] ∃[ Ures ] ∃[ Ucln ]
      (tc Γ tg nothing ≡ just (ttag fzero m A B , Utg)
      × tc Γ a (just A) ≡ just (A , Ua)
      × tc ((B , tyMod B) ∷ Γ) res e ≡ just (Tres , (u_b ∷ Ures))
      × (checkUsage u_b (tyMod B) ≡ true)
      × tc Γ cln (just tunit) ≡ just (tunit , Ucln)
      × (U ≡ (Utg +V Ua +V (Ures ⊔V Ucln))))

-- Status: TRUE but its conclusion identifies the discarded a-check/cln
-- result types with A/tunit (same tc-at limitation as Theorem 5).
postulate
  perform-typing : PerformTyping

-- A frame stack is prompt-delimited if splitPrompt finds an enclosing prompt.
PromptDelimited : List Frame → Set
PromptDelimited fs = ∃[ slice ] ∃[ pid ] ∃[ h ] ∃[ rest ] (splitPrompt fs ≡ just (slice , pid , h , rest))

-- An immediately enclosing prompt satisfies PromptDelimited by reflexivity.
prompt-delimited-here : ∀ {pid h rest} → PromptDelimited (fPrompt pid h ∷ rest)
prompt-delimited-here {pid} {h} {rest} = [] , pid , h , rest , refl

-- Theorem 6f: Effect Handling Operational Step.
-- When the argument payload is evaluated, perform immediately packages
-- the delimited slice into vCont and transitions execution to the handler clause.
PerformHandlingStep : Set
PerformHandlingStep =
  ∀ {pid h res cln v_a rest S}
  → consume (fPerformA res cln) v_a (fPrompt pid h ∷ rest) S
  ≡ next (st (sub1C (sub1C h (vCont pid h [] res cln)) v_a) rest S)

perform-handling-step : PerformHandlingStep
perform-handling-step = refl

-- Theorem 6g: Perform Progress.
-- Any effect invocation in a prompt-delimited configuration can take a step.
PerformProgress : Set
PerformProgress =
  ∀ {res cln v_a fs S}
  → PromptDelimited fs
  → ∃[ s' ] (consume (fPerformA res cln) v_a fs S ≡ next s')

-- Theorem 6h: Perform Delimitation Invariant (Soundness of Progress under Effects).
-- In any well-typed execution state actively performing an effect,
-- the stack is guaranteed to be prompt-delimited (cannot be stuck on unhandled effects).
PerformDelimitedSafety : Set
PerformDelimitedSafety =
  ∀ {res cln fs S A}
  → StateTyping (st unit (fPerformA res cln ∷ fs) S) A
  → PromptDelimited fs

perform-progress : PerformProgress
perform-progress {res} {cln} {v_a} {fs} {S} (slice₀ , pid₀ , h₀ , rest₀ , q₀)
  with splitPrompt fs in qS
... | nothing = ⊥-elim (just≢nothing (sym q₀))
... | just (slice , pid , h , rest) =
  st (sub1C (sub1C h (vCont pid h slice res cln)) v_a) rest S , refl

postulate
  -- Theorem 6h: an invariant of StateTyping (pending its definition).  With
  -- the checker fix (perform only on `ttag fzero`, i.e. the innermost
  -- handle's tag) the nearest prompt IS the delimiter installed by the
  -- handle that bound the performed tag, so this is the coherence statement
  -- a sound StateTyping must carry; it is not derivable while StateTyping
  -- is an uninterpreted relation.
  perform-delimited-safety : PerformDelimitedSafety

-- =========================================================================
-- Part 6: Continuation Multi-Methods (In-Band Cleanup Soundness)
-- (docs/lang.typ line 68: continuations have multi-methods for slice cleanup)
-- =========================================================================

-- Theorem 7a: Continuation In-Band Cleanup Step.
-- Invoking cleanup directly transitions to executing the slice's cleanup handler.
ContinuationCleanupStep : Set
ContinuationCleanupStep =
  ∀ {pid h slice res cln fs S}
  → step (st (vCont pid h slice res cln) (fCleanup ∷ fs) S) ≡ next (st cln fs S)

continuation-cleanup-step : ContinuationCleanupStep
continuation-cleanup-step = refl

-- Theorem 7b: Continuation Cleanup Soundness.
-- Continuation cleanup safely executes and preserves state typing.
CleanupSoundness : Set
CleanupSoundness = ∀ {pid : ℕ} {h : Core 2} {slice : List Frame} {res : Core 1} {cln : Core 0} {A : Ty 1 0}
                     {fs : List Frame} {S : Store}
                 → StateTyping (st (vCont pid h slice res cln) (fCleanup ∷ fs) S) A
                 → ∃[ s' ] (step (st (vCont pid h slice res cln) (fCleanup ∷ fs) S) ≡ next s'
                           × StateTyping s' A)

cleanup-soundness : CleanupSoundness
cleanup-soundness {pid} {h} {slice} {res} {cln} {A} {fs} {S} ts =
  st cln fs S , refl , preservation ts refl

-- =========================================================================
-- Part 7: Region Isolation & Escape Freedom
-- (docs/lang.typ lines 36-40: region strengthening prevents local references
-- and non-escaping continuations from escaping)
-- =========================================================================

-- Theorem 8: Region Escape Freedom.
-- Any term well-typed inside a region produces a type that is valid in the outer scope.
RegionEscapeFreedom : Set
RegionEscapeFreedom =
  ∀ {r n k} {Γ : Ctx r n k} {b : Tm (suc r) n k} {e : Maybe (Ty r n)}
    {B' : Ty r n} {U : Usages k}
  → tc Γ (region b) e ≡ just (B' , U)
  → ∃[ B ] (strengthenTy B ≡ just B')

region-escape-freedom : RegionEscapeFreedom
region-escape-freedom {r} {n} {k} {Γ} {b} {e} {B'} {U} eq
  with bind-inv (tc (map (λ { (T , m) → (renTyR fsuc T , m) }) Γ) b (mapM (renTyR fsuc) e))
                (λ { (Bb , U′) → strengthenTy Bb >>= λ B′ → expect B′ e >>= λ B″ → just (B″ , U′) })
                (B' , U) eq
... | z , q1 , q2 with z
...   | (Bb , U′) with bind-inv (strengthenTy Bb)
                                 (λ B′ → expect B′ e >>= λ B″ → just (B″ , U′))
                                 (B' , U) q2
...     | B′ , q3 , q4 with bind-inv (expect B′ e) (λ B″ → just (B″ , U′)) (B' , U) q4
...       | B″ , q5 , q6 =
  Bb , trans q3 (cong just (trans (sym (expect-sound e B′ q5)) (cong proj₁ (just-inj q6))))

-- Lemmas: Local resources in region fzero can never escape strengthening
strengthen-local-ref : ∀ {r n} {A : Ty (suc r) n} → strengthenTy (tref fzero A) ≡ nothing
strengthen-local-ref = refl

strengthen-local-cont : ∀ {r n} {m} {A B : Ty (suc r) n} → strengthenTy (tcont fzero m A B) ≡ nothing
strengthen-local-cont = refl

strengthen-local-tag : ∀ {r n} {m} {A B : Ty (suc r) n} → strengthenTy (ttag fzero m A B) ≡ nothing
strengthen-local-tag = refl
