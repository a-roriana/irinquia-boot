module Machine where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using (List; []; _∷_; length; _++_; any)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Syntax

data Core (m : ℕ) : Set

C = Core 0

data Frame : Set

data Core m where
  var     : Fin m → Core m
  unit    : Core m
  lam     : Core (suc m) → Core m
  app     : Core m → Core m → Core m
  loc     : ℕ → ℕ → Core m              -- (reg, index)
  new     : ℕ → Core m → Core m         -- new in region
  get     : Core m → Core m
  put     : Core m → Core m → Core m
  region  : ℕ → Core m → Core m
  handle  : Core (suc m) → Core (suc (suc m)) → Core m
  perform : Core m → Core m → Core (suc m) → Core m → Core m
  resume  : Core m → Core m → Core m
  cleanup : Core m → Core m
  -- Reified continuation value: prompt id, handler clause, captured stack slice, resume body, and cleanup body
  vCont   : ℕ → Core 2 → List Frame → Core 1 → Core 0 → Core m
  fix     : Core m → Core m
  abort   : Core m → Core m

erase : ∀ {r n m} → Tm r n m → Core m
erase (var i) = var i
erase unit = unit
erase (lam b) = lam (erase b)
erase (app f a) = app (erase f) (erase a)
erase (tlam b) = erase b
erase (tapp t A) = erase t
erase (rlam bound b) = erase b
erase (rapp t reg) = erase t
erase (loc reg i) = loc (regId reg) i
erase (new reg v) = new (regId reg) (erase v)
erase (get p) = get (erase p)
erase (put p v) = put (erase p) (erase v)
erase {r} (region b) = region r (erase b)
erase (handle reg m A B b h) = handle (erase b) (erase h)
erase (perform tg a res cln) = perform (erase tg) (erase a) (erase res) (erase cln)
erase (resume k v) = resume (erase k) (erase v)
erase (cleanup k) = cleanup (erase k)
erase (fix f) = fix (erase f)
erase (abort a) = abort (erase a)
erase (ann t A) = erase t
erase (roll t) = erase t
erase (unroll t) = erase t
erase (reborrow reg m e) = erase e

renC : ∀ {m m'} → (Fin m → Fin m') → Core m → Core m'
renC ρ (var i) = var (ρ i)
renC ρ unit = unit
renC ρ (lam b) = lam (renC (liftf ρ) b)
renC ρ (app f a) = app (renC ρ f) (renC ρ a)
renC ρ (loc reg i) = loc reg i
renC ρ (new reg v) = new reg (renC ρ v)
renC ρ (get p) = get (renC ρ p)
renC ρ (put p v) = put (renC ρ p) (renC ρ v)
renC ρ (region r b) = region r (renC ρ b)
renC ρ (handle b h) = handle (renC (liftf ρ) b) (renC (liftf (liftf ρ)) h)
renC ρ (perform tg a res cln) = perform (renC ρ tg) (renC ρ a) (renC (liftf ρ) res) (renC ρ cln)
renC ρ (resume k v) = resume (renC ρ k) (renC ρ v)
renC ρ (cleanup k) = cleanup (renC ρ k)
renC ρ (vCont pid h s res cln) = vCont pid h s res cln
renC ρ (fix f) = fix (renC ρ f)
renC ρ (abort a) = abort (renC ρ a)

liftC : ∀ {m m'} → (Fin m → Core m') → Fin (suc m) → Core (suc m')
liftC σ fzero = var fzero
liftC σ (fsuc i) = renC fsuc (σ i)

substC : ∀ {m m'} → (Fin m → Core m') → Core m → Core m'
substC σ (var i) = σ i
substC σ unit = unit
substC σ (lam b) = lam (substC (liftC σ) b)
substC σ (app f a) = app (substC σ f) (substC σ a)
substC σ (loc reg i) = loc reg i
substC σ (new reg v) = new reg (substC σ v)
substC σ (get p) = get (substC σ p)
substC σ (put p v) = put (substC σ p) (substC σ v)
substC σ (region r b) = region r (substC σ b)
substC σ (handle b h) = handle (substC (liftC σ) b) (substC (liftC (liftC σ)) h)
substC σ (perform tg a res cln) = perform (substC σ tg) (substC σ a) (substC (liftC σ) res) (substC σ cln)
substC σ (resume k v) = resume (substC σ k) (substC σ v)
substC σ (cleanup k) = cleanup (substC σ k)
substC σ (vCont pid h s res cln) = vCont pid h s res cln
substC σ (fix f) = fix (substC σ f)
substC σ (abort a) = abort (substC σ a)

sub1C : ∀ {m} → Core (suc m) → Core m → Core m
sub1C b v = substC (λ { fzero → v ; (fsuc i) → var i }) b

isValue : ∀ {m} → Core m → Bool
isValue (var _) = false
isValue unit = true
isValue (lam _) = true
isValue (loc _ _) = true
isValue (vCont _ _ _ _ _) = true
isValue _ = false

-- Storage Cell tracking lifecycle and linear obligations
data Cell : Set where
  cRef   : ℕ → C → Cell         -- Active reference in region
  cFreed : ℕ → Cell             -- Region destroyed (dangling memory)
  cLin   : Bool → Cell          -- Substructural resource: active (true) or consumed (false)

Store = List Cell

data Frame where
  fAppR     : C → Frame
  fAppL     : C → Frame
  fNew      : ℕ → Frame
  fGet      : Frame
  fPutR     : C → Frame
  fPutL     : C → Frame
  fRegion   : ℕ → Frame
  fPrompt   : ℕ → Core 2 → Frame
  fPerformA : Core 1 → Core 0 → Frame
  fResumeR  : C → Frame
  fResumeL  : C → Frame
  fCleanup  : Frame
  fAbort    : Frame

record State : Set where
  constructor st
  field
    code  : C
    stack : List Frame
    store : Store

data Outcome : Set where
  done    : C → Store → Outcome
  next    : State → Outcome
  stuck   : Outcome
  dangled : Outcome             -- Memory error: access to a freed region cell!
  leaked  : Store → Outcome     -- Resource error: linear cell was not consumed!

-- Check if any linear cell remains active at termination
hasLeak : Store → Bool
hasLeak [] = false
hasLeak (cLin true ∷ _) = true
hasLeak (_ ∷ xs) = hasLeak xs

-- Invalidate all reference cells belonging to reg upon region exit
freeRegion : ℕ → Store → Store
freeRegion reg [] = []
freeRegion reg (cRef r v ∷ xs) with r ≡ᵇ reg
... | true = cFreed reg ∷ freeRegion reg xs
... | false = cRef r v ∷ freeRegion reg xs
freeRegion reg (x ∷ xs) = x ∷ freeRegion reg xs

getS : ℕ → Store → Maybe Cell
getS _ [] = nothing
getS zero (x ∷ _) = just x
getS (suc i) (_ ∷ xs) = getS i xs

putS : ℕ → Cell → Store → Maybe Store
putS _ _ [] = nothing
putS zero v (_ ∷ xs) = just (v ∷ xs)
putS (suc i) v (x ∷ xs) = putS i v xs >>= λ xs' → just (x ∷ xs')

-- Delimited stack slicing: splits the stack at the nearest enclosing prompt
splitPrompt : List Frame → Maybe (List Frame × ℕ × Core 2 × List Frame)
splitPrompt [] = nothing
splitPrompt (fPrompt pid h ∷ rest) = just ([] , pid , h , rest)
splitPrompt (F ∷ fs) with splitPrompt fs
... | just (slice , pid , h , rest) = just (F ∷ slice , pid , h , rest)
... | nothing = nothing

push : C → List Frame → Store → Outcome
push (app f a) fs S = next (st f (fAppR a ∷ fs) S)
push (new reg v) fs S = next (st v (fNew reg ∷ fs) S)
push (get p) fs S = next (st p (fGet ∷ fs) S)
push (put p v) fs S = next (st p (fPutR v ∷ fs) S)
push (region r b) fs S = next (st b (fRegion r ∷ fs) S)
-- Handler installation: runs body with tag bound to unit and pushes delimiter prompt
push (handle b h) fs S = next (st (sub1C b unit) (fPrompt 0 h ∷ fs) S)
-- Effect perform: evaluates payload a before slicing the stack
push (perform tg a res cln) fs S = next (st a (fPerformA res cln ∷ fs) S)
push (resume k v) fs S = next (st k (fResumeR v ∷ fs) S)
push (cleanup k) fs S = next (st k (fCleanup ∷ fs) S)
push (fix f) fs S = next (st (app f (fix f)) fs S)
push (abort a) fs S = next (st a (fAbort ∷ fs) S)
push _ _ _ = stuck

asLam : C → Maybe (Core 1)
asLam (lam b) = just b
asLam _       = nothing

asLoc : C → Maybe (ℕ × ℕ)
asLoc (loc reg i) = just (reg , i)
asLoc _           = nothing

asCont : C → Maybe (ℕ × Core 2 × List Frame × Core 1 × Core 0)
asCont (vCont pid h slice res cln) = just (pid , h , slice , res , cln)
asCont _                           = nothing

consume : Frame → C → List Frame → Store → Outcome
consume (fAppR a) v fs S = next (st a (fAppL v ∷ fs) S)
consume (fAppL v) a fs S with asLam v
... | just b  = next (st (sub1C b a) fs S)
... | nothing = stuck

consume (fNew reg) v fs S =
  next (st (loc reg (length S)) fs (S ++ (cRef reg v ∷ [])))

consume fGet p fs S with asLoc p
... | nothing = stuck
... | just (reg , i) with getS i S
...   | just (cRef _ v) = next (st v fs S)
...   | just (cFreed _) = dangled
...   | _               = stuck

consume (fPutR v) p fs S with asLoc p
... | just (reg , i) = next (st v (fPutL (loc reg i) ∷ fs) S)
... | nothing        = stuck

consume (fPutL p) v fs S with asLoc p
... | nothing = stuck
... | just (reg , i) with getS i S
...   | just (cRef r _) with putS i (cRef r v) S
...     | just S' = next (st unit fs S')
...     | nothing = stuck
consume (fPutL p) v fs S | just (reg , i) | just (cFreed _) = dangled
consume (fPutL p) v fs S | just (reg , i) | _               = stuck

-- Region exit: free all cells belonging to this region
consume (fRegion reg) v fs S = next (st v fs (freeRegion reg S))

consume (fPrompt pid h) v fs S = next (st v fs S)

-- Perform effect handling: slices the stack up to the prompt, packages vCont, and jumps to handler
consume (fPerformA res cln) v_a fs S with splitPrompt fs
... | just (slice , pid , h , rest) =
  let k = vCont pid h slice res cln in
  next (st (sub1C (sub1C h k) v_a) rest S)
... | nothing = stuck

-- Continuation resumption: splices the stack slice back, restores prompt, and continues body
consume (fResumeR v) k fs S = next (st v (fResumeL k ∷ fs) S)
consume (fResumeL k) v fs S with asCont k
... | just (pid , h , slice , res , cln) =
  next (st (sub1C res v) (slice ++ (fPrompt pid h ∷ fs)) S)
... | nothing = stuck

-- Continuation cleanup: in-band execution of slice cleanup code, discarding the slice and returning directly to handler
consume fCleanup k fs S with asCont k
... | just (pid , h , slice , res , cln) = next (st cln fs S)
... | nothing = stuck

consume fAbort _ fs S = stuck

pop : C → List Frame → Store → Outcome
pop c [] S with hasLeak S
... | true = leaked S
... | false = done c S
pop c (F ∷ fs) S = consume F c fs S

step : State → Outcome
step (st c fs S) with isValue c
... | false = push c fs S
... | true = pop c fs S

init : ∀ {r n} → Tm r n 0 → State
init t = st (erase t) [] []

data Run : Set where
  finished   : C → Store → Run
  outOfFuel  : Run
  gotStuck   : Run
  gotDangled : Run
  gotLeaked  : Store → Run

run : ℕ → State → Run
run zero _ = outOfFuel
run (suc k) s with step s
... | done v S = finished v S
... | next s' = run k s'
... | stuck = gotStuck
... | dangled = gotDangled
... | leaked S = gotLeaked S
