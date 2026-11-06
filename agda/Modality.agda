module Modality where

data Lower : Set where
  l0 : Lower  -- May be dropped (obligation = 0)
  l1 : Lower  -- Must be consumed (obligation = 1)

data Upper : Set where
  u0 : Upper  -- Erased / unused (permission = 0)
  uε : Upper  -- Shared borrow / fractional read share (permission ∈ (0, 1))
  u1 : Upper  -- Exclusive / single use (permission = 1)
  uω : Upper  -- Unrestricted use (permission = ∞)

record Mod : Set where
  constructor mod
  field
    lower : Lower
    upper : Upper

open Mod public

-- Canonical Modalities in the Lattice:
Zero : Mod
Zero = mod l0 u0  -- Erased / unused

Bor  : Mod
Bor  = mod l0 uε  -- Shared borrow usage (idempotent fractional share)

Lin  : Mod
Lin  = mod l1 u1  -- Linear: must consume, exactly once

Aff  : Mod
Aff  = mod l0 u1  -- Affine / Exclusive: at most once, can be dropped

Rel  : Mod
Rel  = mod l1 uω  -- Relevant: at least once, can be duplicated

Any  : Mod
Any  = mod l0 uω  -- Unrestricted / Shared: standard unrestricted usage

-- Sequential addition: accumulating usages
_+L_ : Lower → Lower → Lower
l0 +L l0 = l0
_  +L _  = l1

_+U_ : Upper → Upper → Upper
u0 +U u  = u
u  +U u0 = u
uε +U uε = uε
_  +U _  = uω

_+_ : Mod → Mod → Mod
(mod l₁ u₁) + (mod l₂ u₂) = mod (l₁ +L l₂) (u₁ +U u₂)

-- Scaling / Multiplicative composition (e.g. captured in a closure or scaled by borrow)
_·L_ : Upper → Lower → Lower
u0 ·L _  = l0
uε ·L _  = l0
_  ·L l0 = l0
_  ·L l1 = l1

_·U_ : Upper → Upper → Upper
u0 ·U _  = u0
_  ·U u0 = u0
u1 ·U u  = u
u  ·U u1 = u
uε ·U _  = uε
_  ·U uε = uε
uω ·U uω = uω

_·_ : Upper → Mod → Mod
u · (mod l u') = mod (u ·L l) (u ·U u')

-- Branching join (lub for upper, glb for lower: obligation is only met if met on all branches)
_⊔L_ : Lower → Lower → Lower
l1 ⊔L l1 = l1
_  ⊔L _  = l0

_⊔U_ : Upper → Upper → Upper
uω ⊔U _  = uω
_  ⊔U uω = uω
u1 ⊔U _  = u1
_  ⊔U u1 = u1
uε ⊔U _  = uε
_  ⊔U uε = uε
u0 ⊔U u0 = u0

_⊔_ : Mod → Mod → Mod
(mod l₁ u₁) ⊔ (mod l₂ u₂) = mod (l₁ ⊔L l₂) (u₁ ⊔U u₂)

-- Contract meet (strictest contract: greater obligation, lesser permission)
_⊓L_ : Lower → Lower → Lower
l1 ⊓L _  = l1
_  ⊓L l1 = l1
l0 ⊓L l0 = l0

_⊓U_ : Upper → Upper → Upper
u0 ⊓U _  = u0
_  ⊓U u0 = u0
uε ⊓U _  = uε
_  ⊓U uε = uε
u1 ⊓U _  = u1
_  ⊓U u1 = u1
uω ⊓U uω = uω

_⊓_ : Mod → Mod → Mod
(mod l₁ u₁) ⊓ (mod l₂ u₂) = mod (l₁ ⊓L l₂) (u₁ ⊓U u₂)

-- Inductive Preorders (Evidence-Passing):
-- m₁ ⊑ m₂ means m₁ satisfies the contract of m₂
-- (i.e. satisfies lower obligation: l₂ ≤L l₁; does not exceed upper permission: u₁ ≤U u₂)
data _≤L_ : Lower → Lower → Set where
  l0≤ : ∀ {l} → l0 ≤L l
  l1≤ : l1 ≤L l1

data _≤U_ : Upper → Upper → Set where
  u0≤  : ∀ {u} → u0 ≤U u
  uε≤ε : uε ≤U uε
  uε≤1 : uε ≤U u1
  u1≤1 : u1 ≤U u1
  ≤uω  : ∀ {u} → u ≤U uω

record _⊑_ (m₁ m₂ : Mod) : Set where
  constructor submod
  field
    low≤ : lower m₂ ≤L lower m₁
    upp≤ : upper m₁ ≤U upper m₂

open _⊑_ public

≤L-refl : ∀ {l} → l ≤L l
≤L-refl {l0} = l0≤
≤L-refl {l1} = l1≤

≤U-refl : ∀ {u} → u ≤U u
≤U-refl {u0} = u0≤
≤U-refl {uε} = uε≤ε
≤U-refl {u1} = u1≤1
≤U-refl {uω} = ≤uω

⊑-refl : ∀ {m} → m ⊑ m
⊑-refl = submod ≤L-refl ≤U-refl

≤L-trans : ∀ {a b c} → a ≤L b → b ≤L c → a ≤L c
≤L-trans l0≤ _ = l0≤
≤L-trans l1≤ l1≤ = l1≤

≤U-trans : ∀ {a b c} → a ≤U b → b ≤U c → a ≤U c
≤U-trans u0≤ _ = u0≤
≤U-trans _ ≤uω = ≤uω
≤U-trans uε≤ε uε≤ε = uε≤ε
≤U-trans uε≤ε uε≤1 = uε≤1
≤U-trans uε≤1 u1≤1 = uε≤1
≤U-trans u1≤1 u1≤1 = u1≤1
