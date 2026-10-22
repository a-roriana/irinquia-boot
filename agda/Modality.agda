module Modality where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)

data Lower : Set where
  l0 : Lower  -- May be dropped (obligation = 0)
  l1 : Lower  -- Must be consumed (obligation = 1)

data Upper : Set where
  u0 : Upper  -- Erased / cannot be used (permission = 0)
  u1 : Upper  -- Single use (permission = 1)
  uω : Upper  -- Unrestricted use (permission = ∞)

record Mod : Set where
  constructor mod
  field
    lower : Lower
    upper : Upper

open Mod public

-- 5 Discrete Modalities in the Lattice:
Zero : Mod
Zero = mod l0 u0  -- Erased

Lin  : Mod
Lin  = mod l1 u1  -- Linear: must consume, exactly once

Aff  : Mod
Aff  = mod l0 u1  -- Affine: at most once, can be dropped

Rel  : Mod
Rel  = mod l1 uω  -- Relevant: at least once, can be duplicated

Any  : Mod
Any  = mod l0 uω  -- Unrestricted: standard unrestricted usage

-- Sequential addition: accumulating usages
_+L_ : Lower → Lower → Lower
l0 +L l0 = l0
_  +L _  = l1

_+U_ : Upper → Upper → Upper
u0 +U u  = u
u  +U u0 = u
_  +U _  = uω

_+_ : Mod → Mod → Mod
(mod l₁ u₁) + (mod l₂ u₂) = mod (l₁ +L l₂) (u₁ +U u₂)

-- Scaling / Multiplicative composition (e.g. captured in a closure called u times)
_·L_ : Upper → Lower → Lower
u0 ·L _  = l0
_  ·L l0 = l0
_  ·L l1 = l1

_·U_ : Upper → Upper → Upper
u0 ·U _  = u0
_  ·U u0 = u0
u1 ·U u  = u
u  ·U u1 = u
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
u1 ⊓U _  = u1
_  ⊓U u1 = u1
uω ⊓U uω = uω

_⊓_ : Mod → Mod → Mod
(mod l₁ u₁) ⊓ (mod l₂ u₂) = mod (l₁ ⊓L l₂) (u₁ ⊓U u₂)

-- Sub-modality preorder: m1 ⊑ m2 means m1 satisfies the contract of m2
-- (i.e. satisfies lower obligation: l2 ≤ l1; does not exceed upper permission: u1 ≤ u2)
_≤L_ : Lower → Lower → Bool
l0 ≤L _  = true
l1 ≤L l1 = true
l1 ≤L l0 = false

_≤U_ : Upper → Upper → Bool
_  ≤U uω = true
u0 ≤U _  = true
u1 ≤U u1 = true
_  ≤U _  = false

_⊑_ : Mod → Mod → Bool
(mod l₁ u₁) ⊑ (mod l₂ u₂) = (l₂ ≤L l₁) ∧ (u₁ ≤U u₂)

eqL : Lower → Lower → Bool
eqL l0 l0 = true
eqL l1 l1 = true
eqL _  _  = false

eqU : Upper → Upper → Bool
eqU u0 u0 = true
eqU u1 u1 = true
eqU uω uω = true
eqU _  _  = false

eqMod : Mod → Mod → Bool
eqMod (mod l₁ u₁) (mod l₂ u₂) = eqL l₁ l₂ ∧ eqU u₁ u₂
