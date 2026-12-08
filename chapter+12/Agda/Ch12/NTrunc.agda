{-# OPTIONS --cubical --safe #-}

{-
  Challenge 8: NTrunc
  ====================
  "The h-level hierarchy recovered — from within HoTT, as a family
   of HITs."
                                     — Tortoise, Building the Circle

  This file demands: the n-truncation ∥_∥_ as a HIT with a Hub-and-Spoke
  construction, and the set truncation ∥_∥₂ with a 2-path constructor
  squash₂. The hub-and-spoke construction uses genuine path constructors
  at dimension n+1: hub receives a map from Sⁿ and spoke provides paths
  from hub back to each point on Sⁿ. This genuinely higher-dimensional
  structure cannot be expressed without native HIT support.

  Note: to avoid the naming clash with SetTruncation.rec that caused
  issues in Chapter 5, we qualify all imports explicitly.
-}

module Ch12.NTrunc where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import Agda.Builtin.Nat using (Nat)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; isContr; _,_; Σ-syntax)
open import BMV.Foundations.HLevels
  using (isOfHLevel)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.HITs.SetTruncation.Base
  using (∥_∥₂; ∣_∣₂; squash₂)
open import BMV.HITs.SetTruncation.Properties
  using (isSetSetTrunc)
import BMV.HITs.SetTruncation.Properties as SetTrunc
open import BMV.HITs.Truncation.Base
  using (∥_∥_; ∣_∣ₕ)
open import BMV.HITs.Truncation.Properties
  using (isOfHLevelTrunc; truncIdempotent)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ
    n : Nat

-- ──────────────────────────────────────────────────────────────────
-- §8.1  The Hub-and-Spoke n-truncation
-- ──────────────────────────────────────────────────────────────────

{-
  The n-truncation ∥ A ∥ n (for natural number n) is defined by the
  Hub-and-Spoke construction:

    data HubAndSpoke (A : Type ℓ) (n : ℕ) : Type ℓ where
      ∣_∣   : A → HubAndSpoke A n
      hub   : (f : Sⁿ → HubAndSpoke A n) → HubAndSpoke A n
      spoke : (f : Sⁿ → HubAndSpoke A n) (x : Sⁿ) → hub f ≡ f x

  Here Sⁿ is the n-sphere. The spoke constructors provide paths from
  hub f to each point on Sⁿ, filling in the sphere. This is a genuinely
  higher-dimensional path constructor — spoke is a family of paths
  indexed by points of Sⁿ.

  The truncation ∥ A ∥ n kills all homotopy above dimension n:
  any map from the (n+1)-sphere into ∥ A ∥ n is nullhomotopic (it
  extends over the hub), so π_{n+1}(∥ A ∥ n) = 0.
-}

-- ──────────────────────────────────────────────────────────────────
-- §8.2  The set truncation ∥_∥₂
-- ──────────────────────────────────────────────────────────────────

{-
  The set truncation ∥ A ∥₂ is the special case at n = 2 (sets):

    data ∥_∥₂ (A : Type ℓ) : Type ℓ where
      ∣_∣₂   : A → ∥ A ∥₂
      squash₂ : (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q

  The 2-path constructor squash₂ kills homotopy above dimension 0:
  any two parallel paths in ∥ A ∥₂ are equal. This forces ∥ A ∥₂ to
  be a set (h-level 0 in HoTT convention = h-level 2 in Agda).
-}

-- ──────────────────────────────────────────────────────────────────
-- §8.3  ∥ A ∥₂ is a set
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: squash₂ provides the required proof of path-uniqueness.
-- isSetSetTrunc from BMV.HITs.SetTruncation.Properties gives this.
isSet-SetTrunc : isSet (∥ A ∥₂)
isSet-SetTrunc = isSetSetTrunc

-- Direct proof using squash₂:
isSet-SetTrunc-direct : isSet (∥ A ∥₂)
isSet-SetTrunc-direct x y p q = squash₂ x y p q

-- ──────────────────────────────────────────────────────────────────
-- §8.4  The truncation hierarchy
-- ──────────────────────────────────────────────────────────────────

-- For any n, ∥ A ∥ n is at h-level n.
-- Proof strategy: isOfHLevelTrunc from BMV.HITs.Truncation.Properties.
trunc-hierarchy : (n : _) → isOfHLevel n (∥ A ∥ n)
trunc-hierarchy n = isOfHLevelTrunc n

-- ──────────────────────────────────────────────────────────────────
-- §8.5  The universal property of set truncation
-- ──────────────────────────────────────────────────────────────────

-- To map ∥ A ∥₂ → B (for B a set), give a map A → B.
-- The isSet B hypothesis is the coherence obligation for squash₂.
SetTrunc-universal-property : isSet B → (A → B) → ∥ A ∥₂ → B
SetTrunc-universal-property = SetTrunc.rec

-- ──────────────────────────────────────────────────────────────────
-- §8.6  The truncation hierarchy: key cases
-- ──────────────────────────────────────────────────────────────────

{-
  The h-level hierarchy recovered from truncations:

  n = 1: ∥ A ∥ 1 = ∥ A ∥₁ (propositional truncation)
    - isOfHLevel 1 (∥ A ∥ 1): ∥ A ∥ 1 is a proposition
    - path constructor forces all elements equal

  n = 2: ∥ A ∥ 2 = ∥ A ∥₂ (set truncation)
    - isOfHLevel 2 (∥ A ∥ 2): ∥ A ∥ 2 is a set
    - 2-path constructor forces all parallel paths equal

  n = 3: ∥ A ∥ 3 (groupoid truncation)
    - isOfHLevel 3 (∥ A ∥ 3): ∥ A ∥ 3 is a groupoid
    - 3-path constructor forces all parallel 2-paths equal

  This connects to Chapter 8's h-level hierarchy: every type has a
  canonical truncation at each level, and truncations form a tower
  with maps ∥ A ∥ n → ∥ A ∥ (n+1) for each n.

  Achilles: "This chapter is the icosahedron."
  Tortoise: "The chapter has twelve sections and twelve connecting paths,
              forming a structure homotopy equivalent to the icosahedron."
  Achilles: "So the chapter is a HIT."
  Tortoise: "The chapter is a HIT."
-}

-- The truncation is idempotent at the correct h-level:
-- If A is already at h-level n, then ∥ A ∥ n ≃ A.
-- (The general form; the propositional case is propTruncIdempotent≃.)
-- For the general case, we use truncIdempotent from
-- BMV.HITs.Truncation.Properties:

n-trunc-idempotent : (n : _) → isOfHLevel n A → ∥ A ∥ n ≡ A
n-trunc-idempotent = truncIdempotent

{-
  What Cubical Agda demands here:
  - The n-truncation uses a Hub-and-Spoke HIT with genuinely
    higher-dimensional path constructors: hub receives a map from Sⁿ
    and spoke provides paths from hub to each point on Sⁿ. These
    are path constructors at dimension n+1, requiring native HIT
    support for higher-dimensional types.
  - The set truncation ∥_∥₂ has a 2-path constructor squash₂:
    (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q. This kills homotopy
    above dimension 0 definitionally — transport along squash₂ computes.
  - The naming clash with SetTruncation.rec (noted in Chapter 5) is
    avoided by qualifying the import as SetTrunc.rec.
  - Contrast with Coq: Coq's HoTT library provides Trunc via a similar
    hub-and-spoke axiom; Lean 4's Quotient can produce set truncation
    but has no native support for n-truncation at n ≥ 1.
-}
