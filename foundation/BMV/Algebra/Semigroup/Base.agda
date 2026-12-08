{-# OPTIONS --cubical --safe #-}
{-
  Associative operations on a set.

  Derived from Cubical.Algebra.Semigroup.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Algebra.Semigroup.Base where

open import BMV.Foundations.Prelude
open import BMV.Foundations.HLevels

private
  variable
    ℓ : Level

record IsSemigroup {A : Type ℓ} (_·_ : A → A → A) : Type ℓ where
  no-eta-equality
  constructor issemigroup

  field
    is-set : isSet A
    ·Assoc  : (x y z : A) → x · (y · z) ≡ (x · y) · z

-- The laws of a semigroup are a property, not extra data: the carrier is a
-- set, so any two proofs of associativity agree.
isPropIsSemigroup : {A : Type ℓ} (_·_ : A → A → A) → isProp (IsSemigroup _·_)
isPropIsSemigroup _·_ p q i .IsSemigroup.is-set =
  isPropIsSet (p .IsSemigroup.is-set) (q .IsSemigroup.is-set) i
isPropIsSemigroup _·_ p q i .IsSemigroup.·Assoc x y z =
  p .IsSemigroup.is-set _ _ (p .IsSemigroup.·Assoc x y z) (q .IsSemigroup.·Assoc x y z) i
