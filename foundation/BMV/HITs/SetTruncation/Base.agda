{-# OPTIONS --cubical --safe #-}
{-
  The set truncation, as a higher inductive type.

  Derived from Cubical.HITs.SetTruncation.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.SetTruncation.Base where

open import BMV.Core.Primitives

-- set truncation as a higher inductive type:

data ∥_∥₂ {ℓ} (A : Type ℓ) : Type ℓ where
  ∣_∣₂ : A → ∥ A ∥₂
  squash₂ : ∀ (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q
