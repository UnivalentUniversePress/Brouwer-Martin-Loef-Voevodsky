{-# OPTIONS --cubical --safe #-}
{-
  The groupoid truncation, as a higher inductive type.

  Derived from Cubical.HITs.GroupoidTruncation.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.GroupoidTruncation.Base where

open import BMV.Core.Primitives

-- groupoid truncation as a higher inductive type:

data ∥_∥₃ {ℓ} (A : Type ℓ) : Type ℓ where
  ∣_∣₃ : A → ∥ A ∥₃
  squash₃ : ∀ (x y : ∥ A ∥₃) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s
