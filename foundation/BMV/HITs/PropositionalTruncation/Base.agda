{-# OPTIONS --cubical --safe #-}
{-
  The propositional truncation, as a higher inductive type.

  Derived from Cubical.HITs.PropositionalTruncation.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.PropositionalTruncation.Base where

open import BMV.Core.Primitives

-- Propositional truncation as a higher inductive type:

data ∥_∥₁ {ℓ} (A : Type ℓ) : Type ℓ where
  ∣_∣₁ : A → ∥ A ∥₁
  squash₁ : ∀ (x y : ∥ A ∥₁) → x ≡ y
