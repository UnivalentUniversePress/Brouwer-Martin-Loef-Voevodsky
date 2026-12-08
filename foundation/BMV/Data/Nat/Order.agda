{-# OPTIONS --cubical --safe #-}
{-
  The order on ℕ.

  Derived from Cubical.Data.Nat.Order in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Nat.Order where

open import BMV.Foundations.Prelude
open import BMV.Data.Nat.Base
open import BMV.Data.Nat.Properties

private
  variable
    ℓ : Level

infix 4 _≤_ _<_
_≤_ : ℕ → ℕ → Type₀
m ≤ n = Σ[ k ∈ ℕ ] k + m ≡ n

_<_ : ℕ → ℕ → Type₀
m < n = suc m ≤ n

private
  variable
    k l m n : ℕ

zero-≤ : 0 ≤ n
zero-≤ {n} = n , +-zero n

suc-≤-suc : m ≤ n → suc m ≤ suc n
suc-≤-suc (k , p) = k , (+-suc k _) ∙ (cong suc p)
