{-# OPTIONS --cubical --safe #-}
{-
  Vectors.

  Derived from Cubical.Data.Vec.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Vec.Base where

open import BMV.Foundations.Prelude
open import BMV.Data.Nat
open import BMV.Data.FinData.Base

private
  variable
    ℓ ℓ' ℓ'' : Level
    A : Type ℓ
    B : Type ℓ'

infixr 5 _∷_
data Vec (A : Type ℓ) : ℕ → Type ℓ where
  []  : Vec A zero
  _∷_ : ∀ {n} (x : A) (xs : Vec A n) → Vec A (suc n)

lookup : ∀ {n} {A : Type ℓ} → Fin n → Vec A n → A
lookup zero    (x ∷ xs) = x
lookup (suc i) (x ∷ xs) = lookup i xs

map : ∀ {A : Type ℓ} {B : Type ℓ'} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs
