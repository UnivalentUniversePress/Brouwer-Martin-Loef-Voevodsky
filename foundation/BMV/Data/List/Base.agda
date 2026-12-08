{-# OPTIONS --cubical --safe #-}
{-
  Lists. They are defined here rather than taken from Agda.Builtin.List, so
  that they need nothing from the compiler.

  Adapted from Cubical.Data.List.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
  Lists are defined here; the original uses Agda's built-in ones.
-}
module BMV.Data.List.Base where

open import BMV.Foundations.Prelude

private
  variable
    ℓ : Level

infixr 5 _∷_
data List (A : Type ℓ) : Type ℓ where
  []  : List A
  _∷_ : (x : A) (xs : List A) → List A
