{-# OPTIONS --cubical --safe #-}
{-
  The option type.

  Derived from Cubical.Data.Maybe.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Maybe.Base where

open import BMV.Foundations.Prelude

private
  variable
    ℓ : Level

data Maybe (A : Type ℓ) : Type ℓ where
  nothing : Maybe A
  just    : A → Maybe A
