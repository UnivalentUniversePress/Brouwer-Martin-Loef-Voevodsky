{-# OPTIONS --cubical --safe #-}
{-
  The empty type is a proposition.

  Derived from Cubical.Data.Empty.Properties in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Empty.Properties where

open import BMV.Foundations.Prelude
open import BMV.Data.Empty.Base

isProp⊥ : isProp ⊥
isProp⊥ ()
