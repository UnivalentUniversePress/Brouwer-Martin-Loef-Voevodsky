{-# OPTIONS --cubical --safe #-}
{-
  The torus.

  Derived from Cubical.HITs.Torus.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.Torus.Base where

open import BMV.Foundations.Prelude

data Torus : Type₀ where
  point : Torus
  line1 : point ≡ point
  line2 : point ≡ point
  square : PathP (λ i → line1 i ≡ line1 i) line2 line2
