{-# OPTIONS --cubical --safe #-}
{-
  The spheres, by iterated suspension.

  Derived from Cubical.HITs.Sn.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.Sn.Base where

open import BMV.Foundations.Prelude
open import BMV.Data.Nat
open import BMV.Data.Bool
open import BMV.HITs.S1
open import BMV.HITs.Susp.Base

S₊ : ℕ → Type₀
S₊ 0 = Bool
S₊ 1 = S¹
S₊ (suc (suc n)) = Susp (S₊ (suc n))
