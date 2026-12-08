{-# OPTIONS --cubical --safe #-}
{-
  The booleans.

  Derived from Cubical.Data.Bool.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Bool.Base where

open import BMV.Foundations.Prelude
open import BMV.Data.Empty
open import BMV.Data.Unit.Base
open import BMV.Relation.Nullary.Base

-- Obtain the booleans
open import Agda.Builtin.Bool public

private
  variable
    ℓ : Level
    A : Type ℓ

infix 0 if_then_else_
not : Bool → Bool
not true = false
not false = true

if_then_else_ : Bool → A → A → A
if true  then x else y = x
if false then x else y = y

_≟_ : Discrete Bool
false ≟ false = yes refl
false ≟ true  = no λ p → subst (λ b → if b then ⊥ else Bool) p true
true  ≟ false = no λ p → subst (λ b → if b then Bool else ⊥) p true
true  ≟ true  = yes refl
