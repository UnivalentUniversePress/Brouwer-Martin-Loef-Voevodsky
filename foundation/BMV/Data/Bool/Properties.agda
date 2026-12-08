{-# OPTIONS --cubical --safe #-}
{-
  The booleans are a set; negation is an equivalence, so it is a path from Bool
  to itself.

  Derived from Cubical.Data.Bool.Properties in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.Bool.Properties where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Equiv
open import BMV.Foundations.Isomorphism
open import BMV.Foundations.Univalence
open import BMV.Functions.Involution
open import BMV.Data.Bool.Base
open import BMV.Data.Empty
open import BMV.Relation.Nullary

private
  variable
    ℓ : Level
    A : Type ℓ

notnot : ∀ x → not (not x) ≡ x
notnot true  = refl
notnot false = refl

notEquiv : Bool ≃ Bool
notEquiv = involEquiv {f = not} notnot

notEq : Bool ≡ Bool
notEq = involPath {f = not} notnot

K-Bool
  : (P : {b : Bool} → b ≡ b → Type ℓ)
  → (∀{b} → P {b} refl)
  → ∀{b} → (q : b ≡ b) → P q
K-Bool P Pr {false} = J (λ{ false q → P q ; true _ → Lift ⊥ }) Pr
K-Bool P Pr {true}  = J (λ{ true q → P q ; false _ → Lift ⊥ }) Pr

isSetBool : isSet Bool
isSetBool a b = J (λ _ p → ∀ q → p ≡ q) (K-Bool (refl ≡_) refl)

true≢false : ¬ true ≡ false
true≢false p = subst (λ b → if b then Bool else ⊥) p true

false≢true : ¬ false ≡ true
false≢true p = subst (λ b → if b then ⊥ else Bool) p true
