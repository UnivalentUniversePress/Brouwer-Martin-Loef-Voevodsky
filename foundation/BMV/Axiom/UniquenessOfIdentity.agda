{-# OPTIONS --cubical --safe #-}
{-
  Uniqueness of identity proofs for a single type is the same as being a set.

  Derived from Cubical.Axiom.UniquenessOfIdentity in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Axiom.UniquenessOfIdentity where

open import BMV.Foundations.Prelude

private
 variable
  ℓ : Level

-- Define uniqueness of identity proofs and Axiom K for an individual type

module _ (A : Type ℓ) where

  UIP : Type ℓ
  UIP = (x : A) (p : x ≡ x) → refl ≡ p

  AxiomK : (ℓ' : Level) → Type (ℓ-max ℓ (ℓ-suc ℓ'))
  AxiomK ℓ' = (x : A) (P : x ≡ x → Type ℓ') → P refl → (∀ p → P p)

-- UIP, K, and isSet are logically equivalent

module _ {A : Type ℓ} where

  UIP→AxiomK : UIP A → ∀ ℓ' → AxiomK A ℓ'
  UIP→AxiomK uip _ x P Prefl p = subst P (uip x p) Prefl

  AxiomK→UIP : AxiomK A ℓ → UIP A
  AxiomK→UIP K x p = K x (refl ≡_) refl p

  UIP→isSet : UIP A → isSet A
  UIP→isSet uip x = J> (uip x)

  isSet→UIP : isSet A → UIP A
  isSet→UIP setA x p = setA _ _ _ _
