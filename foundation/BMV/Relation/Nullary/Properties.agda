{-# OPTIONS --cubical --safe #-}
{-
  Hedberg's theorem: a type with decidable equality is a set.

  Derived from Cubical.Relation.Nullary.Properties in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Relation.Nullary.Properties where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Function
open import BMV.Data.Empty as ⊥
open import BMV.Relation.Nullary.Base

private
  variable
    ℓ : Level
    A : Type ℓ

isProp¬ : (A : Type ℓ) → isProp (¬ A)
isProp¬ A p q i x = isProp⊥ (p x) (q x) i

isPropDec : (Aprop : isProp A) → isProp (Dec A)
isPropDec Aprop (yes a) (yes a') = cong yes (Aprop a a')
isPropDec Aprop (yes a) (no ¬a) = ⊥.rec (¬a a)
isPropDec Aprop (no ¬a) (yes a) = ⊥.rec (¬a a)
isPropDec {A = A} Aprop (no ¬a) (no ¬a') = cong no (isProp¬ A ¬a ¬a')

Dec→Stable : Dec A → Stable A
Dec→Stable (yes x) = λ _ → x
Dec→Stable (no x) = λ f → ⊥.elim (f x)

-- Double negation is a proposition, so going through it forgets which
-- element we started from.
Stable→Collapsible : Stable A → Collapsible A
Stable→Collapsible st .fst a = st (λ ¬a → ¬a a)
Stable→Collapsible st .snd a b i = st (isProp¬ _ (λ ¬a → ¬a a) (λ ¬a → ¬a b) i)

-- Hedberg's theorem, in three steps.
Collapsible≡→isSet : Collapsible≡ A → isSet A
Collapsible≡→isSet {A = A} col a b p q = p≡q where
  f : (x : A) → a ≡ x → a ≡ x
  f x = col a x .fst
  fIsConst : (x : A) → (p q : a ≡ x) → f x p ≡ f x q
  fIsConst x = col a x .snd
  rem : (p : a ≡ b) → PathP (λ i → a ≡ p i) (f a refl) (f b p)
  rem p j = f (p j) (λ i → p (i ∧ j))
  p≡q : p ≡ q
  p≡q j i = hcomp (λ k → λ { (i = i0) → f a refl k
                           ; (i = i1) → fIsConst b p q j k
                           ; (j = i0) → rem p i k
                           ; (j = i1) → rem q i k }) a

Separated→isSet : Separated A → isSet A
Separated→isSet st = Collapsible≡→isSet (λ x y → Stable→Collapsible (st x y))

Discrete→Separated : Discrete A → Separated A
Discrete→Separated d x y = Dec→Stable (d x y)

Discrete→isSet : Discrete A → isSet A
Discrete→isSet = Separated→isSet ∘ Discrete→Separated
