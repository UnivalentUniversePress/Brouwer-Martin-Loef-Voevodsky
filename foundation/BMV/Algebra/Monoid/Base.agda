{-# OPTIONS --cubical --safe #-}
{-
  Monoid laws.

  Derived from Cubical.Algebra.Monoid.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Algebra.Monoid.Base where

open import BMV.Foundations.Prelude
open import BMV.Algebra.Semigroup.Base

private
  variable
    ℓ : Level

record IsMonoid {A : Type ℓ} (ε : A) (_·_ : A → A → A) : Type ℓ where
  constructor ismonoid

  field
    isSemigroup : IsSemigroup _·_
    ·IdR : (x : A) → x · ε ≡ x
    ·IdL : (x : A) → ε · x ≡ x

  open IsSemigroup isSemigroup public

makeIsMonoid : {M : Type ℓ} {ε : M} {_·_ : M → M → M}
               (is-setM : isSet M)
               (·Assoc : (x y z : M) → x · (y · z) ≡ (x · y) · z)
               (·IdR : (x : M) → x · ε ≡ x)
               (·IdL : (x : M) → ε · x ≡ x)
             → IsMonoid ε _·_
IsMonoid.isSemigroup (makeIsMonoid is-setM ·Assoc ·IdR ·IdL) = issemigroup is-setM ·Assoc
IsMonoid.·IdR (makeIsMonoid is-setM ·Assoc ·IdR ·IdL) = ·IdR
IsMonoid.·IdL (makeIsMonoid is-setM ·Assoc ·IdR ·IdL) = ·IdL

isPropIsMonoid : {M : Type ℓ} (ε : M) (_·_ : M → M → M) → isProp (IsMonoid ε _·_)
isPropIsMonoid ε _·_ p q i .IsMonoid.isSemigroup =
  isPropIsSemigroup _·_ (p .IsMonoid.isSemigroup) (q .IsMonoid.isSemigroup) i
isPropIsMonoid ε _·_ p q i .IsMonoid.·IdR x =
  IsMonoid.is-set p _ _ (p .IsMonoid.·IdR x) (q .IsMonoid.·IdR x) i
isPropIsMonoid ε _·_ p q i .IsMonoid.·IdL x =
  IsMonoid.is-set p _ _ (p .IsMonoid.·IdL x) (q .IsMonoid.·IdL x) i
