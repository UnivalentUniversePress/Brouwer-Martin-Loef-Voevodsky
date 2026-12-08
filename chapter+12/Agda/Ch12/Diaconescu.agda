{-# OPTIONS --cubical --safe #-}

{-
  Diaconescu
  ==========
  "Some suitable b is in the sack — and to build g we would have to
   open every sack at once."
                                     — Chapter 12, Existence and Choice

  Two choice principles that differ by exactly one truncation:

    • acΣ  — the type-theoretic axiom of choice. A theorem: Π
             distributes over Σ, no choosing happens.
    • AC   — the axiom of choice with mere existence (∃ = ∥ Σ ∥₁), for
             sets. Not provable; postulating it costs excluded middle.

  Diaconescu's theorem: AC implies decidability of every mere
  proposition P. Proof: quotient Bool by x ∼ y := ∥ (x ≡ y) ⊎ P ∥₁
  (the set quotient is itself a HIT), choose a section s of the
  quotient map [_], and compare s [ true ] with s [ false ] in Bool,
  where equality is decidable.
-}

module Ch12.Diaconescu where

open import BMV.Foundations.Prelude
open import BMV.Data.Bool.Base
  using (Bool; true; false; _≟_)
open import BMV.Data.Bool.Properties
  using (true≢false; isSetBool)
open import BMV.Data.Sum.Base
  using (_⊎_; inl; inr)
open import BMV.Data.Empty.Base as ⊥
  using ()
open import BMV.Relation.Nullary.Base
  using (¬_; Dec; yes; no)
open import BMV.Relation.Nullary.Properties
  using (isPropDec)
open import BMV.Relation.Binary.Base
  using (module BinaryRelation)
open import BMV.HITs.PropositionalTruncation.Base
  using (∥_∥₁; ∣_∣₁; squash₁)
open import BMV.HITs.PropositionalTruncation.Properties as PT
  using ()
open import BMV.HITs.SetQuotients.Base
  using (_/_; [_]; eq/; squash/)
open import BMV.HITs.SetQuotients.Properties
  using ([]surjective; effective)

open BinaryRelation

private
  variable
    ℓ ℓ' ℓ'' : Level

-- Mere existence: the Mole's existential.
∃ : (A : Type ℓ) → (A → Type ℓ') → Type (ℓ-max ℓ ℓ')
∃ A P = ∥ Σ A P ∥₁

------------------------------------------------------------------------
-- The type-theoretic axiom of choice: a theorem.

acΣ : {A : Type ℓ} {B : A → Type ℓ'} {R : (a : A) → B a → Type ℓ''}
    → ((a : A) → Σ (B a) (R a))
    → Σ ((a : A) → B a) (λ g → (a : A) → R a (g a))
acΣ h = (λ a → fst (h a)) , (λ a → snd (h a))

------------------------------------------------------------------------
-- The axiom of choice: a statement, not a theorem.

AC : (ℓ ℓ' ℓ'' : Level) → Type (ℓ-suc (ℓ-max ℓ (ℓ-max ℓ' ℓ'')))
AC ℓ ℓ' ℓ'' =
    (A : Type ℓ) (B : A → Type ℓ') (R : (a : A) → B a → Type ℓ'')
  → isSet A → ((a : A) → isSet (B a)) → ((a : A) (b : B a) → isProp (R a b))
  → ((a : A) → ∃ (B a) (R a))
  → ∃ ((a : A) → B a) (λ g → (a : A) → R a (g a))

------------------------------------------------------------------------
-- Diaconescu's theorem.

module _ (P : Type ℓ) (isPropP : isProp P) where

  -- Identify true and false exactly when P holds.
  _∼_ : Bool → Bool → Type ℓ
  x ∼ y = ∥ (x ≡ y) ⊎ P ∥₁

  ∼-isEquivRel : isEquivRel _∼_
  ∼-isEquivRel = equivRel
    (λ x → ∣ inl refl ∣₁)
    (λ x y → PT.map λ { (inl e) → inl (sym e) ; (inr p) → inr p })
    (λ x y z → PT.map2 λ { (inl e) (inl e') → inl (e ∙ e')
                         ; (inr p) _        → inr p
                         ; _       (inr p)  → inr p })

  Q : Type ℓ
  Q = Bool / _∼_

  -- [ true ] ≡ [ false ] in Q is exactly P.
  glued→P : Path Q [ true ] [ false ] → P
  glued→P e = PT.rec isPropP
    (λ { (inl t≡f) → ⊥.rec (true≢false t≡f) ; (inr p) → p })
    (effective (λ _ _ → squash₁) ∼-isEquivRel true false e)

  P→glued : P → Path Q [ true ] [ false ]
  P→glued p = eq/ true false ∣ inr p ∣₁

  -- Given a section of [_], decide P by comparing in Bool.
  decide : (s : Q → Bool) → ((z : Q) → Path Q [ s z ] z) → Dec P
  decide s sec with s [ true ] ≟ s [ false ]
  ... | yes e = yes (glued→P (sym (sec [ true ]) ∙ cong [_] e ∙ sec [ false ]))
  ... | no ne = no (λ p → ne (cong s (P→glued p)))

diaconescu : AC ℓ ℓ-zero ℓ → (P : Type ℓ) → isProp P → Dec P
diaconescu ac P isPropP =
  PT.rec (isPropDec isPropP) (λ (s , sec) → decide P isPropP s sec)
    (ac (Q P isPropP) (λ _ → Bool) (λ z b → [ b ] ≡ z)
        squash/ (λ _ → isSetBool) (λ z b → squash/ _ _)
        []surjective)
