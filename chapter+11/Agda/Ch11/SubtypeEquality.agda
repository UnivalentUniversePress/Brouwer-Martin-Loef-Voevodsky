{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: Subtype Equality
  ==============================
  "The subtype {n : Z | isEven(n)} and the subtype {n : Z | isDivByTwo(n)} are
   equal. Not merely isomorphic. Equal. The labels are not part of the type."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the combination of funExt (for pointwise propositional
  equality), hPropExt (for propext on each fiber), and Σ-cong-snd (to lift
  fiberwise equalities to equality of Σ-types). Subtype equality is not a
  primitive — it is assembled from funExt + propext + Σ-congruence.
-}

module Ch11.SubtypeEquality where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; propBiimpl→Equiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; hPropExt)
open import BMV.Data.Sigma.Properties
  using (Σ-cong-snd)

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §4.1  Subtypes as Σ-types
-- ──────────────────────────────────────────────────────────────────────────

-- A subtype of A determined by predicate P is the Σ-type Σ A P.
-- When P is propositional (each fiber has at most one element), this is
-- a genuine subtype: elements are pairs (a, proof), but the proof is unique.

Subtype : (A : Type ℓ) → (A → Type ℓ') → Type (ℓ-max ℓ ℓ')
Subtype A P = Σ A P

-- ──────────────────────────────────────────────────────────────────────────
-- §4.2  The fiberwise propext lemma
-- ──────────────────────────────────────────────────────────────────────────

-- If P and Q are pointwise propositional and pointwise logically equivalent,
-- then P ≡ Q as functions A → Type.
--
-- Proof strategy:
-- 1. For each a : A, apply propext: P a ≡ Q a.
-- 2. Use funExt to assemble the pointwise equalities into P ≡ Q.

fiberwise-propext : {P Q : A → Type ℓ'}
                  → ((a : A) → isProp (P a))
                  → ((a : A) → isProp (Q a))
                  → ((a : A) → P a → Q a)
                  → ((a : A) → Q a → P a)
                  → P ≡ Q
fiberwise-propext hP hQ f g =
  -- For each a: P a ≡ Q a by propext (hPropExt)
  -- Then funExt assembles: P ≡ Q
  funExt (λ a → hPropExt (hP a) (hQ a) (f a) (g a))

-- ──────────────────────────────────────────────────────────────────────────
-- §4.3  The main theorem: subtype equality
-- ──────────────────────────────────────────────────────────────────────────

-- Two propositional subtypes with pointwise equivalent predicates are equal.
-- Proof: use fiberwise-propext to get P ≡ Q, then Σ-cong-snd to lift to
-- Σ A P ≡ Σ A Q.

subtypeEquality : {A : Type ℓ} {P Q : A → Type ℓ'}
               → ((a : A) → isProp (P a))
               → ((a : A) → isProp (Q a))
               → ((a : A) → P a → Q a)
               → ((a : A) → Q a → P a)
               → Σ A P ≡ Σ A Q
subtypeEquality hP hQ f g =
  -- Step 1: P ≡ Q as functions A → Type ℓ'
  let PeqQ = fiberwise-propext hP hQ f g
  -- Step 2: Σ A P ≡ Σ A Q by Σ-cong-snd
  in Σ-cong-snd (λ a → hPropExt (hP a) (hQ a) (f a) (g a))

-- ──────────────────────────────────────────────────────────────────────────
-- §4.4  The archive-boxes example: same integers, different labels
-- ──────────────────────────────────────────────────────────────────────────

-- We demonstrate with Bool as a simple stand-in for "integer" predicates.
-- Two predicates on Bool that are equivalent: always-true vs. always-true.
-- More interestingly: (n ≡ n) vs. (Unit as prop).

module ArchiveBoxes where
  open import BMV.Data.Bool.Base using (Bool; true; false)
  open import BMV.Data.Unit.Base using (Unit; tt)

  -- Predicate 1: every Bool is in the archive (isProp Unit)
  -- Predicate 2: same thing, written differently
  P : Bool → Type ℓ-zero
  P _ = Unit

  Q : Bool → Type ℓ-zero
  Q _ = Unit

  isProp-P : (b : Bool) → isProp (P b)
  isProp-P b x y = refl

  isProp-Q : (b : Bool) → isProp (Q b)
  isProp-Q b x y = refl

  -- The two archive boxes are equal:
  boxes-equal : Σ Bool P ≡ Σ Bool Q
  boxes-equal = subtypeEquality isProp-P isProp-Q (λ _ → λ x → x) (λ _ → λ x → x)

-- ──────────────────────────────────────────────────────────────────────────
-- §4.5  The "labels do not matter" lemma
-- ──────────────────────────────────────────────────────────────────────────

-- More generally: if the underlying type A is the same and the predicates
-- are equivalent, the labels (names) on the subtypes do not affect their
-- mathematical content. The Σ-type captures the mathematical content.

labels-dont-matter : {A : Type ℓ} (P Q : A → Type ℓ')
                   → ((a : A) → isProp (P a))
                   → ((a : A) → isProp (Q a))
                   → ((a : A) → P a → Q a)
                   → ((a : A) → Q a → P a)
                   → Σ A P ≡ Σ A Q
labels-dont-matter P Q hP hQ f g = subtypeEquality hP hQ f g

{-
  What Cubical Agda demands here:
  - funExt: to assemble fiberwise propositional equalities P a ≡ Q a into
    a path of functions P ≡ Q : A → Type. This requires the interval type.
  - hPropExt (= ua ∘ propBiimpl→Equiv): to get P a ≡ Q a from a biimplication
    between mere propositions. This requires univalence (ua).
  - Σ-cong-snd: to lift fiberwise equalities B x ≡ B' x to Σ A B ≡ Σ A B'.
    This comes from BMV.Data.Sigma.Properties and uses transport on Σ-types.
  - The theorem is assembled from three components, none of which is new:
    propext (for fibers) + funExt (to assemble) + Σ-congruence (to lift).
  - Contrast with Coq: subtypeEquality is provable but requires propext as
    an axiom; the Σ-congruence is still needed; the proof structure is the same
    but propext is imported, not derived.
  - Contrast with Lean 4: subtypeEquality holds trivially — since Prop is
    proof-irrelevant, all predicates into Prop are extensionally equal if
    logically equivalent; the Σ-type (called Subtype in Lean) is determined
    by which elements satisfy the predicate, and this is a Set-level fact.
    No path-level content survives.
-}
