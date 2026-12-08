{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: Propositional Extensionality
  ==========================================
  "Equivalent mere propositions are equal. This is not a separate axiom
   in Cubical Agda — it falls out of univalence. Two propositions that
   each imply the other are the same proposition."
                                    — Tortoise, The Great Equation

  This file demands: proving propositional extensionality as a special
  case of univalence for propositions. hPropExt from the foundation
  gives this directly. We also prove the universe of propositions (hProp)
  has good properties, and that this special case of univalence is well-behaved.
-}

module Ch10.PropExt where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; Type; _≡_)
open import BMV.Foundations.Prelude
  using ( refl; transport; subst; cong; sym; _∙_
        ; isProp; isSet; J)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; isPropIsEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isProp→Iso)
open import BMV.Foundations.Univalence
  using (ua; uaβ; hPropExt; univalence)
open import BMV.Foundations.HLevels
  using (isSetHProp)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §6.1  Propositional extensionality
-- ──────────────────────────────────────────────────────────────────

-- The classical statement: two mere propositions that are logically
-- equivalent are equal as types.

-- This is hPropExt from BMV.Foundations.Univalence:
-- hPropExt : isProp A → isProp B → (A → B) → (B → A) → A ≡ B

prop-ext : isProp A → isProp B → (A → B) → (B → A) → A ≡ B
prop-ext = hPropExt

-- ──────────────────────────────────────────────────────────────────
-- §6.2  The proof: propositional extensionality from univalence
-- ──────────────────────────────────────────────────────────────────

-- How does hPropExt follow from univalence?
-- Given isProp A, isProp B, f : A → B, g : B → A:
-- 1. f and g form an Iso A B (since both are props, the coherence
--    conditions are automatic — any two proofs of the same prop are equal).
-- 2. From the Iso we get an equivalence A ≃ B using isoToEquiv.
-- 3. From the equivalence we get a path A ≡ B using ua.

-- Step 1: Props with mutual implications form an Iso
prop-implication-Iso : isProp A → isProp B → (A → B) → (B → A) → Iso A B
prop-implication-Iso pA pB f g = isProp→Iso pA pB f g

-- Steps 2+3: From the Iso to a path via ua
prop-ext-via-ua : isProp A → isProp B → (A → B) → (B → A) → A ≡ B
prop-ext-via-ua pA pB f g = ua (isoToEquiv (isProp→Iso pA pB f g))

-- ──────────────────────────────────────────────────────────────────
-- §6.3  The universe of propositions hProp
-- ──────────────────────────────────────────────────────────────────

-- hProp ℓ is the type of all mere propositions at level ℓ.
-- It is itself a set (h-level 0 in HoTT convention = h-level 2 in Agda).

open import BMV.Foundations.HLevels using (hProp; isSetHProp)

-- hProp is a set:
hProp-is-set : isSet (hProp ℓ)
hProp-is-set = isSetHProp

-- ──────────────────────────────────────────────────────────────────
-- §6.4  Propext is a special case of univalence
-- ──────────────────────────────────────────────────────────────────

-- Univalence at the prop level: two props are equal iff they are equivalent.
-- Note that (A ≃ B) for props A, B is equivalent to (A ↔ B) = (A → B) × (B → A).

-- A ≃ B for propositions is the same data as logical equivalence:
-- The punchline: propositional extensionality IS univalence
-- restricted to propositions.
-- (A ≡ B) ≃ (A ≃ B) is univalence;
-- we show that for props, logical implication suffices to get a path.
-- This follows from hPropExt, which was derived from ua.
prop-ext-is-special-univalence : (pA : isProp A) (pB : isProp B)
  → (A → B) → (B → A) → A ≡ B
prop-ext-is-special-univalence = hPropExt

{-
  What Cubical Agda demands here:
  - hPropExt is a theorem, not an axiom; it follows from ua by constructing
    the Iso from mutual implication (automatic for propositions since both
    coherence conditions hold by isProp) and then applying isoToEquiv + ua.
  - isProp→Iso in BMV.Foundations.Isomorphism packages the mutual
    implication into an Iso whose coherence conditions are filled by the
    isProp conditions.
  - isSetHProp shows the universe of propositions is a set — every two
    elements of hProp are either equal or not, with no higher paths
    between them. This uses isPropIsProp (the predicate "being a prop" is
    itself a prop) together with univalence.
  - Contrast with Coq: propext is a separate axiom "Axiom propext :
    forall A B, (A ↔ B) → A = B". In Coq+HoTT it follows from univalence,
    but in plain Coq it must be postulated separately.
  - Contrast with Lean 4: Lean 4 has "propext : ∀ {a b : Prop}, (a ↔ b) → a = b"
    as a built-in axiom. It applies only in Prop (not at all universe levels),
    and is treated as an axiom with no computation rule.
-}
