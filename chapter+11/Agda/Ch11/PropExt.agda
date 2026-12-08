{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: Propositional Extensionality
  ==========================================
  "Two propositions that are logically equivalent are equal. The two arguments
   for the same proposition — they look different — different sequences of
   symbols — but they are elements of the same proposition, and all elements
   of a proposition are equal."
                                           — Achilles, The Mathematician's Dream

  This file demands: the combination of ua (univalence) and propBiimpl→Equiv
  (the fact that logically equivalent mere propositions form an equivalence).
  propext is a *corollary* of univalence in Cubical Agda, not an axiom.
-}

module Ch11.PropExt where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst
        ; isProp; isSet; _,_; Σ)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv; propBiimpl→Equiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; hPropExt)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §3.1  Mere propositions: the h-level -1 types
-- ──────────────────────────────────────────────────────────────────────────

-- A mere proposition is a type with at most one element: any two inhabitants
-- are equal. This is h-level -1 (or HLevel 1 in Agda).

isProp-explicit : (P : Type ℓ) → Type ℓ
isProp-explicit P = (x y : P) → x ≡ y

-- The isProp predicate is already in the library; we record its meaning.
isProp-is-what-you-think : (P : Type ℓ) → isProp P ≡ ((x y : P) → x ≡ y)
isProp-is-what-you-think P = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §3.2  Logically equivalent propositions form an equivalence
-- ──────────────────────────────────────────────────────────────────────────

-- If P and Q are both propositions and we have maps P → Q and Q → P,
-- then P ≃ Q. This uses the fact that for propositions, any two fibers
-- are contractible (at most one element means every fiber is a sub-singleton).

prop-biimpl-to-equiv : {P Q : Type ℓ}
                     → isProp P → isProp Q
                     → (P → Q) → (Q → P)
                     → P ≃ Q
prop-biimpl-to-equiv hP hQ f g = propBiimpl→Equiv hP hQ f g

-- ──────────────────────────────────────────────────────────────────────────
-- §3.3  Propositional extensionality: the main theorem
-- ──────────────────────────────────────────────────────────────────────────

-- Propext: logically equivalent mere propositions are equal.
-- Proof: construct an equivalence from the biimplication, then apply ua.

propext : {P Q : Type ℓ}
        → isProp P → isProp Q
        → (P → Q) → (Q → P)
        → P ≡ Q
propext hP hQ f g = hPropExt hP hQ f g
-- hPropExt is exactly this: it combines propBiimpl→Equiv with ua.
-- Module: BMV.Foundations.Univalence

-- Direct proof (unfolded) for clarity:
propext-unfolded : {P Q : Type ℓ}
                 → isProp P → isProp Q
                 → (P → Q) → (Q → P)
                 → P ≡ Q
propext-unfolded hP hQ f g = ua (propBiimpl→Equiv hP hQ f g)

-- ──────────────────────────────────────────────────────────────────────────
-- §3.4  The two-proofs-are-equal theorem
-- ──────────────────────────────────────────────────────────────────────────

-- As a special case: for any proposition P, any two proofs are equal.
-- (This follows from the definition of isProp, not from propext directly,
--  but it is the motivating fact.)

two-proofs-equal : {P : Type ℓ} → isProp P → (p q : P) → p ≡ q
two-proofs-equal hP p q = hP p q

-- The "two scraps of paper" theorem: if P ≡ Q and both are proved,
-- the proofs are equal as inhabitants of the same type.
scraps-are-equal : {P : Type ℓ} (hP : isProp P) (proof₁ proof₂ : P) → proof₁ ≡ proof₂
scraps-are-equal = two-proofs-equal

-- ──────────────────────────────────────────────────────────────────────────
-- §3.5  Propext applied: even and div-by-two
-- ──────────────────────────────────────────────────────────────────────────

-- The dialogue example: isEven and isDivByTwo are logically equivalent
-- propositions for every integer. Under propext, they are equal.
-- We demonstrate the structure with a simple example over Bool.

module PropExtExample where
  open import BMV.Data.Bool.Base using (Bool; true; false)

  -- Two trivially equivalent propositions: True and True
  -- (Using ⊤ — but more interestingly, two different presentations)
  open import BMV.Data.Unit.Base using (Unit; tt)

  -- isProp Unit (the standard proof)
  isProp-Unit : isProp Unit
  isProp-Unit tt tt = refl

  -- Two propositions: P = Unit, Q = Unit (same type, trivially equal)
  -- Less trivially: wrap them in records or use propext on two equivalent props

  -- The dialogue example structure: two props, same truth value ↔ same type
  same-proposition-different-names : Unit ≡ Unit
  same-proposition-different-names = propext isProp-Unit isProp-Unit (λ x → x) (λ x → x)
  -- This is just refl in disguise (both are Unit), but the proof goes through
  -- propext: construct equivalence from biimplication, apply ua.

{-
  What Cubical Agda demands here:
  - ua: the function (A ≃ B) → (A ≡ B), proved in BMV.Foundations.Univalence
    via Glue types. This is a THEOREM in Cubical Agda, not an axiom.
  - propBiimpl→Equiv: the construction of an equivalence from a biimplication
    between mere propositions; uses isProp to show fibers are contractible.
  - The combination hPropExt = ua ∘ propBiimpl→Equiv provides propext directly.
  - Propext is a COROLLARY of univalence, not a separate axiom. In Coq+HoTT,
    propext must be added as a separate axiom. In Lean 4, propext holds
    trivially because Prop is proof-irrelevant — but this collapses the
    proof-relevant content that makes propext interesting.
  - Contrast with Coq: propext is an axiom (Coq.Logic.PropExtensionality);
    it does NOT follow from the Coq univalence axiom alone without additional work.
  - Contrast with Lean 4: propext holds for free (every Prop is a subsingleton),
    but this means the proof content is invisible — you cannot ask "which proof?"
    because all proofs are definitionally equal. The mathematical content is lost.
-}
