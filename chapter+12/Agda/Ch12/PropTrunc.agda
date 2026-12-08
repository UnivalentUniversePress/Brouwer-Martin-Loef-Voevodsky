{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: PropTrunc
  ======================
  "The Mole's floor. Reached from above."
                                     — Crab, Building the Circle

  This file demands: the propositional truncation ∥_∥₁ as a HIT with
  a path constructor squash₁ : (x y : ∥ A ∥₁) → x ≡ y. In Cubical
  Agda, squash₁ has definitional computational content — transporting
  along squash₁ x y is definitionally the identity on any contractible
  fibre. This is the difference between a native HIT path constructor
  and a proof-irrelevance axiom: in HoTT, ∥_∥₁ is constructed FROM
  proof-relevance by adding a path constructor, not imposed from outside.
-}

module Ch12.PropTrunc where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; isContr; _,_; Σ-syntax)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.HITs.PropositionalTruncation.Base
  using (∥_∥₁; ∣_∣₁; squash₁)
open import BMV.HITs.PropositionalTruncation.Properties
  using ( isPropPropTrunc; rec; propTruncIdempotent≃
        ; propTruncIdempotent)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §7.1  The propositional truncation HIT
-- ──────────────────────────────────────────────────────────────────

{-
  The propositional truncation ∥ A ∥₁ is specified by:
    data ∥_∥₁ (A : Type ℓ) : Type ℓ where
      ∣_∣₁  : A → ∥ A ∥₁                       -- the inclusion
      squash₁ : (x y : ∥ A ∥₁) → x ≡ y         -- the path constructor

  The path constructor squash₁ forces ∥ A ∥₁ to be a mere proposition
  (h-level -1): any two elements are equal. This is the HIT mechanism
  for constructing the propositional truncation FROM WITHIN HoTT,
  not by importing proof-irrelevance as an axiom.

  Crab: "The Mole's floor. Reached from above."
  Achilles: "We can CONSTRUCT the Mole's world from inside HoTT?"
  Tortoise: "Yes. Truncation is a HIT."

  The Mole's world (h-level -1) is not eliminated — it is RECOVERED
  as the special case where all elements are identified by a path
  constructor. This is a reconciliation, not a defeat.
-}

-- ──────────────────────────────────────────────────────────────────
-- §7.2  ∥ A ∥₁ is a mere proposition
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: squash₁ provides the required path directly.
-- For any x y : ∥ A ∥₁, squash₁ x y : x ≡ y.
PropTrunc-isProp : isProp (∥ A ∥₁)
PropTrunc-isProp = isPropPropTrunc

-- Alternative direct proof using squash₁:
PropTrunc-isProp-direct : isProp (∥ A ∥₁)
PropTrunc-isProp-direct x y = squash₁ x y

-- ──────────────────────────────────────────────────────────────────
-- §7.3  The recursion principle
-- ──────────────────────────────────────────────────────────────────

-- To map out of ∥ A ∥₁ into a proposition P, give a map A → P.
-- The isProp P hypothesis is the coherence obligation for squash₁:
-- since P is a proposition, the image of squash₁ x y is automatically
-- reflexivity in P.
PropTrunc-rec : isProp B → (A → B) → ∥ A ∥₁ → B
PropTrunc-rec = rec

-- ──────────────────────────────────────────────────────────────────
-- §7.4  Mole's world reconstructed: idempotency of truncation
-- ──────────────────────────────────────────────────────────────────

-- If A is already a proposition, truncating it does nothing.
-- Proof strategy: propTruncIdempotent≃ from the library.
Moles-world-is-trunc : isProp A → ∥ A ∥₁ ≃ A
Moles-world-is-trunc = propTruncIdempotent≃

-- As a path (via univalence):
Moles-world-is-trunc-path : isProp A → ∥ A ∥₁ ≡ A
Moles-world-is-trunc-path = propTruncIdempotent

-- This says: if A already lives at the Mole's floor (h-level -1),
-- then the HIT ∥ A ∥₁ is equivalent to A itself. The truncation
-- collapses to nothing when applied to an already-collapsed type.

-- ──────────────────────────────────────────────────────────────────
-- §7.5  Image via PropTrunc
-- ──────────────────────────────────────────────────────────────────

-- The image of a function f : A → B is the sub-type of B consisting
-- of elements with a merely-inhabited preimage.
image : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → B → Type _
image f b = ∥ (Σ[ a ∈ _ ] f a ≡ b) ∥₁

-- The image is proof-irrelevant: each element of the image type is
-- a truncated existential, hence a proposition.
image-isProp : {A : Type ℓ} {B : Type ℓ'} (f : A → B) (b : B)
             → isProp (image f b)
image-isProp f b = isPropPropTrunc

-- ──────────────────────────────────────────────────────────────────
-- §7.6  squash₁ is a path constructor, not an axiom
-- ──────────────────────────────────────────────────────────────────

{-
  Key observation: squash₁ x y : x ≡ y is a path constructor in the HIT
  definition. This means:

  1. It has COMPUTATIONAL CONTENT: transporting a value v : P x along
     squash₁ x y gives a value of type P y, computed definitionally.

  2. It is PROOF-RELEVANT in the sense that squash₁ x y is a genuine
     term of the path type — it is not declared as an axiom that
     collapses all proofs.

  3. The recursion principle requires isProp P as a coherence condition:
     this ensures that the image of squash₁ x y is trivial (reflexivity),
     which is necessary for the recursion to be well-defined.

  Contrast with Coq's Prop: in Coq, propositions in Prop are
  proof-irrelevant by definition — no path constructor is needed.
  The squash₁ constructor is invisible to the type checker in Coq.

  Contrast with Lean 4: Lean 4's Nonempty lives in Prop and is
  definitionally proof-irrelevant; squash₁ is not a path constructor
  but a coercion that lives below the kernel's visibility threshold.
-}

{-
  What Cubical Agda demands here:
  - squash₁ : (x y : ∥ A ∥₁) → x ≡ y is a path constructor in the
    HIT definition — it provides a canonical path between any two
    inhabitants, which is definitionally respected by transport.
    Transport along squash₁ x y computes definitionally.
  - The recursion principle requires isProp P as a coherence obligation:
    this is the HIT's way of enforcing that the path constructor is
    respected. Without isProp P, there would be no guarantee that the
    image of squash₁ x y in P is trivial.
  - propTruncIdempotent≃ uses the universal property of ∥_∥₁: since
    any proposition P → ∥ P ∥₁ is trivially constructed (by ∣_∣₁),
    and ∥ P ∥₁ → P follows from isProp P (via rec), these are mutually
    inverse.
  - Contrast with Coq: Coq's PropositionalTruncation in the HoTT library
    is an axiom (not a HIT); squash is an axiom with no computation
    rule; proof-irrelevance in Prop is definitional rather than
    constructive.
  - Contrast with Lean 4: Lean 4's propositional truncation lives in
    Prop where proof-irrelevance holds definitionally; squash₁ as a
    path constructor is invisible; the HIT aspect is lost.
-}
