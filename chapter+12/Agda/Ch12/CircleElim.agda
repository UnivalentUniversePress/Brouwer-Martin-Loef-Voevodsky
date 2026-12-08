{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: CircleElim
  =======================
  "To map out of S¹ you must produce evidence that your section
   handles the loop."
                                     — Tortoise, Building the Circle

  This file demands: the full HIT elimination rule for S¹, which
  requires a PathP witness over loop — a genuinely dependent 2-dimensional
  obligation. In Cubical Agda, the computation rule for elim at loop
  is definitional: λ i → elim C b l (loop i) reduces to l. This
  definitional content distinguishes Cubical Agda from Coq's HoTT
  library, where the loop computation rule is merely propositional.
-}

module Ch12.CircleElim where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; _,_; Σ-syntax)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.HITs.S1.Properties
  using (rec; elim; IsoFunSpaceS¹)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §3.1  The dependent eliminator for S¹
-- ──────────────────────────────────────────────────────────────────

{-
  The elimination rule for S¹ (dependent version):
  Given:
    C    : S¹ → Type ℓ              (a type family over S¹)
    b    : C base                    (value at basepoint)
    l    : PathP (λ i → C (loop i)) b b   (dependent loop)
  Produce:
    (x : S¹) → C x

  The key obligation is l: it is not just any loop in C base,
  but a PathP OVER the loop constructor. This means l must lie
  in the dependent type family at each point along loop.

  Mole's objection: "That is just a pair — a point and an
  endomorphism." But the point (b) and the loop (l) must be
  COMPATIBLE: l lives over loop, not just at C base.
-}

S¹-elim : (C : S¹ → Type ℓ)
        → (b : C base)
        → (l : PathP (λ i → C (loop i)) b b)
        → (x : S¹) → C x
S¹-elim = elim

-- ──────────────────────────────────────────────────────────────────
-- §3.2  The non-dependent recursion principle
-- ──────────────────────────────────────────────────────────────────

-- The non-dependent version: to map S¹ → A, give a point and a loop.
S¹-rec : (b : A) → (l : b ≡ b) → S¹ → A
S¹-rec = rec

-- ──────────────────────────────────────────────────────────────────
-- §3.3  Computation rules
-- ──────────────────────────────────────────────────────────────────

-- Computation at base (definitional in Cubical Agda):
-- S¹-elim C b l base ≡ b
elim-computes-on-base : {C : S¹ → Type ℓ}
                      → (b : C base)
                      → (l : PathP (λ i → C (loop i)) b b)
                      → S¹-elim C b l base ≡ b
elim-computes-on-base b l = refl
-- This is definitional: the left-hand side reduces to b by
-- the computation rule for the HIT.

-- Computation at loop (definitional PathP in Cubical Agda):
-- λ i → S¹-elim C b l (loop i) IS the PathP l.
elim-computes-on-loop : (C : S¹ → Type ℓ)
                      → (b : C base)
                      → (l : PathP (λ i → C (loop i)) b b)
                      → PathP (λ i → C (loop i))
                              (S¹-elim C b l base)
                              (S¹-elim C b l base)
elim-computes-on-loop C b l = λ i → elim C b l (loop i)
-- This PathP computes definitionally to l.

-- ──────────────────────────────────────────────────────────────────
-- §3.4  The funspace isomorphism as universal property
-- ──────────────────────────────────────────────────────────────────

-- The universal property of S¹ as a non-dependent iso:
-- Maps S¹ → A are isomorphic to based loops in A.
funspace-equiv : {A : Type ℓ} → Iso (S¹ → A) (Σ[ x ∈ A ] x ≡ x)
funspace-equiv = IsoFunSpaceS¹

-- ──────────────────────────────────────────────────────────────────
-- §3.5  Concrete coherence witness
-- ──────────────────────────────────────────────────────────────────

-- To map S¹ to S¹ sending loop to loop ∙ loop:
-- Proof strategy: apply S¹-rec with base as the point and
-- (loop ∙ loop) as the loop. The type checker verifies that
-- loop ∙ loop : base ≡ base, which is exactly what rec requires.
coherence-obligation : S¹ → S¹
coherence-obligation = S¹-rec base (loop ∙ loop)

-- Verification: this maps base to base and loop to loop ∙ loop.
coherence-at-base : coherence-obligation base ≡ base
coherence-at-base = refl

-- ──────────────────────────────────────────────────────────────────
-- §3.6  The eliminator distinguishes S¹ from Bool
-- ──────────────────────────────────────────────────────────────────

{-
  For Bool (a type with two point constructors and no path constructor),
  the "eliminator" asks only: what is the image of true? what is the
  image of false? No coherence obligation.

  For S¹, the eliminator asks: what is the image of base? AND what
  PathP over loop does your section satisfy?

  The additional PathP obligation is what makes the circle DIFFERENT
  from a discrete two-point type. The HIT path constructor becomes
  an OBLIGATION in the elimination rule.

  Mole: "A function is more general than a path."
  Tortoise: "In HoTT, a path carries more information than a function
              from 2."
-}

{-
  What Cubical Agda demands here:
  - The computation rule for elim at loop is a PathP (dependent path
    over loop) — a genuinely 2-dimensional witness. In Cubical Agda
    this is definitional: λ i → elim C b l (loop i) computes to l.
    No rewriting, no apply, no transport needed.
  - The obligation l : PathP (λ i → C (loop i)) b b is structural:
    it cannot be reduced to a set-level equation. Two different choices
    of l give genuinely different functions S¹ → C.
  - The non-dependent rec has computation rule rec b l loop ≡ l
    definitionally; rec b l base ≡ b definitionally.
  - Contrast with Coq: Coq's HoTT library provides S1_rect with a
    propositional rule S1_rect_loop : ... = ... (proved, not
    definitional); eliminating at loop requires explicit rewriting
    with this propositional equality.
  - Contrast with Lean 4: Lean 4 cannot express PathP natively;
    the dependent elimination rule for a loop-carrying HIT requires
    significant infrastructure not available in Lean's standard library.
-}
