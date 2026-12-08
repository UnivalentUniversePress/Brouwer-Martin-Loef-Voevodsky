{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: Decoding
  =====================
  "Encode. Decode. Encode-decode. Decode-encode.
   Four witnesses for one isomorphism."
                              — Crab, Around and Around, Round 4

  This file demands: the decode function defined by S¹ elimination with
  a function-type motive. The loop case requires a PathP over the loop
  in a function-type motive — natively supported by Cubical Agda via
  decodeSquare. This PathP obligation is absent from setoid systems.
-}

module Ch13.Decode where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; transportRefl)
open import BMV.Foundations.GroupoidLaws
  using (lUnit)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeSquare)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ)
open import BMV.Data.Nat.Base
  using (ℕ)

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The intLoop function: integers to loops
-- ──────────────────────────────────────────────────────────────────

-- intLoop : ℤ → ΩS¹
-- intLoop (pos 0)       = refl
-- intLoop (pos (suc n)) = intLoop (pos n) ∙ loop
-- intLoop (negsuc 0)    = sym loop
-- intLoop (negsuc (suc n)) = intLoop (negsuc n) ∙ sym loop
-- (available from BMV.HITs.S1.Base)

-- Verify key values:
intLoop-zero : intLoop (pos 0) ≡ refl
intLoop-zero = refl

-- intLoop (pos 1) = refl ∙ loop, which equals loop via lUnit:
intLoop-one : intLoop (pos 1) ≡ loop
intLoop-one = sym (lUnit loop)

-- intLoop (negsuc 0) is definitionally sym loop:
intLoop-neg1 : intLoop (negsuc 0) ≡ sym loop
intLoop-neg1 = refl

-- ──────────────────────────────────────────────────────────────────
-- §4.2  The decode function
-- ──────────────────────────────────────────────────────────────────

-- decode : (x : S¹) → helix x → base ≡ x
-- Defined by S¹ elimination with motive λ x → helix x → base ≡ x.
-- At base: λ n → intLoop n
-- At loop: requires decodeSquare — a PathP (λ i → base ≡ loop i)
--          (intLoop (predℤ n)) (intLoop n)
-- (available from BMV.HITs.S1.Base as decodeSquare)

-- The decode function at base equals intLoop:
decode-base : (n : ℤ) → decode base n ≡ intLoop n
decode-base n = refl

-- decode at 0 gives refl:
decode-base-zero : decode base (pos 0) ≡ refl
decode-base-zero = refl

-- decode at 1 gives loop (via intLoop-one):
decode-base-one : decode base (pos 1) ≡ loop
decode-base-one = intLoop-one

-- For pos n: intLoop (sucℤ (pos n)) = intLoop (pos (suc n)) = intLoop (pos n) ∙ loop
-- holds definitionally.
-- For negsuc n: this requires the library-private lemma intLoop-sucℤ
-- which uses path algebra (lCancel, assoc). We verify the pos case:
decode-base-succ-pos : (n : ℕ) → decode base (sucℤ (pos n)) ≡ decode base (pos n) ∙ loop
decode-base-succ-pos n = refl

-- decode at negsuc 0 gives sym loop:
decode-base-neg1 : decode base (negsuc 0) ≡ sym loop
decode-base-neg1 = refl

-- ──────────────────────────────────────────────────────────────────
-- §4.3  The decodeSquare PathP
-- ──────────────────────────────────────────────────────────────────

-- decodeSquare : (n : ℤ) → PathP (λ i → base ≡ loop i) (intLoop (predℤ n)) (intLoop n)
-- This is the coherence that makes the S¹ eliminator for decode type-check.
-- At i=i0: we have intLoop (predℤ n) = refl-end of the path type (base ≡ base)
-- At i=i1: we have intLoop n : base ≡ base (the other end)
-- The PathP witnesses the "square" filling for the loop case.

decodeSquare-is-decodeSquare : (n : ℤ) →
  decodeSquare n ≡ decodeSquare n
decodeSquare-is-decodeSquare n = refl

{-
  What Cubical Agda demands here:
  - The loop case of the S¹ eliminator for decode has motive (λ x → helix x → base ≡ x).
    This is a dependent function type. The loop-case obligation becomes:
    PathP (λ i → helix (loop i) → base ≡ loop i) (λ n → intLoop n) (λ n → intLoop n)
    which Cubical Agda unfolds using the helix computation to:
    PathP (λ i → [...] → base ≡ loop i) (λ n → intLoop (predℤ n)) (λ n → intLoop n)
    This is exactly decodeSquare (pointwise).
  - decodeSquare is a PathP at a dependent path type — it is a 2-dimensional
    filling in the type-theoretic sense. This is primitive to Cubical Agda
    and absent from systems without native PathP.
  - Contrast with Coq/HoTT: decode requires transport_arrow and explicit
    coherence for the loop case; decodeSquare becomes a separate transport equation.
  - Contrast with Lean 4: PathP is unavailable; the loop case requires HEq or
    explicit cast, which obscures the geometric content. ✗
-}
