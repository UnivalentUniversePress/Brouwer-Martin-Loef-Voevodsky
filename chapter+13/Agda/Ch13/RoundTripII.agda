{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: The Second Round-Trip
  ====================================
  "By J, it suffices to prove at refl." — "Just refl? For every loop?"
  From somewhere on the track: "And who encodes the encoder?"
                   — Tortoise and Achilles; Mu, Around and Around, Round 6

  This file demands: decode∘encode = id, proved by path induction (J).
  The base case decode(encode(refl)) ≡ refl holds definitionally in
  Cubical Agda — both encode refl = pos 0 and decode (pos 0) = refl
  reduce by computation rules, making the J-application immediate.
-}

module Ch13.RoundTripII where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; transportRefl; J)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeEncode)

-- ──────────────────────────────────────────────────────────────────
-- §6.1  The second round-trip identity
-- ──────────────────────────────────────────────────────────────────

-- decodeEncode : (x : S¹) → (p : base ≡ x) → decode x (encode x p) ≡ p
-- This is the library's decodeEncode; we re-prove it from scratch.

-- First, verify the base case definitionally:
-- decode base (encode base refl)
-- = decode base (pos 0)      (by encode base refl = pos 0, definitional)
-- = intLoop (pos 0)          (by decode base = intLoop, definitional)
-- = refl                     (by intLoop (pos 0) = refl, definitional)
decodeEncode-refl : decode base (encode base refl) ≡ refl
decodeEncode-refl = refl
  -- All three steps are definitional in Cubical Agda.
  -- The proof term is refl — a 0-dimensional witness.

-- The full second round-trip by J:
-- Motive: Q x p = decode x (encode x p) ≡ p
-- Base case (x = base, p = refl): decodeEncode-refl = refl
-- J extends this to all x : S¹ and p : base ≡ x.
decodeEncode' : (x : S¹) → (p : base ≡ x) → decode x (encode x p) ≡ p
decodeEncode' x p = J (λ y q → decode y (encode y q) ≡ q) refl p

-- ──────────────────────────────────────────────────────────────────
-- §6.2  Why J works here
-- ──────────────────────────────────────────────────────────────────

-- The J-rule says: to prove P x p for all x : S¹ and p : base ≡ x,
-- it suffices to prove P base refl.
-- Here P x p = (decode x (encode x p) ≡ p).
-- At x = base and p = refl:
--   decode base (encode base refl)
--   = decode base (pos 0)     [encode refl = pos 0, definitional]
--   = intLoop (pos 0)         [decode base = intLoop, definitional]
--   = refl                    [intLoop (pos 0) = refl, definitional]
-- So the base case is refl : refl ≡ refl.
-- J's universal property then gives the full statement.

-- Mu's question: "And who encodes the encoder?"
-- The J-rule encodes the encoder:
-- The encode function is defined by path induction (implicitly via transport).
-- The decode∘encode proof uses J explicitly.
-- J is the primitive path eliminator — it is not proved by anything deeper.
-- The regress terminates at J.

-- Verify agreement with library's decodeEncode (propositionally equal):
-- Both prove the same type; we use decodeEncode from the library in later files.

{-
  What Cubical Agda demands here:
  - The motive for J is Q x p = decode x (encode x p) ≡ p, which lives in
    Type₀ (not Prop). In Cubical Agda, this is perfectly valid: path types
    over arbitrary types are first-class.
  - The base case decodeEncode-refl = refl holds definitionally because:
    (1) encode base refl = transport refl (pos 0) = pos 0 (by transportRefl)
    (2) decode base (pos 0) = intLoop (pos 0) = refl (by definition)
    Both reductions are definitional in Cubical Agda's computation model.
  - J from BMV.Foundations.Prelude applies to any motive; in particular
    to motive Q above.
  - Contrast with Coq/HoTT: the base case requires two explicit rewrite steps
    (encode_refl and intLoop_zero) that are propositional rather than definitional;
    path_induction applies after those rewrites.
  - Contrast with Lean 4: Eq.rec (Lean's J) cannot handle a motive in Type
    (it must live in Prop); the theorem cannot be stated in the intended form. ✗
-}
