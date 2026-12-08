{-# OPTIONS --cubical --safe #-}

{-
  Challenge 11: The Classical Comparison
  ========================================
  "In the classical proof, the cover is the real line ℝ."
  "In the synthetic proof, the cover is the type family code."
                   — Achilles and Tortoise, Around and Around, Round 11

  This file demands: an explicit comparison between the synthetic
  encode-decode proof and the classical topological proof. The synthetic
  proof requires no ℝ, no exponential map, no covering space machinery
  from differential geometry — only the HIT for S¹ and univalence.
  The postulates below name what the classical proof requires.
-}

module Ch13.ClassicalComparison where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_; Σ; _,_)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeEncode; windingℤLoop; ΩS¹≡ℤ)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc)
open import Ch13.Encode
  using (encode-loop; encode-sym-loop)

-- ──────────────────────────────────────────────────────────────────
-- §11.1  The synthetic proof in summary
-- ──────────────────────────────────────────────────────────────────

-- The synthetic proof of π₁(S¹) ≃ ℤ uses:
-- (1) The HIT definition of S¹ (from Chapter 12)
-- (2) The type family helix : S¹ → Type (defined by ua (sucEquiv))
-- (3) encode : (x : S¹) → base ≡ x → helix x  (by transport)
-- (4) decode : (x : S¹) → helix x → base ≡ x  (by S¹ elimination)
-- (5) Round-Trip I: encode∘decode = id (by integer induction)
-- (6) Round-Trip II: decode∘encode = id (by path induction / J)
-- None of these require ℝ, topology, or the exponential map.

-- The synthetic proof is complete with these two base computations:
synthetic-encode-loop : encode base loop ≡ pos 1
synthetic-encode-loop = encode-loop

synthetic-encode-symloop : encode base (sym loop) ≡ negsuc 0
synthetic-encode-symloop = encode-sym-loop

-- ──────────────────────────────────────────────────────────────────
-- §11.2  What the classical proof requires (as postulates)
-- ──────────────────────────────────────────────────────────────────

-- The classical proof of π₁(S¹, base) ≅ ℤ requires:
-- (a) ℝ as a topological space (Dedekind or Cauchy reals)
-- (b) The exponential map exp : ℝ → S¹ (a covering map)
-- (c) The lifting theorem: every path in S¹ lifts to ℝ
-- (d) The integer lattice ℤ ⊂ ℝ as the fiber over base

-- These would be postulated in the classical proof but are NOT available
-- in Cubical Agda with --safe. We record them as types that WOULD need
-- to be constructed:

-- The classical proof would need:
--   ClassicalRealNumbers : Type₀
--     (ℝ as Dedekind or Cauchy reals — a significant construction)
--   ClassicalCoveringMap : ClassicalRealNumbers → S¹
--     (the exponential map exp(2πi·): ℝ → S¹)
--   ClassicalPathLifting : (p : ΩS¹)(r₀ : ℝ) → Σ path lift-starts-at-r₀
--     (covering space path lifting theorem)
--   ClassicalIntegerFiber : fiber of ClassicalCoveringMap over base ≅ ℤ
--     (the integer lattice 2πℤ ⊂ ℝ)

-- Under --safe, postulates are forbidden. The classical proof's requirements
-- are DOCUMENTED here as comments, not as Agda declarations.
-- This is intentional: the synthetic proof requires NONE of the above.

-- ──────────────────────────────────────────────────────────────────
-- §11.3  The synthetic proof avoids all classical postulates
-- ──────────────────────────────────────────────────────────────────

-- The synthetic proof uses ONLY:
-- (1) The Cubical Agda HIT for S¹ (base, loop, and their eliminator)
-- (2) Univalence — proved as a theorem from Glue types (NOT an axiom)
-- (3) Path induction (J-rule) — the standard elimination rule
-- (4) Transport — primitive computation on the interval
-- (5) Integer arithmetic — from BMV.Data.Int

-- No differential geometry, no metric spaces, no continuity requirements.
-- The synthetic proof is philosophically stronger: it proves the theorem
-- purely from the type-theoretic IDENTITY of the circle, not from its
-- geometric STRUCTURE.

synthetic-proof-is-complete : ΩS¹ ≡ ℤ
synthetic-proof-is-complete = ΩS¹≡ℤ
-- This equality holds WITHOUT invoking any of the classical postulates.

-- The synthetic encode function:
synthetic-encode-is-transport : (p : ΩS¹) →
  encode base p ≡ transport (cong helix p) (pos 0)
synthetic-encode-is-transport p = refl

{-
  What Cubical Agda demands here:
  - The entire proof of ΩS¹ ≡ ℤ type-checks under {-# OPTIONS --cubical --safe #-},
    which permits NO classical postulates (no excluded middle, no choice,
    no ℝ as a primitive type).
  - The HIT S¹ and univalence (as a theorem) are the only non-standard ingredients.
  - The classical proof would require ClassicalRealNumbers (a significant
    construction), ClassicalCoveringMap (continuity structure), and
    ClassicalPathLifting (covering space theory) — none of which appear here.
  - The synthetic proof is MORE constructive than the classical proof:
    the winding number is computed, not just proved to exist.
  - Contrast with Coq/HoTT: both proofs are available; the synthetic one
    uses the HoTT library's cover definition and univalence axiom.
  - Contrast with Lean 4: the classical comparison would require Mathlib's
    manifold library; the synthetic proof is not available in the same form. ✗
-}
