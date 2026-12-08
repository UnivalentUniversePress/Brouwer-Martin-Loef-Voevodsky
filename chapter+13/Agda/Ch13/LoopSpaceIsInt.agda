{-# OPTIONS --cubical --safe #-}

{-
  Challenge 8: The Isomorphism
  =============================
  "So the loop space IS ℤ? Not just isomorphic to it?"
  "By univalence: yes."
  From the track: "And the identity type of that identity?"
                   — Achilles, Tortoise, Mu; Around and Around, Round 8

  This file demands: assembling the Iso ΩS¹ ℤ from the four components
  (encode, intLoop, windingℤLoop, decodeEncode), then applying isoToEquiv
  and ua to obtain ΩS¹ ≡ ℤ as an equality in the universe. isoToEquiv
  constructs the coherence path via interval filling — unique to Cubical Agda.
  Univalence here is a THEOREM, not an axiom.
-}

module Ch13.LoopSpaceIsInt where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.Foundations.Univalence
  using (ua)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeEncode; windingℤLoop; ΩS¹Isoℤ; ΩS¹≡ℤ)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ)
open import Ch13.RoundTripI
  using (windingℤLoop')
open import Ch13.RoundTripII
  using (decodeEncode')

-- ──────────────────────────────────────────────────────────────────
-- §8.1  Assembling the Iso
-- ──────────────────────────────────────────────────────────────────

-- The four components:
-- 1. encode base   : ΩS¹ → ℤ    (forward function)
-- 2. intLoop       : ℤ → ΩS¹    (inverse function)
-- 3. windingℤLoop' : encode base (intLoop n) ≡ n    (right inverse)
-- 4. decodeEncode' : intLoop (encode base p) ≡ p    (left inverse)

-- Our own Iso, built from our proofs:
ΩS¹IsoℤOurs : Iso ΩS¹ ℤ
ΩS¹IsoℤOurs = iso (encode base) intLoop windingℤLoop' (decodeEncode' base)

-- The library's Iso (for comparison):
ΩS¹Isoℤ' : Iso ΩS¹ ℤ
ΩS¹Isoℤ' = ΩS¹Isoℤ

-- ──────────────────────────────────────────────────────────────────
-- §8.2  The homotopy equivalence
-- ──────────────────────────────────────────────────────────────────

-- isoToEquiv converts the Iso to a half-adjoint equivalence.
-- The coherence path is constructed by Kan filling (interval operations).
-- This is a non-trivial construction unique to Cubical Agda's computational model.

-- Univalence as a THEOREM (not an axiom):
-- isoToEquiv is proved from Glue types; ua is proved from isoToEquiv.

ΩS¹≃ℤ : ΩS¹ ≃ ℤ
ΩS¹≃ℤ = isoToEquiv ΩS¹IsoℤOurs

-- ──────────────────────────────────────────────────────────────────
-- §8.3  The principal theorem: ΩS¹ ≡ ℤ
-- ──────────────────────────────────────────────────────────────────

-- By univalence (as a theorem in Cubical Agda):
-- ΩS¹ ≡ ℤ as an equality of types in Type₀.
-- The loop space of S¹ IS the integers.

ΩS¹≡ℤ' : ΩS¹ ≡ ℤ
ΩS¹≡ℤ' = ua ΩS¹≃ℤ

-- Mu's question: "And the identity type of that identity?"
-- The identity type of (ΩS¹ ≡ ℤ) is itself a type — the type of paths
-- between the two paths ΩS¹≡ℤ' and ΩS¹≡ℤ.
-- This is a higher path type: the 2-paths between two universe equalities.
-- It is not empty (it contains refl ∙ refl, etc.) but the full characterisation
-- requires computing π₂(Type₀) — which is beyond this chapter.

-- ──────────────────────────────────────────────────────────────────
-- §8.4  The library's result (for reference)
-- ──────────────────────────────────────────────────────────────────

-- The library proves ΩS¹≡ℤ = ua (isoToEquiv ΩS¹Isoℤ).
-- Our ΩS¹≡ℤ' is the same construction with our own round-trip proofs.

library-result : ΩS¹ ≡ ℤ
library-result = ΩS¹≡ℤ

{-
  What Cubical Agda demands here:
  - isoToEquiv (from BMV.Foundations.Isomorphism) converts an Iso A B
    into a half-adjoint equivalence A ≃ B by computing the coherence path
    via a Kan filling operation. The coherence is a concrete interval expression,
    not a postulate.
  - ua (from BMV.Foundations.Univalence) converts the equivalence into
    a path in the universe. In Cubical Agda, ua is PROVED from Glue types —
    it is not an axiom. This is the key distinction from Coq+HoTT.
  - The result ΩS¹ ≡ ℤ is an equality of types in Type₀, witnessed by a
    concrete path in the universe. This path can be transported along:
    any predicate on ΩS¹ transfers to ℤ and vice versa.
  - Contrast with Coq/HoTT: requires equiv_adjointify + univalence axiom;
    going from quasi-inverse to half-adjoint requires separate isequiv_adjointify;
    ua is an axiom.
  - Contrast with Lean 4: ua produces a propositional equality in Prop
    (if ΩS¹ lives in Prop), losing the universe-level content. ✗
-}
