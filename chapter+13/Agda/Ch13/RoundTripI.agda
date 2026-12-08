{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: The First Round-Trip
  ==================================
  "That was the easy direction. Now we need decode(encode(p)) = p
   for all loops p." — "Loops? All of them?" —
   "Path induction handles all of them at once."
                   — Achilles and Tortoise, Around and Around, Round 5

  This file demands: encode∘decode = id, proved by integer induction.
  The key step uses substComposite from BMV.Foundations.Transport
  (transport along concatenation = composition of transports) plus
  the cover's computation rule transport-helix-loop.
-}

module Ch13.RoundTripI where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; transportRefl)
open import BMV.Foundations.Transport
  using (substComposite)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; windingℤLoop)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)
open import Ch13.Cover
  using (transport-helix-loop; transport-helix-symloop)

-- ──────────────────────────────────────────────────────────────────
-- §5.1  The first round-trip identity
-- ──────────────────────────────────────────────────────────────────

-- windingℤLoop : (n : ℤ) → winding (intLoop n) ≡ n
-- i.e., encode base (intLoop n) ≡ n
-- This is the library's windingℤLoop; we re-prove it from scratch.

-- Base case: encode base (intLoop (pos 0)) ≡ pos 0
-- intLoop (pos 0) = refl, encode base refl = pos 0 by transportRefl.
encode-intLoop-zero : encode base (intLoop (pos 0)) ≡ pos 0
encode-intLoop-zero = refl

-- Positive inductive step: if encode base (intLoop (pos n)) ≡ pos n
-- then encode base (intLoop (pos (suc n))) ≡ pos (suc n).
-- intLoop (pos (suc n)) = intLoop (pos n) ∙ loop (definitionally)
-- encode base (intLoop (pos n) ∙ loop)
-- = transport (cong helix (intLoop (pos n) ∙ loop)) (pos 0)
-- = transport (cong helix loop) (transport (cong helix (intLoop (pos n))) (pos 0))
--   by substComposite (transport along concatenation factors)
-- = sucℤ (encode base (intLoop (pos n)))
--   by transport-helix-loop
-- = sucℤ (pos n) = pos (suc n)   by induction hypothesis

encode-intLoop-pos : (n : ℕ) → encode base (intLoop (pos n)) ≡ pos n
encode-intLoop-pos zero    = refl
encode-intLoop-pos (suc n) =
  substComposite helix (intLoop (pos n)) loop (pos 0)
  ∙ transport-helix-loop (transport (cong helix (intLoop (pos n))) (pos 0))
  ∙ cong sucℤ (encode-intLoop-pos n)

-- Negative inductive step: encode base (intLoop (negsuc n)) ≡ negsuc n
-- intLoop (negsuc 0) = sym loop
-- encode base (sym loop) = transport (cong helix (sym loop)) (pos 0) = predℤ (pos 0) = negsuc 0

encode-intLoop-negsuc : (n : ℕ) → encode base (intLoop (negsuc n)) ≡ negsuc n
encode-intLoop-negsuc zero    = refl
  -- encode base (sym loop) = predℤ (pos 0) = negsuc 0 (definitional)
encode-intLoop-negsuc (suc n) =
  substComposite helix (intLoop (negsuc n)) (sym loop) (pos 0)
  ∙ transport-helix-symloop (transport (cong helix (intLoop (negsuc n))) (pos 0))
  ∙ cong predℤ (encode-intLoop-negsuc n)

-- The full first round-trip: encode base (intLoop n) ≡ n for all n : ℤ
windingℤLoop' : (n : ℤ) → encode base (intLoop n) ≡ n
windingℤLoop' (pos n)    = encode-intLoop-pos n
windingℤLoop' (negsuc n) = encode-intLoop-negsuc n

-- Note: windingℤLoop' and windingℤLoop are propositionally equal
-- (both prove the same type), but proving this formally would require
-- integer induction to show they agree pointwise.

{-
  What Cubical Agda demands here:
  - substComposite from BMV.Foundations.Transport: transport along
    path concatenation factors as composition of transports:
    subst P (p ∙ q) x ≡ subst P q (subst P p x).
    This is the key lemma that unfolds the inductive step.
  - transport-helix-loop from Ch13.Cover: transport along helix loop = sucℤ.
    This is the cover's computation rule, which holds definitionally in
    Cubical Agda via Glue types.
  - The induction proceeds by case-splitting on ℤ = pos ℕ | negsuc ℕ
    and then inducting on the ℕ argument. This is structural recursion
    on the constructors of ℤ, available natively in Cubical Agda.
  - Contrast with Coq/HoTT: uses Int_ind; requires transport_pp (the
    transport-along-concat lemma) in place of substComposite; the
    computation steps are propositional rather than definitional.
  - Contrast with Lean 4: Int.induction_on; transport steps require
    Eq.mpr manipulations that do not normalise automatically. ✗
-}
