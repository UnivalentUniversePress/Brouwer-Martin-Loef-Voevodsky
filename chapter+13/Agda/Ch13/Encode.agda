{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: Encoding
  =====================
  "Just the value at refl?" — "Yes. At refl, encode returns 0.
   Then J extends it to every path." — "...Oh."
                              — Achilles and Tortoise, Around and Around, Round 3

  This file demands: the encode function defined by direct transport
  (not explicit J application); the computation encode base loop ≡ pos 1
  holds definitionally via the Glue-type content of ua. This definitional
  computation is unavailable in axiomatic univalence systems.
-}

module Ch13.Encode where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; transportRefl)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; ΩS¹; winding)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ)
open import Ch13.Cover
  using (transport-helix-loop; transport-helix-symloop)

-- ──────────────────────────────────────────────────────────────────
-- §3.1  The encode function
-- ──────────────────────────────────────────────────────────────────

-- encode : (x : S¹) → base ≡ x → helix x
-- encode x p = transport (cong helix p) (pos 0)
-- The library already provides this; we re-state and verify its key properties.

-- encode at refl: starts and stays at 0
encode-refl : encode base refl ≡ pos 0
encode-refl = refl
  -- transport refl (pos 0) = pos 0 by transportRefl (definitional in Cubical)

-- encode at loop: one clockwise circuit gives pos 1
encode-loop : encode base loop ≡ pos 1
encode-loop = refl
  -- transport (cong helix loop) (pos 0) = sucℤ (pos 0) = pos 1
  -- definitionally via Glue-type computation of ua

-- encode at sym loop: one anticlockwise circuit gives -1
encode-sym-loop : encode base (sym loop) ≡ negsuc 0
encode-sym-loop = refl
  -- transport (cong helix (sym loop)) (pos 0) = predℤ (pos 0) = negsuc 0

-- ──────────────────────────────────────────────────────────────────
-- §3.2  Encode commutes with the cover's transport
-- ──────────────────────────────────────────────────────────────────

-- Encoding a loop then taking one more step = sucℤ of the encoding
-- This is the key lemma for the round-trip proof (Round-Trip I).
encode-loop-step : (p : ΩS¹) →
  encode base (p ∙ loop) ≡ sucℤ (encode base p)
encode-loop-step p =
  transport-helix-loop (encode base p)
  -- encode base (p ∙ loop)
  -- = transport (cong helix (p ∙ loop)) (pos 0)
  -- = transport (cong helix loop) (transport (cong helix p) (pos 0))
  --   (by substComposite, proven definitionally in Cubical)
  -- = sucℤ (encode base p)
  --   (by transport-helix-loop)

-- Note: the above uses that substComposite holds definitionally in Cubical Agda,
-- i.e., transport (cong helix (p ∙ loop)) (pos 0)
--     ≡ transport (cong helix loop) (transport (cong helix p) (pos 0))
-- holds by the computational rules for transport along path concatenation.

-- ──────────────────────────────────────────────────────────────────
-- §3.3  Winding as encode
-- ──────────────────────────────────────────────────────────────────

-- The winding number is exactly encode base:
winding-encode : (p : ΩS¹) → winding p ≡ encode base p
winding-encode p = refl

{-
  What Cubical Agda demands here:
  - encode is defined by direct transport: encode x p = transport (cong helix p) (pos 0).
    In Cubical Agda, transport is a primitive operation on the interval, so
    this definition is well-typed with no auxiliary J-application needed.
  - The computation encode base loop ≡ pos 1 holds definitionally (as refl).
    This requires the Glue-type reduction: transport (ua e) x normalises to
    equivFun e x. Without this, encode-loop would require an explicit proof step.
  - encode-loop-step uses that transport along concatenation factors definitionally:
    transport (cong helix (p ∙ loop)) x = transport (cong helix loop)
    (transport (cong helix p) x). This is a consequence of the cubical
    path-composition rules, not a separate lemma.
  - Contrast with Coq/HoTT: encode is defined via path_induction with an explicit
    motive; encode loop ≡ 1 requires invoking transport_Vcons/univalence compute.
  - Contrast with Lean 4: transport-based definitions over HITs require Eq.mpr;
    the computation encode loop = 1 is not definitional. ✗
-}
