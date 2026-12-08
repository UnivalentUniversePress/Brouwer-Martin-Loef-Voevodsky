{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: The Cover Is the Counter
  ======================================
  "The covering space is the counter. Every loop in S¹ lifts to
   a path in the cover. The endpoint is the count."
                              — Crab, Around and Around, Round 7

  This file demands: the covering space perspective: each fiber helix(x)
  is the set of integer-indexed "lifts" of paths to x. The statement
  that the fiber transport acts by shifting integers requires PathP
  reasoning over the loop — native to Cubical Agda.
-}

module Ch13.CoverFiber where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; transportRefl; Σ; _,_)
open import BMV.Foundations.Transport
  using (substComposite)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ; _+_)
open import BMV.Data.Int.Properties
  using (isSetℤ; +Comm)
open import Ch13.Cover
  using (transport-helix-loop; transport-helix-symloop)
open import Ch13.RoundTripI
  using (windingℤLoop')

-- ──────────────────────────────────────────────────────────────────
-- §7.1  The fiber at base is ℤ
-- ──────────────────────────────────────────────────────────────────

helix-at-base : helix base ≡ ℤ
helix-at-base = refl

-- Every element of helix base is an integer:
fiber-at-base-is-ℤ : (n : helix base) → Σ ℤ (λ m → m ≡ n)
fiber-at-base-is-ℤ n = n , refl

-- ──────────────────────────────────────────────────────────────────
-- §7.2  Fiber transport shifts by the winding number
-- ──────────────────────────────────────────────────────────────────

-- The transport along a loop p shifts the fiber by the winding number of p.
-- For the generator loop: transport helix loop shifts by +1 (sucℤ).
-- For sym loop: transport helix (sym loop) shifts by -1 (predℤ).

-- Transport along loop^n shifts by n:
-- For p = intLoop n: transport (cong helix p) m ≡ m + n
-- We prove this for the generator first:

fiber-transport-loop : (m : ℤ) →
  transport (cong helix loop) m ≡ sucℤ m
fiber-transport-loop = transport-helix-loop

-- For refl: transport is identity (shifts by 0):
fiber-transport-refl : (m : ℤ) →
  transport (cong helix (refl {x = base})) m ≡ m
fiber-transport-refl m = transportRefl m

-- ──────────────────────────────────────────────────────────────────
-- §7.3  The encode function as fiber transport from 0
-- ──────────────────────────────────────────────────────────────────

-- encode base p reads off the integer endpoint after transporting 0
-- through the fiber family along the path p.
encode-is-fiber-transport : (p : ΩS¹) →
  encode base p ≡ transport (cong helix p) (pos 0)
encode-is-fiber-transport p = refl

-- ──────────────────────────────────────────────────────────────────
-- §7.4  The loop is a fiber path
-- ──────────────────────────────────────────────────────────────────

-- Every loop gives a path in the fiber product:
-- Given p : ΩS¹, the path lift of p takes (base, 0) to (base, encode p).
-- This is the type-theoretic "lift" of p to the covering space.

lift-of-loop : (p : ΩS¹) →
  Σ ℤ (λ n → transport (cong helix p) (pos 0) ≡ n)
lift-of-loop p = (encode base p , refl)

-- The cover IS the counter: every loop has a unique integer endpoint
-- determined by lifting to the helix fiber.
cover-is-counter : (p q : ΩS¹) →
  encode base p ≡ encode base q →
  transport (cong helix p) (pos 0) ≡ transport (cong helix q) (pos 0)
cover-is-counter p q h = h

-- ──────────────────────────────────────────────────────────────────
-- §7.5  The covering space universal property
-- ──────────────────────────────────────────────────────────────────

-- The covering map π : ℤ → S¹ (at the type level) sends each integer
-- to base, but the path structure records the winding number.
-- The universal property: any lift of a loop is determined by its endpoint.

-- Every path is determined by its fiber endpoint (given round-trips):
path-determined-by-endpoint : (p : ΩS¹) →
  p ≡ intLoop (encode base p)
path-determined-by-endpoint p =
  sym (decode-encode-base p)
  where
    open import BMV.HITs.S1.Base using (decodeEncode)
    decode-encode-base : (p : ΩS¹) → intLoop (encode base p) ≡ p
    decode-encode-base p = decodeEncode base p

{-
  What Cubical Agda demands here:
  - The type family helix : S¹ → Type₀ has a PathP structure over the
    loop of S¹: the path (ua sucEquiv : ℤ ≡ ℤ) in the universe.
  - The statement that transport (cong helix loop) m = sucℤ m holds
    definitionally via the Glue-type computation of ua.
  - "The cover is the counter" in type theory: every element of the
    fiber helix base = ℤ is an integer, and fiber transport acts by
    shifting — this is the covering space structure encoded purely
    in the type family, no topology required.
  - Contrast with Coq/HoTT: fiber transport lemmas require transport_pp
    and explicit transport_compose; PathP reasoning is replaced by
    explicit heterogeneous equality lemmas.
  - Contrast with Lean 4: PathP is unavailable; fiber transport over
    HITs requires HEq or explicit cast expressions. ✗
-}
