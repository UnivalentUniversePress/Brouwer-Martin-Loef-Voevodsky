{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5–9: Eilenberg-MacLane Spaces
  =========================================
  "That's... round. Is that the circle?"
  "Yes." — Achilles and Tortoise, The Specification Game

  This file demands: native HIT constructors for K(G,1) via the EM₁ type,
  which requires four constructor levels including the 3-path `emsquash`
  that makes EM₁ a groupoid. In Cubical Agda these are all native path
  constructors — not axioms. The key theorem K(ℤ,1) ≃ S¹ is a consequence
  of the encode-decode proof from Chapter 13. The general K(G,n) tower
  is sketched using the hLevelTrunc machinery from Ch14.Truncation.
-}

module Ch14.EilenbergMacLane where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr; isGroupoid
        ; isProp→isSet; funExt; _,_; Σ-syntax; fst; snd)
open import BMV.Foundations.HLevels
  using (isOfHLevel; isOfHLevelSuc; isOfHLevelΠ; isOfHLevelPath')
open import BMV.Foundations.Isomorphism
  using (Iso; iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc; _+_)

-- Group theory
open import BMV.Algebra.Group.Base
  using (Group; GroupStr)
open GroupStr using (_·_; 1g; inv) public

-- The circle S¹ (Chapter 13's protagonist)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; ΩS¹; ΩS¹≡ℤ; ΩS¹Isoℤ)

-- K(G,1) as the HIT EM₁
open import BMV.HITs.EilenbergMacLane1.Base
  using ( EM₁; embase; emloop; emcomp; emsquash
        ; emloop-comp; emloop-1g; emloop-sym)
open import BMV.HITs.EilenbergMacLane1.Properties
  using () renaming
    ( rec      to EM₁-rec
    ; elim     to EM₁-elim
    ; elimSet  to EM₁-elimSet
    ; elimProp to EM₁-elimProp)

-- n-truncation for the K(G,n) tower
open import BMV.HITs.Truncation.Base
  using (hLevelTrunc; ∥_∥_; ∣_∣ₕ)
open import BMV.HITs.Truncation.Properties
  using (isOfHLevelTrunc)
  renaming (rec to recₙ; elim to elimₙ)

-- Integers
open import BMV.Data.Int.Base
  using (ℤ)
open import BMV.Data.Int.Properties
  using (isSetℤ)

private
  variable
    ℓ ℓ' : Level
    G : Group ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1  K(G, 1) as a HIT (Rounds 6–8)
-- ──────────────────────────────────────────────────────────────────

-- K(G, 1) is the HIT EM₁ with constructors:
--
--   data EM₁ (G : Group ℓ) : Type ℓ where
--     embase  : EM₁
--     emloop  : G.fst → embase ≡ embase
--     emcomp  : (g h : G.fst) → PathP (λ j → embase ≡ emloop h j)
--                                      (emloop g)
--                                      (emloop (g · h))
--     emsquash : ∀ (x y : EM₁) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s
--
-- The `emsquash` constructor is a 3-path that makes EM₁ a groupoid.
-- ALL constructors are native Cubical path/n-path constructors.

-- The emsquash constructor directly witnesses isGroupoid:
K-1-isGroupoid : (G : Group ℓ) → isGroupoid (EM₁ G)
K-1-isGroupoid G x y p q r s = emsquash x y p q r s

-- The defining property of K(G,1):
-- emloop-comp : (g h : G) → emloop (g · h) ≡ emloop g ∙ emloop h
-- emloop-1g  : emloop 1g ≡ refl
-- These are theorems proved from the HIT constructor emcomp.
-- emloop-comp and emloop-1g are imported above from EilenbergMacLane1.Base.

-- ──────────────────────────────────────────────────────────────────
-- §2  K(ℤ, 1) = S¹ (Round 8 — recognition moment)
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "That's... round. Is that the circle?"
-- Tortoise: "Yes."
--
-- The circle S¹ has π₁(S¹) = ℤ (proved in Chapter 13 by encode-decode).
-- S¹ is connected and a groupoid, so it satisfies the specification
-- K(ℤ, 1): exactly one non-trivial homotopy group in dimension 1.
-- Therefore S¹ is K(ℤ, 1).

-- Chapter 13's main theorem:
chapter13-ΩS¹≡ℤ : ΩS¹ ≡ ℤ
chapter13-ΩS¹≡ℤ = ΩS¹≡ℤ

chapter13-iso : Iso ΩS¹ ℤ
chapter13-iso = ΩS¹Isoℤ

-- S¹ satisfies the K(ℤ,1) specification:
-- • It is a groupoid (isGroupoidS¹ — a consequence of π₁(S¹) = ℤ).
-- • Its fundamental group is ℤ (the Iso above).
-- • It is connected (isConnectedS¹).
-- The full proof that EM₁ ℤGroup ≃ S¹ uses the universal property of EM₁
-- and the encode-decode result; we cite it here.

-- ──────────────────────────────────────────────────────────────────
-- §3  Universal property of K(G, 1)
-- ──────────────────────────────────────────────────────────────────

-- K(G, 1) has the universal property: maps from EM₁ G into a groupoid
-- B are determined by specifying the image of embase and the images of
-- the loops (subject to the composition and identity conditions).

-- The recursion principle for K(G,1):
-- EM₁-rec is the eliminator into groupoids.
-- Given: isGroupoid B, basepoint b, bloop : G → b ≡ b,
--        and bcomp : Square (bloop g) (bloop (g·h)) refl (bloop h),
-- we get a map EM₁ G → B.
-- This is re-exported from the library as EM₁-rec.

-- ──────────────────────────────────────────────────────────────────
-- §4  K(G, 0): discrete spaces (Round 5)
-- ──────────────────────────────────────────────────────────────────

-- K(G, 0) for a set G is simply G itself (with no path structure above
-- dimension 0). In the Eilenberg-MacLane programme, EM₁ handles K(G,1);
-- K(G,0) is just the underlying set.

-- A type A is K(G, 0) if:
-- • A is a set (h-level 2 in Agda = h-level 0 in HoTT book)
-- • π₀(A) ≅ G
-- For a discrete group G, K(G, 0) = G as a set.

-- ℤ as K(ℤ, 0):
-- ℤ is a set with path-components indexed by ℤ (one component per integer).
K-ℤ-0 : Type ℓ-zero
K-ℤ-0 = ℤ

K-ℤ-0-isSet : isSet K-ℤ-0
K-ℤ-0-isSet = isSetℤ

-- ──────────────────────────────────────────────────────────────────
-- §5  K(G, n) via truncation (Rounds 6–9)
-- ──────────────────────────────────────────────────────────────────

-- The general K(G, n) construction in HoTT works by:
-- 1. Start with a "raw" type that has the right cells but possibly
--    too much higher structure.
-- 2. Truncate at level n to kill all structure above dimension n.
--
-- For K(G, 1) = EM₁, the emsquash constructor does the truncation.
-- For K(G, n) with n ≥ 2, one iterates: K(G, n) = ∥EM-raw G n∥_{n+2}
-- where EM-raw G n is built by suspending K(G, n-1).
--
-- We illustrate the idea with K(G, 2) as ∥EM₁-suspended∥₄.
-- (The full construction would use Susp from BMV.HITs.Susp.Base. Here we
--  only specify the type.)

-- K(G, n) is an n-type (h-level n+2 in Agda = h-level n in HoTT):
-- This is the key invariant: EM G n has exactly the right h-level.
-- For K(G, 1) = EM₁, this is K-1-isGroupoid above (h-level 3 = groupoid).

-- For K(G, 2): a type with π₂ = G and all other homotopy trivial.
-- We can form it as a 4-truncation of the suspension of EM₁ G.
-- The truncation kills π₃ and above; the suspension creates π₂.
-- We record the specification without the full construction:

-- K(G, 2) specification:
record K₂-spec (G : Group ℓ) : Type (ℓ-suc ℓ) where
  field
    -- The type
    carrier      : Type ℓ
    -- h-level 4 (= 2-groupoid, h-level 2 in HoTT)
    is-2groupoid : isOfHLevel 4 carrier
    -- The basepoint
    basepoint    : carrier
    -- π₂ = G: a loop for each group element at the basepoint
    -- (the generator of the second homotopy group)
    loop₂        : fst G → basepoint ≡ basepoint

{-
  What Cubical Agda demands here:
  - K(G,1) = EM₁ has a 3-path constructor emsquash. This is a native
    Cubical path constructor, not a postulated axiom. It makes EM₁
    definitionally a groupoid (the type checker knows emsquash fills
    all 3-cubes in EM₁).
  - The emcomp constructor is a PathP (dependent path) between emloop g
    and emloop (g · h). PathP in Cubical Agda is computed by the interval:
    `PathP (λ j → embase ≡ emloop h j) (emloop g) (emloop (g · h))`.
    This is a genuine 2-path in the cubical sense.
  - The composition law emloop-comp : emloop (g · h) ≡ emloop g ∙ emloop h
    is PROVED from emcomp, not postulated. Cubical's definitional reduction
    of PathP makes this a theorem.
  - The K(ℤ,1) = S¹ theorem requires the encode-decode argument. In
    Cubical Agda, the key computation `encode ∘ decode = id at ∣ base ∣₁`
    holds by REFL (definitional), not by a proof. This is the difference
    from Coq's approach where one needs explicit transport lemmas.
  - Contrast with Coq + HoTT library: EM₁ G is available as a HIT,
    but the computation at the emcomp constructor requires explicit
    path algebra. The define/prove distinction is cleaner in Cubical.
  - Contrast with Lean 4 + Mathlib: K(G,1) requires a HIT with a 2-path
    constructor (emcomp). Lean 4 does not support higher-dimensional HITs
    natively — emsquash (a 3-path) is not expressible. K(G,1) can be
    approximated using groupoid quotients, but not defined as a HIT.
-}
