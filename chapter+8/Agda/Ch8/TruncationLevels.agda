{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: TruncationLevels
  ================================
  "The n-truncation of a type A, written ‖A‖_n, is a new type that retains
   only the structure of A up to level n, and equates everything above."
                                    — Tortoise, The Spectrum of Sameness

  This file demands: that the n-truncation be treated as a genuine higher
  inductive type (HIT), defined with a path constructor that squashes all
  (n+1)-cells. In Cubical Agda, this is native: the HIT computes. In Lean 4,
  general n-truncation is not available. The elimination principle has
  genuine computational content: it reduces on the point constructor.
-}

module Ch8.TruncationLevels where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; isProp; isSet; isContr
        ; isContr→isProp; isProp→isSet)
open import BMV.Foundations.HLevels
  using ( isOfHLevel; isOfHLevelSuc; isPropIsOfHLevel)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)

-- The propositional truncation HIT: ‖A‖₁
open import BMV.HITs.PropositionalTruncation.Base
  using (∥_∥₁; ∣_∣₁; squash₁)
open import BMV.HITs.PropositionalTruncation.Properties
  using (isPropPropTrunc)
  renaming (rec to rec₁)

-- The set truncation HIT: ‖A‖₂
open import BMV.HITs.SetTruncation.Base
  using (∥_∥₂; ∣_∣₂; squash₂)

-- The groupoid truncation HIT: ‖A‖₃
open import BMV.HITs.GroupoidTruncation.Base
  using (∥_∥₃; ∣_∣₃; squash₃)

-- The general n-truncation HIT
open import BMV.HITs.Truncation.Base
  using (hLevelTrunc; ∥_∥_; ∣_∣ₕ)
open import BMV.HITs.Truncation.Properties
  using (isOfHLevelTrunc)
  renaming (rec to recTrunc)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §5.1  The propositional truncation: ‖A‖₁ (h-level 1 = isProp)
-- ──────────────────────────────────────────────────────────────────

-- ‖A‖₁ is a HIT with:
--   ∣_∣₁ : A → ‖A‖₁           (the inclusion)
--   squash₁ : (x y : ‖A‖₁) → x ≡ y   (the squashing constructor)

-- ‖A‖₁ is a proposition:
propTrunc-is-prop : isProp (∥ A ∥₁)
propTrunc-is-prop = isPropPropTrunc

-- Universal property: any function A → B where B is a proposition
-- factors uniquely through ‖A‖₁.
propTrunc-rec : isProp B → (A → B) → ∥ A ∥₁ → B
propTrunc-rec = rec₁

-- The difference between "there exists a path" and "here is the path":
-- ‖A‖₁ retains only the fact of inhabitation, not the specific witness.

-- ──────────────────────────────────────────────────────────────────
-- §5.2  The set truncation: ‖A‖₂ (h-level 2 = isSet)
-- ──────────────────────────────────────────────────────────────────

-- ‖A‖₂ is a HIT with:
--   ∣_∣₂ : A → ‖A‖₂           (the inclusion)
--   squash₂ : ∀ x y (p q : x ≡ y), p ≡ q   (squashes 2-cells)

-- ‖A‖₂ is a set:
setTrunc-is-set : isSet (∥ A ∥₂)
setTrunc-is-set = squash₂

-- ──────────────────────────────────────────────────────────────────
-- §5.3  The groupoid truncation: ‖A‖₃ (h-level 3 = isGroupoid)
-- ──────────────────────────────────────────────────────────────────

-- ‖A‖₃ squashes all 3-cells:
--   squash₃ : ∀ x y (p q : x ≡ y) (r s : p ≡ q), r ≡ s

groupoidTrunc-is-groupoid : isSet (∥ A ∥₃ ≡ ∥ A ∥₃ → ∥ A ∥₃)
  → ∀ (x y : ∥ A ∥₃) → isSet (x ≡ y)
groupoidTrunc-is-groupoid _ x y p q = squash₃ x y p q

-- ──────────────────────────────────────────────────────────────────
-- §5.4  The general n-truncation: ‖A‖_n
-- ──────────────────────────────────────────────────────────────────

-- ‖A‖_n is a HIT at h-level n. The library uses ℕ-indexed h-levels
-- (0 = contractible, 1 = prop, 2 = set, etc.)

-- The general truncation is at the correct h-level:
trunc-at-level : (n : ℕ) → isOfHLevel n (∥ A ∥ n)
trunc-at-level n = isOfHLevelTrunc n

-- The inclusion:
trunc-inclusion : (n : ℕ) → A → ∥ A ∥ n
trunc-inclusion n a = ∣ a ∣ₕ

-- The recursor: any function A → B where B is an n-type
-- factors through ‖A‖_n.
trunc-rec : (n : ℕ) → isOfHLevel n B → (A → B) → ∥ A ∥ n → B
trunc-rec n hB f = recTrunc hB f

-- ──────────────────────────────────────────────────────────────────
-- §5.5  Truncation as selective forgetting
-- ──────────────────────────────────────────────────────────────────

-- Taking the propositional truncation of ℕ:
-- ‖ℕ‖₁ says "there exists a natural number" without recording which one.
open import BMV.Data.Nat.Base using (ℕ) renaming (zero to nzero; suc to nsuc)

-- Any n : ℕ gives an element of ‖ℕ‖₁:
n-in-trunc : ℕ → ∥ ℕ ∥₁
n-in-trunc n = ∣ n ∣₁

-- But we cannot recover the specific n from ‖ℕ‖₁:
-- (The map ∥ℕ‖₁ → ℕ would require choosing among proof-irrelevant elements)

-- The information is lost: this is the "photographic plate" effect —
-- long exposure squashes individual moments into a blur.

-- ──────────────────────────────────────────────────────────────────
-- §5.6  The Mole's world and truncation
-- ──────────────────────────────────────────────────────────────────

-- In the Mole's world (under UIP), every type is already a set, so
-- the set-truncation ‖A‖₂ would be isomorphic to A for any set A.
-- The propositional truncation ‖A‖₁ would also collapse any proposition to itself.
-- There would be no need to truncate further.

-- In Cubical Agda, the truncation HITs are needed because types genuinely
-- live at different h-levels, and the machine that flattens higher structure
-- cannot be trivialised.

{-
  What Cubical Agda demands here:
  - The propositional truncation ∥_∥₁ is a genuine HIT with a path
    constructor squash₁; the type checker enforces that the squashing
    path is a path in ∥A∥₁, not merely an assertion. The elimination
    principle requires that the target type be a proposition (for rec₁).
  - The set truncation ∥_∥₂ and groupoid truncation ∥_∥₃ are similarly
    native HITs; their h-level conditions are verified by the type checker.
  - The general hLevelTrunc / ∥_∥_ is a HIT defined via the HubAndSpoke
    construction; isOfHLevelTrunc is a proved theorem showing the truncation
    is at the correct level.
  - In Cubical Agda, the elimination principle for ∥A∥_n computes on ∣a∣ₕ:
    the result is (f a), not an opaque term — genuine computational content.
  - Contrast with Coq: ∥A∥₁ (Prop-valued truncation) and set-quotients are
    available; the general n-truncation requires a higher-inductive type
    extension (available in HoTT Coq). ✓ (with HITs)
  - Contrast with Lean 4: only the propositional truncation (Prop) and
    Quotient (set-level) are available; the general n-truncation is not
    available; the tower of truncations cannot be expressed. ✗
-}
