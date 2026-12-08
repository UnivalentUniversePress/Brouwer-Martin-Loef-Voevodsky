{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: Set Truncation
  ============================
  "Set-level. K(G,0). A discrete space." — Crab, through the door slot.

  This file demands: the set-truncation HIT ∥A∥₂ with its squash₂
  path constructor, which forces all parallel paths between any two
  points to be equal. The universal property requires eliminating
  into a set (not merely a proposition). This is the boundary between
  the Mole's world (∥A∥₁) and the higher structure: ∥A∥₂ is the
  Mole's natural habitat — he can navigate here — but it is already
  one level above what he considers fundamental.
-}

module Ch14.SetTruncation where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr; isGroupoid
        ; isProp→isSet
        ; funExt; _,_; Σ-syntax; fst; snd)
open import BMV.Foundations.HLevels
  using (isOfHLevel; isOfHLevelSuc; isOfHLevelΠ; isOfHLevelPath')
open import BMV.Foundations.Isomorphism
  using (Iso; iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)

-- Set truncation as a HIT
open import BMV.HITs.SetTruncation.Base
  using (∥_∥₂; ∣_∣₂; squash₂)
open import BMV.HITs.SetTruncation.Properties
  using ( isSetSetTrunc; rec; elim
        ; setTruncUniversal
        ; setTruncIdempotent≃; setTruncIdempotent
        ; map)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1  Set truncation ‖A‖₀ as a HIT (Round 5)
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, ∥A∥₂ is defined natively as:
--
--   data ∥_∥₂ (A : Type ℓ) : Type ℓ where
--     ∣_∣₂  : A → ∥ A ∥₂
--     squash₂ : ∀ (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q
--
-- The path constructor squash₂ makes ∥A∥₂ a set (h-level 0 in
-- HoTT book convention, h-level 2 in Agda's HLevel numbering).
-- This is the "development bath" that kills all path-homotopy structure.

-- ∥A∥₂ is a set:
setTrunc-isSet : isSet ∥ A ∥₂
setTrunc-isSet = isSetSetTrunc

-- The truncation map |–| : A → ∥A∥₂ (the "development process")
truncate₀ : A → ∥ A ∥₂
truncate₀ = ∣_∣₂

-- ──────────────────────────────────────────────────────────────────
-- §2  Universal property of ‖A‖₀ (Round 5 — Crab's five fingers)
-- ──────────────────────────────────────────────────────────────────

-- Every map A → B where B is a set factors uniquely through ∥A∥₂.
-- This is the universal property: ∥A∥₂ is the "best" set receiving
-- a map from A — its path-components are exactly those of A.

-- The universal property as an equivalence:
setTrunc-universalProperty
  : isSet B
  → (∥ A ∥₂ → B) ≃ (A → B)
setTrunc-universalProperty isSetB = setTruncUniversal isSetB

-- The factorisation: every f : A → B (into a set) lifts to f̄ : ∥A∥₂ → B
setTrunc-factor
  : isSet B
  → (A → B)
  → ∥ A ∥₂ → B
setTrunc-factor = rec

-- The factorisation computes on points:
setTrunc-factor-computes
  : (isSetB : isSet B)
  → (f : A → B)
  → (a : A)
  → setTrunc-factor isSetB f ∣ a ∣₂ ≡ f a
setTrunc-factor-computes isSetB f a = refl

-- ──────────────────────────────────────────────────────────────────
-- §3  Set truncation as the set of path-components (Round 5)
-- ──────────────────────────────────────────────────────────────────

-- ∥A∥₂ computes the set π₀(A) of path-components of A.
-- Two points a, b : A are in the same component iff ∣a∣₂ = ∣b∣₂.
-- Tortoise: "All paths within each component have been identified."

-- If A is already a set, set-truncation is idempotent:
setTrunc-idempotent : isSet A → ∥ A ∥₂ ≡ A
setTrunc-idempotent = setTruncIdempotent

-- ──────────────────────────────────────────────────────────────────
-- §4  K(G, 0) as a discrete space (Round 5 — The Mole's habitat)
-- ──────────────────────────────────────────────────────────────────

-- K(G, 0) is simply a set with the right structure.
-- For the trivial group {e}, K({e}, 0) = Unit (the one-element set).
-- For ℤ, K(ℤ, 0) = ℤ as a discrete type.
-- In general, K(G, 0) for G a set (discrete group) is just G itself.

-- A worked example: Bool as K(ℤ/2, 0)
-- (The two path-components correspond to the two elements of ℤ/2.)
open import BMV.Data.Bool.Base
  using (Bool; true; false)
open import BMV.Data.Bool.Properties
  using (isSetBool)

-- Bool is already a set, so it is its own set-truncation:
Bool-as-K₀ : ∥ Bool ∥₂ ≡ Bool
Bool-as-K₀ = setTruncIdempotent isSetBool

-- The path-component map sends Bool to itself:
π₀-Bool : ∥ Bool ∥₂
π₀-Bool = ∣ true ∣₂

-- The two components are distinct (not path-equal):
-- ∣true∣₂ and ∣false∣₂ are distinct elements of ∥Bool∥₂.
-- (This would require Bool's discreteness to prove formally;
--  we record the types.)
true-component : ∥ Bool ∥₂
true-component = ∣ true ∣₂

false-component : ∥ Bool ∥₂
false-component = ∣ false ∣₂

-- ──────────────────────────────────────────────────────────────────
-- §5  Functoriality of set truncation (Round 10)
-- ──────────────────────────────────────────────────────────────────

-- A map f : A → B induces ∥f∥ : ∥A∥₂ → ∥B∥₂
setTrunc-map : (A → B) → ∥ A ∥₂ → ∥ B ∥₂
setTrunc-map = map

-- Composition of set-truncation maps:
-- ∥g ∘ f∥ = ∥g∥ ∘ ∥f∥  (by the universal property and funext)
-- The proof uses: both sides agree on ∣a∣₂ by refl,
-- and the result type is a set (paths in ∥C∥₂ form a set).
setTrunc-comp
  : (f : A → B) (g : B → C)
  → (x : ∥ A ∥₂)
  → setTrunc-map (λ a → g (f a)) x ≡ setTrunc-map g (setTrunc-map f x)
setTrunc-comp f g = elim (λ x → isProp→isSet (isOfHLevelPath' 1 isSetSetTrunc _ _)) (λ a → refl)

{-
  What Cubical Agda demands here:
  - The HIT ∥A∥₂ has a 2-path constructor squash₂ : ∀ (x y : ∥A∥₂)
    (p q : x ≡ y) → p ≡ q. This is a genuine cubical 2-path — a
    square — not a propositional axiom. It forces the identity types
    of ∥A∥₂ to be propositions (i.e., ∥A∥₂ is a set).
  - The eliminator `rec` computes definitionally: rec isSet f ∣a∣₂
    reduces to f a. This gives setTrunc-factor-computes by refl.
  - The set-truncation universal property (setTruncUniversal) is a
    theorem following from the HIT eliminator.
  - Univalence is used (as a theorem, not an axiom) in
    setTruncIdempotent to convert ≃ to ≡.
  - Contrast with Coq + HoTT library: set truncation is a HIT with
    a squash2 path constructor, same approach. The UA conversion is
    also done via univalence.
  - Contrast with Lean 4 + Mathlib: Lean's `Quotient` type gives
    set truncation for setoids (equivalence relations). The HIT
    `Trunc` is Prop-valued. For set-level quotients, Lean works well,
    but ∥A∥₂ as a HIT-defined set with squash₂ as a path constructor
    is not available natively — one must define it via `Setoid` or
    `Quotient`. The Mole is content here (this is his world), but
    the path constructor squash₂ cannot be expressed.
-}
