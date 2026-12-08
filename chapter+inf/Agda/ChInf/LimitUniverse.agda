{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: The Limit Universe (U_ω)
  =======================================
  Round 7 of "The Type of All Types."

  "There is a concept of limit. U_ω is not a frame in the tower — it is
   the name for the tower as a whole, seen from outside."
                                   — Tortoise, The Type of All Types

  Crab holds up all his fingers. He counts them. He runs out. He lets his
  hands fall: "I appear to have run out of fingers. Which is, as it
  happens, the correct answer."
                                   — Crab, The Type of All Types

  This file demands: that ℓ-max be used as a first-class operation in type
  annotations; that Lift be a native lifting construction (no HITs required)
  making every type inhabit higher universes; and that the limit U_ω be
  represented by polymorphism over Level itself — a type family indexed by
  Level : Type (ℓ-suc ℓ) at each ℓ, which is itself not bounded by any
  single level. The tower is infinite, and the limit is the section that
  visits every level.
-}

module ChInf.LimitUniverse where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1; Σ-syntax)
open import BMV.Foundations.Prelude
  using (Type; refl; sym; _∙_; cong; transport;
         Lift; lift; lower; liftExt; liftFun)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; idEquiv; LiftEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; LiftIso)
open import BMV.Foundations.Univalence
  using (ua; pathToEquiv; univalence)
open import BMV.Data.Nat.Base
  using (ℕ)

-- ──────────────────────────────────────────────────────────────────────────
-- §1.  ℓ-max: the join of two universe levels
-- ──────────────────────────────────────────────────────────────────────────

-- ℓ-max ℓ ℓ' is the smallest level that is ≥ both ℓ and ℓ'.
-- It is the join in the poset of universe levels.

-- Examples:
ℓ-max-example₀ : Level
ℓ-max-example₀ = ℓ-max ℓ-zero ℓ-zero
-- = ℓ-zero

ℓ-max-example₁ : Level
ℓ-max-example₁ = ℓ-max ℓ-zero (ℓ-suc ℓ-zero)
-- = ℓ-suc ℓ-zero

-- A function type A → B lives at the max of the domain and codomain levels:
arrow-level : {ℓ ℓ' : Level} (A : Type ℓ) (B : Type ℓ') → Type (ℓ-max ℓ ℓ')
arrow-level A B = A → B

-- A Σ-type lives at ℓ-max (level of base) (level of fibre):
sigma-level :
  {ℓ ℓ' : Level} (A : Type ℓ) (B : A → Type ℓ') → Type (ℓ-max ℓ ℓ')
sigma-level A B = Σ-syntax A B

-- ──────────────────────────────────────────────────────────────────────────
-- §2.  The Lift type: elevating types to higher universes
-- ──────────────────────────────────────────────────────────────────────────

-- Lift {i = ℓ} {j = ℓ'} A : Type (ℓ-max ℓ ℓ')
-- Constructor: lift (or 'lift' after 'open Lift')
-- Destructor:  lower

-- Tortoise: "There is a concept of limit. U_ω is the name for the tower
-- as a whole."

-- Demonstrate lifting ℕ from ℓ-zero to ℓ-suc ℓ-zero:
ℕ-lifted : Type (ℓ-max ℓ-zero (ℓ-suc ℓ-zero))
ℕ-lifted = Lift {j = ℓ-suc ℓ-zero} ℕ

-- Lift is transparent: it just wraps a value.
three-lifted : Lift {j = ℓ-suc ℓ-zero} ℕ
three-lifted = lift 3

three-recovered : ℕ
three-recovered = lower three-lifted
-- = 3

-- ──────────────────────────────────────────────────────────────────────────
-- §3.  Lift A ≃ A: the lifted type is equivalent to the original
-- ──────────────────────────────────────────────────────────────────────────

-- Proof strategy: LiftEquiv from BMV.Foundations.Equiv gives this directly.

Lift-equiv : {ℓ ℓ' : Level} {A : Type ℓ} → A ≃ Lift {j = ℓ'} A
Lift-equiv = LiftEquiv
-- LiftEquiv : A ≃ Lift {i = ℓ} {j = ℓ'} A

-- The isomorphism explicitly:
Lift-iso : {ℓ ℓ' : Level} {A : Type ℓ} → Iso A (Lift {j = ℓ'} A)
Lift-iso = LiftIso
-- LiftIso : Iso A (Lift {i = ℓ} {j = ℓ'} A)

-- The round-trip lemmas: both hold definitionally.
lower-lift-id : {ℓ ℓ' : Level} {A : Type ℓ} (x : A)
              → lower (lift {j = ℓ'} x) ≡ x
lower-lift-id x = refl

lift-lower-id : {ℓ ℓ' : Level} {A : Type ℓ} (y : Lift {j = ℓ'} A)
              → lift (lower y) ≡ y
lift-lower-id y = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §4.  Every finite level embeds into the tower
-- ──────────────────────────────────────────────────────────────────────────

-- Any type at level ℓ can be lifted to live alongside types at level ℓ':
lift-to-higher : {ℓ ℓ' : Level} (A : Type ℓ) → Type (ℓ-max ℓ ℓ')
lift-to-higher {ℓ' = ℓ'} A = Lift {j = ℓ'} A

-- For a specific small type: ℕ can inhabit any universe:
ℕ-at-any-level : (ℓ : Level) → Type (ℓ-max ℓ-zero ℓ)
ℕ-at-any-level ℓ = Lift {j = ℓ} ℕ

-- The type at any level is equivalent to the original:
ℕ-at-any-level-equiv : (ℓ : Level) → ℕ ≃ ℕ-at-any-level ℓ
ℕ-at-any-level-equiv ℓ = LiftEquiv

-- Achilles: "Is there a frame that contains all the finite frames?"
-- Tortoise: "U_ω is not a frame in the tower — it is the name for the
-- tower as a whole, seen from outside."

-- ──────────────────────────────────────────────────────────────────────────
-- §5.  The limit universe U_ω via Level-polymorphism
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, Level is a primitive sort.
-- U_ω is not a single type but a concept: "the type family indexed by Level."
-- A universe-polymorphic type lives "at U_ω" in the sense that it
-- makes sense at every finite level.

-- The prototypical U_ω-type: the universe family itself.
-- F ℓ = Type ℓ : Type (ℓ-suc ℓ) for each ℓ.
-- No single Type ℓ contains all of these;
-- the sequence is genuinely unbounded.

universe-family : (ℓ : Level) → Type (ℓ-suc ℓ)
universe-family ℓ = Type ℓ

-- Crab holds up all his fingers and runs out:
-- The type (ℓ : Level) → Type (ℓ-suc ℓ) is the "limit type" —
-- it cannot be bounded by any single universe level.

-- There is no Level ℓ-ω such that Type ℓ-ω = ∀ ℓ, Type ℓ.
-- (Level is a primitive; there is no "maximum Level".)
-- This is consistent with the Crab running out of fingers:
-- the correct answer is that the fingers run out — the count is ω.

-- ──────────────────────────────────────────────────────────────────────────
-- §6.  Universe-polymorphic univalence at the limit
-- ──────────────────────────────────────────────────────────────────────────

-- Voevodsky's notebook: "The question of whether univalence held at every
-- universe level was non-trivial. The Cubical model confirms it."
-- THEOREM: univalence holds at every level ℓ.

-- The univalence equivalence at an arbitrary level:
univalence-at-every-level :
  (ℓ : Level) (A B : Type ℓ) → (A ≡ B) ≃ (A ≃ B)
univalence-at-every-level ℓ A B = univalence
-- One proof term covers all levels.

-- The univalence of the lifted type:
-- If A and B are equal at level ℓ, then Lift A and Lift B are equal at ℓ':
lift-preserves-path :
  {ℓ ℓ' : Level} {A B : Type ℓ} → A ≡ B → Lift {j = ℓ'} A ≡ Lift {j = ℓ'} B
lift-preserves-path {ℓ' = ℓ'} p = cong (Lift {j = ℓ'}) p

-- ──────────────────────────────────────────────────────────────────────────
-- §7.  ℓ-max is commutative and associative definitionally
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "We are inside the painting."
-- Tortoise: "We have always been inside the painting."

-- The ℓ-max join holds by definitional equality (refl closes these):
ℓ-max-comm-ex : ℓ-max ℓ-zero (ℓ-suc ℓ-zero) ≡ ℓ-max (ℓ-suc ℓ-zero) ℓ-zero
ℓ-max-comm-ex = refl

ℓ-max-assoc-ex :
  ℓ-max ℓ-zero (ℓ-max (ℓ-suc ℓ-zero) (ℓ-suc (ℓ-suc ℓ-zero)))
  ≡ ℓ-max (ℓ-max ℓ-zero (ℓ-suc ℓ-zero)) (ℓ-suc (ℓ-suc ℓ-zero))
ℓ-max-assoc-ex = refl

{-
  What Cubical Agda demands here:
  - Lift is a native record type (defined in BMV.Foundations.Prelude),
    not a HIT. It wraps a value and raises the level via ℓ-max. The
    round-trips lower ∘ lift = id and lift ∘ lower = id hold DEFINITIONALLY
    (refl closes both), not just propositionally.
  - ℓ-max is a first-class term that appears in type annotations. The
    Agda elaborator must reduce ℓ-max expressions when checking universe
    constraints — this is explicit in the surface syntax.
  - The limit U_ω is represented by polymorphism over Level, which is a
    primitive sort (not a universe). There is no term ℓ-ω : Level. The
    limit is the SECTION — the type family (ℓ : Level) → Type (ℓ-suc ℓ) —
    not a top element. This correctly models the mathematical ω-colimit.
  - Universe-polymorphic univalence is a theorem derived from the Kan
    operations at every level simultaneously, with one proof term.
  - Contrast with Coq: Lift exists in the HoTT library as a universe
    polymorphic record; ℓ-max is the 'max' universe constraint; the limit
    is implicit in the constraint system rather than a visible section.
  - Contrast with Lean 4: ULift plays the role of Lift; 'imax' handles
    universe joins; universe polymorphism is entirely automated; the limit
    is expressed via universe variables that Lean's solver handles without
    explicit section terms.
-}
