{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1 / 2 / 6: Universe Hierarchy
  ========================================
  Rounds 1, 2, and 6 of "The Type of All Types."

  Round 1 — The First Frame (U₀):
  "To say 'let A be a type' is to say 'let A be an inhabitant of some
   universe U'. We write A : U."
                                   — Tortoise, The Type of All Types

  Round 2 — The Second Frame (U₁):
  "The identity type does not rise. If A : Uₙ, then the type A =_{Uₙ} B
   also lives in Uₙ. Paths stay at the level of the things they connect."
                                   — Tortoise, The Type of All Types

  Round 6 — The Hierarchy (U₅):
  "...Oh. The regress is the solution."
                                   — Achilles, The Type of All Types

  This file demands: that universe levels be first-class Level values
  tracked in every type annotation; that Type ℓ : Type (ℓ-suc ℓ) be
  enforced definitionally by the type-checker; and that the identity type
  _≡_ preserve level without inflation. No other system makes all three
  of these requirements simultaneously present in the surface syntax.
-}

module ChInf.UniverseHierarchy where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using (Type; refl; sym; _∙_; cong; transport; J; subst;
         _,_; fst; snd)

-- ──────────────────────────────────────────────────────────────────────────
-- §1.  The First Frame: what is a universe?
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, 'Type ℓ' is 'Set ℓ' — the universe of small types
-- at level ℓ. The Level type is a primitive sort, separate from types.
-- Achilles: "We've been swimming without ever asking what the water is made of."

-- The natural numbers and the unit type live at level zero:
open import BMV.Data.Nat.Base using (ℕ; zero)
open import BMV.Data.Unit.Base using (Unit)
open import BMV.Data.Bool.Base using (Bool)

-- Exhibit their universe membership:
ℕ-in-U₀ : Type ℓ-zero
ℕ-in-U₀ = ℕ

Bool-in-U₀ : Type ℓ-zero
Bool-in-U₀ = Bool

Unit-in-U₀ : Type ℓ-zero
Unit-in-U₀ = Unit

-- The typing rule: Type ℓ : Type (ℓ-suc ℓ).
-- This is definitional — the type-checker enforces it automatically.
-- We exhibit it as an annotated term to make the level shift visible:

-- U₀ lives in U₁:
U₀-in-U₁ : Type (ℓ-suc ℓ-zero)
U₀-in-U₁ = Type ℓ-zero

-- U₁ lives in U₂:
U₁-in-U₂ : Type (ℓ-suc (ℓ-suc ℓ-zero))
U₁-in-U₂ = Type (ℓ-suc ℓ-zero)

-- The general pattern: for any ℓ, Type ℓ lives one level above.
-- This is the typing rule Uₙ : Uₙ₊₁, definitionally present in Agda.
universe-lives-above : (ℓ : Level) → Type (ℓ-suc ℓ)
universe-lives-above ℓ = Type ℓ

-- Tortoise: "A universe is the canvas. The types are the paintings."
-- The simplest universe: U₀ classifies ℕ, Bool, Unit.
-- U₁ classifies U₀ and types whose construction refers to U₀.

-- ──────────────────────────────────────────────────────────────────────────
-- §2.  The Second Frame: identity types do not rise
-- ──────────────────────────────────────────────────────────────────────────

-- Key non-trivial fact: if A : Type ℓ and x y : A, then x ≡ y : Type ℓ.
-- The identity type does not require a larger universe.
-- Contrast: the function type U₀ → U₀ DOES inflate (lives in U₁),
-- because its domain references U₀ as a value.

-- Demonstrate level preservation for the identity type:
-- If A : Type ℓ and x y : A, then (x ≡ y) : Type ℓ.
-- This holds definitionally — we make it explicit:

path-level-preservation :
  {ℓ : Level} (A : Type ℓ) (x y : A) → Type ℓ
path-level-preservation A x y = x ≡ y
-- The return type is Type ℓ — the same ℓ as A.
-- Agda's type-checker confirms this without lifting.

-- A concrete example: path between natural number VALUES lives in Type ℓ-zero.
-- (Comparing 0 ≡ 0 : ℕ; since ℕ : Type ℓ-zero, the path lives in Type ℓ-zero.)
ℕ-path-type : Type ℓ-zero
ℕ-path-type = zero ≡ zero

-- The path itself (reflexivity):
ℕ-refl-path : zero ≡ zero
ℕ-refl-path = refl

-- Paths between TYPES (as elements of Type ℓ-zero) also live in Type ℓ-zero:
-- the ambient universe for ℕ and Bool is Type ℓ-zero, so their equality is there.
-- (Demonstrated via the univalence-style path: see UniversePolymorphism.agda.)

-- Tortoise: "The act of comparing two inhabitants of a universe does not
-- require a larger universe. Comparison is internal."

-- What DOES inflate: the function type U₀ → U₀.
-- This mentions U₀ as a domain, so it lives in U₁:
U₀-function-type-in-U₁ : Type (ℓ-suc ℓ-zero)
U₀-function-type-in-U₁ = Type ℓ-zero → Type ℓ-zero

-- Similarly, Π-types over the universe live one level up:
type-family-in-U₁ : Type (ℓ-suc ℓ-zero)
type-family-in-U₁ = (A : Type ℓ-zero) → A → A

-- ──────────────────────────────────────────────────────────────────────────
-- §3.  The Hierarchy (Round 6): the tower Uₙ : Uₙ₊₁
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "...Oh. The regress is the solution."
-- The universe hierarchy is not a bug but the resolution of the paradox:
-- each Uₙ is safe (does not contain itself), cumulative (contains Uₙ₋₁),
-- and the tower is infinite with no top.

-- The chain U₀ : U₁ : U₂ : ⋯ spelled out explicitly:
chain₀ : Type (ℓ-suc ℓ-zero)
chain₀ = Type ℓ-zero                       -- U₀ : U₁

chain₁ : Type (ℓ-suc (ℓ-suc ℓ-zero))
chain₁ = Type (ℓ-suc ℓ-zero)              -- U₁ : U₂

chain₂ : Type (ℓ-suc (ℓ-suc (ℓ-suc ℓ-zero)))
chain₂ = Type (ℓ-suc (ℓ-suc ℓ-zero))     -- U₂ : U₃

-- The general step: Uₙ lives in Uₙ₊₁, not in itself.
-- This is what the type-checker enforces — no frame contains itself.

-- The hierarchy resolves Russell/Girard: at no level ℓ does Type ℓ : Type ℓ.
-- The chain is well-founded at the bottom (U₀) and has no top.

-- Tortoise: "Each frame contains the one before it.
--            No frame contains itself. Every painting is in a larger gallery."

-- The key property: ℓ-suc is strictly increasing.
-- We cannot form a cycle ℓ = ℓ-suc ℓ.
-- (This is enforced by Agda's level arithmetic — Level is a primitive sort
-- with no term of type ℓ ≡ ℓ-suc ℓ provable in a consistent system.)

-- Level arithmetic: ℓ-max computes the larger of two levels.
-- This will be essential for types spanning multiple levels.
ℓ-max-example : Level
ℓ-max-example = ℓ-max ℓ-zero (ℓ-suc ℓ-zero)
-- = ℓ-suc ℓ-zero = the level of U₁

-- A type that spans two arbitrary levels lives at their maximum:
span-example : {ℓ ℓ' : Level} (A : Type ℓ) (B : Type ℓ') → Type (ℓ-max ℓ ℓ')
span-example A B = A → B
-- Function types take the max of domain and codomain levels.

{-
  What Cubical Agda demands here:
  - Universe levels are first-class Level values appearing in every type
    annotation. Every 'Type ℓ' carries its level visibly in the syntax,
    unlike Coq's implicit universe inference.
  - The typing rule Type ℓ : Type (ℓ-suc ℓ) is enforced definitionally.
    Writing 'Type ℓ : Type ℓ' would be a type error — Agda refuses it
    without any additional flag.
  - The identity type _≡_ preserves levels without inflation: this is a
    property of the cubical path type (paths are functions from the
    interval I, which is a primitive; their type inherits the level of the
    codomain directly).
  - Contrast with Coq: universe levels are inferred and largely hidden;
    'Type : Type' is disallowed but the explicit level terms are not in
    the surface syntax by default.
  - Contrast with Lean 4: 'Type u' syntax is similar, but the universe
    solver infers constraints automatically, hiding the ℓ-suc shifts that
    Agda requires the programmer to write.
-}
