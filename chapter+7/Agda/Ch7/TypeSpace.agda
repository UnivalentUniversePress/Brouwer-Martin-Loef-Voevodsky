{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: TypeSpace
  ======================
  "A type A is not a set of symbols. It is not syntax. It is a mathematical
   object: a collection of terms, equipped with identity types."
                                        — Tortoise, The Map and the Territory

  This file demands: that the reader see a type not as a flat collection of
  elements but as a structured object with an identity type tower — and that
  this tower is the same structure that makes a topological space a space
  (paths, homotopies, higher homotopies). Cubical Agda makes this visible
  because paths are functions I → A from a primitive interval, not opaque
  proof terms.
-}

module Ch7.TypeSpace where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong
        ; transport; subst
        ; J; JRefl
        ; isProp; isSet; isContr)
open import Agda.Primitive
  using (lsuc)

private
  variable
    ℓ ℓ' : Level
    A B   : Type ℓ
    a b c : A

-- ──────────────────────────────────────────────────────────────────────────
-- §1.1  The bilateral correspondence: Type ↔ Space
-- ──────────────────────────────────────────────────────────────────────────

-- The first entry in the dictionary (from the dialogue):
--
--   A : 𝒰  — a type      |   a topological space X
--
-- We cannot write this as an Agda theorem — it is an *interpretation*.
-- But we can make the interpretation precise by showing what the
-- type-theoretic structure looks like, and observing that it matches
-- the structure of a topological space term-for-term.

-- A type A has elements (terms): these are its points.
-- A type A has identity types: these are its path spaces.
-- A type A's identity types are themselves types: the tower is uniform.

-- ──────────────────────────────────────────────────────────────────────────
-- §1.2  Identity types as path spaces
-- ──────────────────────────────────────────────────────────────────────────

-- The path space of A between two terms a b : A:
PathSpace : (A : Type ℓ) (a b : A) → Type ℓ
PathSpace A a b = a ≡ b

-- In Cubical Agda, a path p : a ≡ b is a function I → A with
--   p i0 definitionally equal to a, and
--   p i1 definitionally equal to b.
-- This is not an axiom — it is the computational rule for the primitive type.

-- The constant path (reflexivity) is literally the constant function:
const-path : (a : A) → PathSpace A a a
const-path a = λ i → a

-- The constant path is definitionally equal to refl:
const-path≡refl : (a : A) → const-path a ≡ refl
const-path≡refl a = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §1.3  The identity type tower
-- ──────────────────────────────────────────────────────────────────────────

-- The identity type can be applied to any type — including identity types.
-- This generates the infinite tower:
--
--   Level 0: terms of A
--   Level 1: paths between terms (elements of a ≡ b)
--   Level 2: paths between paths (elements of p ≡ q where p q : a ≡ b)
--   Level 3: paths between paths between paths
--   ...

-- Level-0 data: a type and its terms
record TypeAsSpace (ℓ : Level) : Type (lsuc ℓ) where
  field
    -- The type (the space)
    carrier : Type ℓ
    -- A distinguished base term (the basepoint)
    base    : carrier

open TypeAsSpace

-- Level-1 structure: paths from the basepoint
LoopSpace : TypeAsSpace ℓ → Type ℓ
LoopSpace T = base T ≡ base T

-- Level-2 structure: paths between loops are 2-paths.
-- Given two loops p q : base ≡ base, a 2-path H : p ≡ q is a term of
-- the identity type of the identity type — one level higher in the tower.
TwoPath : (T : TypeAsSpace ℓ) (p q : LoopSpace T) → Type ℓ
TwoPath T p q = p ≡ q

-- ──────────────────────────────────────────────────────────────────────────
-- §1.4  Discrete types: the flat case
-- ──────────────────────────────────────────────────────────────────────────

-- A type is a set (h-level 0) when its path spaces are all contractible.
-- This is the type-theoretic analogue of a discrete topological space.
-- Tortoise's example from the dialogue: ℕ as a discrete space.

-- For a set, any two paths between the same endpoints are equal:
-- (this is exactly the condition isSet expresses)

-- We demonstrate with the unit type, which is contractible:
open import BMV.Data.Unit.Properties
  using (isContrUnit; isPropUnit)

-- Unit is a contractible type (h-level -2 = 0 in HoTT-convention):
unit-is-contr : isContr _
unit-is-contr = isContrUnit

-- ──────────────────────────────────────────────────────────────────────────
-- §1.5  Non-discrete types: when the tower is non-trivial
-- ──────────────────────────────────────────────────────────────────────────

-- The circle S¹ is the prototypical example of a type with non-trivial
-- path spaces. Its identity type at the basepoint — the loop space — is
-- non-trivial: different loops are genuinely different paths.

import BMV.HITs.S1.Base as S1

-- The circle is a type (a space) in the sense of the bilateral dictionary.
S¹-as-space : TypeAsSpace ℓ-zero
S¹-as-space = record { carrier = S1.S¹ ; base = S1.base }

-- The loop is a non-trivial path from base to base:
the-loop : LoopSpace S¹-as-space
the-loop = S1.loop

-- The doubled loop is a different path:
the-loop-twice : LoopSpace S¹-as-space
the-loop-twice = S1.loop ∙ S1.loop

-- These two paths inhabit the same type (loop ≡ loop ∙ loop would require
-- a 2-path to witness equality; their winding numbers differ, so that
-- 2-path type is empty — but proving this formally requires the full
-- π₁(S¹) = ℤ computation, which is developed in Chapter 5.)

{-
  What Cubical Agda demands here:
  - A primitive interval I with endpoints i0, i1; paths are functions
    I → A, so path spaces are genuine function types, not inductive families.
    This makes the tower computationally real: a 2-path is literally a
    function I → I → A.
  - The HITs (here S¹) are native: the circle is defined with a point
    constructor and a path constructor, no additional axioms needed.
  - The identity type _≡_ is uniformly applicable: the same formation rule
    produces paths, 2-paths, 3-paths, all of the same syntactic character.
  - Contrast with Coq: in Coq + HoTT, paths are inductive terms; the
    interval is not primitive; the circle is defined with axioms; the
    computational content of path equality is less direct.
  - Contrast with Lean 4: Eq lives in Prop; all paths are proof-irrelevant;
    the tower collapses at level 1; the circle as a HIT is not available.
    The bilateral correspondence between types and spaces is broken at the
    first floor of the tower.
-}
