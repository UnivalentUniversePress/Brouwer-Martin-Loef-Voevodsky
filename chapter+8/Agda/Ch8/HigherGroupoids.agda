{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: HigherGroupoids
  ==============================
  "The pattern is uniform. An n-type is a type whose identity types are all
   (n-1)-types: is-n-type(A) := ∀ x y : A, is-(n-1)-type(x = y)."
                                    — Tortoise, The Spectrum of Sameness

  This file demands: that the recursive definition of isOfHLevel be treated
  as a genuine inductive definition over ℕ (not a predicate scheme), and that
  the hierarchy inclusion theorem "n-type → (n+1)-type" be proved by
  structural induction, with each step using path spaces one level deeper.
  Every step of the induction requires Cubical Agda's interval I to provide
  the path operations at each level.
-}

module Ch8.HigherGroupoids where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl
        ; isContr; isProp; isSet; isGroupoid; is2Groupoid)
open import BMV.Foundations.HLevels
  using ( isOfHLevel
        ; isOfHLevelSuc
        ; isOfHLevelPath'
        ; isOfHLevelPath'⁻
        ; isContr→isOfHLevel
        ; isProp→isOfHLevelSuc
        ; isGroupoid→is2Groupoid
        ; isPropIsOfHLevel
        ; isSet→isGroupoid)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The recursive definition of h-levels
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, isOfHLevel is defined by induction on ℕ:
--   isOfHLevel 0 A = isContr A
--   isOfHLevel (suc n) A = (x y : A) → isOfHLevel n (x ≡ y)
-- (with HLevel = ℕ, using the convention that h-level 0 = contractible,
--  h-level 1 = proposition, h-level 2 = set, h-level 3 = groupoid, etc.)

-- The zero case: contractible
contr-at-level-0 : isOfHLevel 0 A → isContr A
contr-at-level-0 h = h

-- The one case: propositions
prop-at-level-1 : isOfHLevel 1 A → isProp A
prop-at-level-1 h = h

-- The two case: sets
set-at-level-2 : isOfHLevel 2 A → isSet A
set-at-level-2 h = h

-- The three case: groupoids
groupoid-at-level-3 : isOfHLevel 3 A → isGroupoid A
groupoid-at-level-3 h = h

-- The four case: 2-groupoids
two-groupoid-at-level-4 : isOfHLevel 4 A → is2Groupoid A
two-groupoid-at-level-4 h = h

-- ──────────────────────────────────────────────────────────────────
-- §4.2  The recursive unfolding: path spaces go one level down
-- ──────────────────────────────────────────────────────────────────

-- If A is an (n+2)-type, its path spaces x ≡ y are (n+1)-types.
-- (isOfHLevel (suc (suc n)) A unfolds to (x y : A) → isOfHLevel (suc n) (x ≡ y))
path-level-down : (n : ℕ) → isOfHLevel (suc (suc n)) A → (x y : A) → isOfHLevel (suc n) (x ≡ y)
path-level-down n h x y = h x y

-- Conversely, if all path spaces are (n+1)-types, A is an (n+2)-type.
path-level-up : (n : ℕ) → ((x y : A) → isOfHLevel (suc n) (x ≡ y)) → isOfHLevel (suc (suc n)) A
path-level-up n h = h

-- ──────────────────────────────────────────────────────────────────
-- §4.3  Theorem 8.2: Hierarchy inclusion (n-type → (n+1)-type)
-- ──────────────────────────────────────────────────────────────────

-- Every n-type is also an (n+1)-type.
-- Proof: by induction on n.
--   Base (n=0): if A is contractible, its path spaces are contractible
--     (hence propositions), so A is a proposition (1-type).
--   Step: if A is an (n+1)-type, then for all x, y, x ≡ y is an n-type;
--     by the inductive hypothesis, x ≡ y is an (n+1)-type; so A is an (n+2)-type.

-- The library provides this as isOfHLevelSuc:
hierarchy-inclusion : (n : ℕ) → isOfHLevel n A → isOfHLevel (suc n) A
hierarchy-inclusion n = isOfHLevelSuc n

-- We spell out the first few steps explicitly:

-- 0 → 1: contractible implies proposition
contr-to-prop : isContr A → isProp A
contr-to-prop = isOfHLevelSuc 0

-- 1 → 2: proposition implies set
prop-to-set : isProp A → isSet A
prop-to-set = isOfHLevelSuc 1

-- 2 → 3: set implies groupoid
set-to-groupoid : isSet A → isGroupoid A
set-to-groupoid = isOfHLevelSuc 2

-- 3 → 4: groupoid implies 2-groupoid
groupoid-to-2groupoid : isGroupoid A → is2Groupoid A
groupoid-to-2groupoid = isGroupoid→is2Groupoid

-- ──────────────────────────────────────────────────────────────────
-- §4.4  The chain of mirrors: iterated path spaces
-- ──────────────────────────────────────────────────────────────────

-- At level n, the n-th iterated path space is defined inductively.
-- For a groupoid (level 1 in HoTT convention = level 3 in Agda's ℕ-indexing):
-- - A is a groupoid: identity types are sets
-- - identity types of identity types are propositions
-- - identity types of those are contractible

-- We record this for a groupoid:
groupoid-path-chain : isGroupoid A
                    → (x y : A)
                    → isSet (x ≡ y)
groupoid-path-chain gA x y = gA x y

groupoid-2path-chain : isGroupoid A
                     → (x y : A) (p q : x ≡ y)
                     → isProp (p ≡ q)
groupoid-2path-chain gA x y p q = gA x y p q

-- ──────────────────────────────────────────────────────────────────
-- §4.5  The n-spheres demonstrate distinct levels
-- ──────────────────────────────────────────────────────────────────

-- S¹ is a groupoid but not a set — h-level 3 (Agda) / h-level 1 (HoTT)
-- S² is a 2-groupoid but not a groupoid — the 2-sphere has non-trivial π₂
-- We record the S¹ fact from the library:
open import BMV.HITs.S1.Base using (S¹)
open import BMV.HITs.S1.Properties using (isGroupoidS¹)

s¹-at-level-3 : isOfHLevel 3 S¹
s¹-at-level-3 = isGroupoidS¹

-- ──────────────────────────────────────────────────────────────────
-- §4.6  isProp (isOfHLevel n A): the level predicate is a proposition
-- ──────────────────────────────────────────────────────────────────

-- The h-level predicate is itself maximally simple (a proposition):
hlevel-pred-is-prop : (n : ℕ) → (A : Type ℓ) → isProp (isOfHLevel n A)
hlevel-pred-is-prop n A = isPropIsOfHLevel n

{-
  What Cubical Agda demands here:
  - isOfHLevel is defined by genuine structural recursion on ℕ; the type
    checker verifies termination. The unfolding is computational: at each
    n, the definition pattern-matches and reduces definitionally.
  - The hierarchy inclusion isOfHLevelSuc is proved by induction on n;
    at each step, the proof builds a term of the identity type of the
    identity type, using interval operations (hcomp, transp) internally.
  - The "chain of mirrors" (iterated path spaces going deeper) is explicit:
    for a groupoid, the depth-2 path spaces are propositions, provable by
    direct application of the isOfHLevel predicate.
  - Contrast with Coq: isOfHLevel (called trunc_index or n_type) is defined
    similarly; hierarchy_inclusion is proved the same way. ✓
  - Contrast with Lean 4: the hierarchy collapses above h-level 0 (Lean's
    Prop); isOfHLevel has no content above level 0; all proofs at higher
    levels are automatically equal; there is no distinction between a
    groupoid and a set in the proof-relevant sense. ✗
-}
