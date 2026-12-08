{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: PathSpace
  ======================
  "The fourth entry: Id_A(a,b) — the identity type | Path_X(x,y) — the
   path space. And the path space has structure: concatenation, inversion,
   reflexivity. The associativity law holds not by definition but by a
   path between paths. A 2-path."
                                        — Tortoise, The Map and the Territory

  This file demands: that the groupoid laws (lUnit, rUnit, assoc, lCancel,
  rCancel) be proved as genuine paths (2-paths) — terms of identity types of
  identity types — not as definitional equalities. In Cubical Agda, these
  are proved via path-filling constructions (hcomp), not merely J-rewrites.
  The laws are propositional, not definitional, reflecting the true geometry.
-}

module Ch7.PathSpace where

open import Ch7.TypeSpace
open import Ch7.TermPoint
open import Ch7.FunctionMap

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; J; JRefl
        ; isProp; isSet)
open import BMV.Foundations.GroupoidLaws
  using ( lUnit; rUnit; assoc
        ; lCancel; rCancel
        ; symInvo
        ; congFunct)

private
  variable
    ℓ : Level
    A : Type ℓ
    a b c d : A

-- ──────────────────────────────────────────────────────────────────────────
-- §4.1  The fourth correspondence: identity type ↔ path space
-- ──────────────────────────────────────────────────────────────────────────

-- The fourth entry in the dictionary:
--
--   Id_A(a,b) — the identity type   |   Path_X(x,y) — the path space
--
-- An identity type a ≡ b is the type of all proofs that a equals b.
-- Under the bilateral correspondence, this is the space of all continuous
-- paths from a to b in the topological space corresponding to A.

-- ──────────────────────────────────────────────────────────────────────────
-- §4.2  Path operations
-- ──────────────────────────────────────────────────────────────────────────

-- Reflexivity: the constant path (already in TypeSpace via refl)
-- Symmetry (path inversion): reverse the interval direction
path-inv : a ≡ b → b ≡ a
path-inv p = sym p

-- In Cubical Agda: sym p = λ i → p (~ i) — reverse the interval.
-- This is definitional, not axiomatic.
path-inv-is-sym : (p : a ≡ b) → path-inv p ≡ sym p
path-inv-is-sym p = refl

-- Path concatenation: given p : a ≡ b and q : b ≡ c, form p ∙ q : a ≡ c
-- (already in scope as _∙_)

-- ──────────────────────────────────────────────────────────────────────────
-- §4.3  The groupoid laws as 2-paths
-- ──────────────────────────────────────────────────────────────────────────

-- These laws hold propositionally (as paths between paths), not definitionally.
-- Each law is a 2-path — a term in the identity type of the identity type.

-- Left unit law: refl ∙ p ≡ p
-- Proof strategy: follows from the definition of _∙_ via hcomp; at refl,
-- both sides are refl.
left-unit : (p : a ≡ b) → p ≡ refl ∙ p
left-unit p = lUnit p

-- Right unit law: p ∙ refl ≡ p
right-unit : (p : a ≡ b) → p ≡ p ∙ refl
right-unit p = rUnit p

-- Associativity: p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
-- (Note: Cubical's assoc proves p ∙ q ∙ r ≡ (p ∙ q) ∙ r,
--  where ∙ associates to the right in the term p ∙ q ∙ r)
path-assoc : (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
           → p ∙ q ∙ r ≡ (p ∙ q) ∙ r
path-assoc p q r = assoc p q r

-- Left inverse: p⁻¹ ∙ p ≡ refl
left-inv : (p : a ≡ b) → sym p ∙ p ≡ refl
left-inv p = lCancel p

-- Right inverse: p ∙ p⁻¹ ≡ refl
right-inv : (p : a ≡ b) → p ∙ sym p ≡ refl
right-inv p = rCancel p

-- Involution: (p⁻¹)⁻¹ ≡ p (2-path relating double-inverse to original)
sym-involution : (p : a ≡ b) → p ≡ sym (sym p)
sym-involution p = symInvo p

-- ──────────────────────────────────────────────────────────────────────────
-- §4.4  The path space structure theorem
-- ──────────────────────────────────────────────────────────────────────────

-- Collecting the groupoid laws: every identity type has this structure.
-- The laws are 2-paths — elements of identity types one floor higher.

record PathSpaceStructure {ℓ : Level} (A : Type ℓ) : Type ℓ where
  field
    -- The path operations exist:
    inv  : {a b : A} → a ≡ b → b ≡ a
    comp : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
    unit : {a : A} → a ≡ a
    -- The groupoid laws hold up to 2-paths:
    l-unit  : {a b : A} (p : a ≡ b) → p ≡ comp unit p
    r-unit  : {a b : A} (p : a ≡ b) → p ≡ comp p unit
    -- assoc: p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
    p-assoc : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
            → (p ∙ (q ∙ r)) ≡ ((p ∙ q) ∙ r)
    l-inv   : {a b : A} (p : a ≡ b) → comp (inv p) p ≡ unit
    r-inv   : {a b : A} (p : a ≡ b) → comp p (inv p) ≡ unit

-- Every type in Cubical Agda has this structure:
type-has-path-space-structure : (A : Type ℓ) → PathSpaceStructure A
type-has-path-space-structure A = record
  { inv     = sym
  ; comp    = _∙_
  ; unit    = refl
  ; l-unit  = λ p → lUnit p
  ; r-unit  = λ p → rUnit p
  ; p-assoc = λ p q r → assoc p q r
  ; l-inv   = λ p → lCancel p
  ; r-inv   = λ p → rCancel p
  }

-- ──────────────────────────────────────────────────────────────────────────
-- §4.5  The tower: path spaces of path spaces
-- ──────────────────────────────────────────────────────────────────────────

-- The identity type of the identity type is itself a type with the same
-- structure. The tower is generated by applying the same rules uniformly.
--
-- Achilles: "And those 2-paths have their own structure. The same laws,
--            one floor up."
--
-- PathSpaceStructure applies at every level by instantiating A := (a ≡ b).

path-space-also-has-structure : {A : Type ℓ} (a b : A)
                               → PathSpaceStructure (a ≡ b)
path-space-also-has-structure a b = type-has-path-space-structure (a ≡ b)

{-
  What Cubical Agda demands here:
  - The groupoid laws (lUnit, rUnit, assoc, lCancel, rCancel) are proved
    via hcomp (heterogeneous composition), which fills "cubes" in the
    interval I × I × I. They are not definitional equalities.
  - Each law is a genuine 2-path: a term of type (p ∙ refl ≡ p), which
    inhabits a type one floor higher in the tower. This is mathematically
    real content, not a formality.
  - The tower replicates: PathSpaceStructure (a ≡ b) is immediate because
    a ≡ b is just another Type, and every Type has path space structure.
    No new axioms are needed at any floor.
  - The laws are propositional, not definitional: in Cubical Agda, p ∙ refl
    is NOT definitionally equal to p (unlike some versions of HoTT where
    one direction is definitional). This reflects the true geometry: the
    two sides of the law are homotopic, not equal by computation.
  - Contrast with Coq: the groupoid laws require explicit path_ind proofs;
    the tower is the same structure but the proofs are less direct.
  - Contrast with Lean 4: assoc and unit laws for Eq hold definitionally
    (rfl) because Lean uses a different (propositionally trivial) notion
    of equality; the 2-path content is erased by proof irrelevance.
-}
