{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: Synthesis
  ======================
  "The seventh concerns what it means for two types to be equal as types.
   Not merely isomorphic. Not merely homotopy equivalent in some external
   sense. Equal — as elements of the universe 𝒰, which is itself a type,
   which has its own identity type. What is A =_𝒰 B? The seventh entry.
   But its full content requires a theory of equivalences that we have
   not yet built."
                                        — Crab, The Map and the Territory

  This file demands: collecting all six correspondences into one place;
  stating the seventh correspondence as a postulate (forward reference to
  Chapter 10); and marking explicitly that Univalence is a THEOREM in
  Cubical Agda (not an axiom), while being an axiom in Coq/HoTT.
-}

module Ch7.Synthesis where

open import Ch7.TypeSpace
open import Ch7.TermPoint
open import Ch7.FunctionMap
open import Ch7.PathSpace
open import Ch7.Homotopy
open import Ch7.InfinityGroupoid

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; J)
open import BMV.Foundations.Equiv
  using (_≃_; idEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaIdEquiv; pathToEquiv; pathToEquiv-ua)
open import BMV.Homotopy.Base
  using (_∼_)
open import Agda.Primitive
  using (lsuc)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §7.1  The six completed correspondences (collected)
-- ──────────────────────────────────────────────────────────────────────────

-- The bilateral dictionary, six entries:
--
-- | #  | Type theory                   | Topology                      |
-- |----|-------------------------------|-------------------------------|
-- | 1  | A : 𝒰 — a type               | a topological space X         |
-- | 2  | a : A — a term               | a point x ∈ X                 |
-- | 3  | f : A → B — function         | a continuous map f : X → Y    |
-- | 4  | Id_A(a,b) = a ≡ b            | the path space Path_X(x,y)    |
-- | 5  | H : f ∼ g                    | a continuous homotopy H       |
-- | 6  | A (with identity tower)       | a Kan complex / ∞-groupoid    |
-- | 7  | ???                           | ???                           |

-- Correspondence 1 + 4: Every type has path space structure
corr1-4 : (A : Type ℓ) → PathSpaceStructure A
corr1-4 = type-has-path-space-structure

-- Correspondence 2: Reflexivity is the constant path (from TermPoint)
corr2 : {A : Type ℓ} (a : A) → a ≡ a
corr2 a = refl

-- Transport witnesses the "parallel transport" of the bilateral correspondence:
corr2-transport : {A : Type ℓ} {a b : A} (P : A → Type ℓ) (p : a ≡ b)
                → P a → P b
corr2-transport P p u = BMV.Foundations.Prelude.subst P p u

-- Correspondence 3: Every function is automatically continuous
corr3 : (f : A → B) → IsContinuous f
corr3 = every-function-is-continuous

-- Correspondence 5: Homotopies as dependent path functions
corr5 : (f g : A → B) → Type _
corr5 = _∼_

-- Correspondence 6: The ∞-groupoid structure (three floors shown)
corr6-floor0 : (A : Type ℓ) → PathSpaceStructure A
corr6-floor0 = InfinityGroupoidFloor0

corr6-floor1 : (A : Type ℓ) (a b : A) → PathSpaceStructure (a ≡ b)
corr6-floor1 = InfinityGroupoidFloor1

corr6-floor2 : (A : Type ℓ) (a b : A) (p q : a ≡ b) → PathSpaceStructure (p ≡ q)
corr6-floor2 = InfinityGroupoidFloor2

-- ──────────────────────────────────────────────────────────────────────────
-- §7.2  The seventh correspondence: forward reference
-- ──────────────────────────────────────────────────────────────────────────

-- The seventh correspondence will be made explicit in Chapter 10.
-- It concerns the identity type IN THE UNIVERSE:
--   What is A =_𝒰 B?
-- The answer is Univalence: A =_𝒰 B ↔ A ≃ B.

-- In Cubical Agda, this is NOT postulated — Univalence is a THEOREM.
-- (See §7.3 below.)

-- We place the seventh correspondence as a comment-placeholder:
-- The right-hand column is not yet legible from this position in the book.

-- Seventh correspondence: see Chapter 10 (Equality by Equivalence)
-- (Type theory side: A ≃ B — an equivalence of types)
-- (Topology side:   A ≃_homotopy B — a homotopy equivalence of spaces)

-- ──────────────────────────────────────────────────────────────────────────
-- §7.3  Univalence is a THEOREM in Cubical Agda
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, ua and pathToEquiv are mutual inverses.
-- This is the computational content of Univalence, not a postulate.

-- (1) ua : A ≃ B → A ≡ B — constructs a path from an equivalence
-- (2) pathToEquiv : A ≡ B → A ≃ B — constructs an equivalence from a path
-- (3) They satisfy the roundtrip laws:

-- The ua-idequiv roundtrip: ua (idEquiv A) = refl
univalence-idequiv : {A : Type ℓ} → ua (idEquiv A) ≡ refl
univalence-idequiv = uaIdEquiv

-- The pathToEquiv-ua roundtrip: pathToEquiv (ua e) ≡ e
univalence-roundtrip : {A B : Type ℓ} (e : A ≃ B) → pathToEquiv (ua e) ≡ e
univalence-roundtrip e = pathToEquiv-ua e

-- These two results, together with ua-pathToEquiv (proved in the library),
-- establish that (A ≡ B) ≃ (A ≃ B) — Univalence — as a theorem.

-- COMPARISON:
-- Cubical Agda: Univalence is a theorem. ua computes. No postulate needed.
-- Coq/HoTT:    Univalence is an axiom:
--                Axiom univalence : forall A B, IsEquiv (@id_to_equiv A B)
-- Lean 4:      Univalence for types is not available in the standard library.
--              propext (for Prop) is an axiom; funext is an axiom.
--              But the full universe-level Univalence (for Type) is not standard.

-- ──────────────────────────────────────────────────────────────────────────
-- §7.4  The full bilateral dictionary record
-- ──────────────────────────────────────────────────────────────────────────

-- We collect all six correspondences into a single record type.
-- The seventh is present as a type comment / forward reference.

record BilateralDictionary (ℓ : Level) : Type (lsuc ℓ) where
  field
    -- Entry 1: For every type A, there are terms (points)
    carrier : Type ℓ
    -- Entry 2: Terms = points; reflexivity = constant path
    basepoint : carrier
    refl-path : basepoint ≡ basepoint
    -- Entry 3: Functions carry paths to paths (ap is automatic)
    ap-is-continuous : {B : Type ℓ} (f : carrier → B) (p : basepoint ≡ basepoint)
                     → f basepoint ≡ f basepoint
    -- Entry 4: Identity types have path space structure
    path-structure : PathSpaceStructure carrier
    -- Entry 5: Homotopies = dependent path families
    homotopy-type : (f g : carrier → carrier) → Type ℓ
    -- Entry 6: Infinite tower of groupoid structure
    inf-groupoid-0 : PathSpaceStructure carrier
    inf-groupoid-1 : (a b : carrier) → PathSpaceStructure (a ≡ b)

-- The canonical dictionary from Cubical Agda's type theory:
canonical-dictionary : (A : Type ℓ) (a : A) → BilateralDictionary ℓ
canonical-dictionary A a = record
  { carrier         = A
  ; basepoint       = a
  ; refl-path       = refl
  ; ap-is-continuous = λ f p → cong f p
  ; path-structure  = type-has-path-space-structure A
  ; homotopy-type   = _∼_
  ; inf-groupoid-0  = type-has-path-space-structure A
  ; inf-groupoid-1  = λ a b → type-has-path-space-structure (a ≡ b)
  }

-- ──────────────────────────────────────────────────────────────────────────
-- §7.5  The seventh entry: explicit forward reference
-- ──────────────────────────────────────────────────────────────────────────

-- The seventh row in the table is:
--   Type theory side:  A ≃ B (equivalence of types)
--   Topology side:     ??? (homotopy equivalence of spaces)
--
-- Its content is stated in the universe: A =_𝒰 B ↔ A ≃ B.
-- This will be proved in Chapter 10 using ua and pathToEquiv.

-- Seventh correspondence (forward reference):
-- For any two types A B : 𝒰, the type (A ≡ B) is equivalent to (A ≃ B).
-- In Cubical Agda this is a theorem (ua-pathToEquiv is the equivalence).
-- See Chapter 10: Equality by Equivalence.

{-
  What Cubical Agda demands here:

  For the Synthesis file to compile cleanly, Cubical Agda requires that:
  1. All six correspondences are proved as genuine theorems (not postulates).
  2. The seventh correspondence (Univalence) is available as a theorem:
     ua : A ≃ B → A ≡ B is computable; pathToEquiv (ua e) ≡ e holds
     by computation.
  3. The bilateral dictionary record type-checks at any universe level ℓ,
     using lsuc ℓ for the record's universe.

  Comparison table (see SpacesAndTypes.lagda.md for full table):

  | Correspondence | Cubical Agda         | Coq/HoTT           | Lean 4          |
  |----------------|----------------------|--------------------|-----------------|
  | 1: Type/Space  | Type ℓ native        | Type native        | Type native     |
  | 2: Term/Point  | subst computes       | subst propositional| subst in Prop   |
  | 3: Fun/Cont    | cong definitional    | ap by path_ind     | congr trivial   |
  | 4: Id/Path     | laws as 2-paths      | laws as 2-paths    | laws collapse   |
  | 5: Htpy/Htpy   | funExt theorem       | funExt axiom       | funExt axiom    |
  | 6: ∞-Grpd/Kan  | tower is real        | tower is real      | tower collapses |
  | 7: Univalence  | ua is THEOREM        | ua is AXIOM        | not available   |
-}
