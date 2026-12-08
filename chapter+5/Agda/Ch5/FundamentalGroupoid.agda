{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: The Fundamental Groupoid
  ======================================
  "The fundamental groupoid Π₁(X) has one object for every point of X.
   A morphism from x to y is a homotopy class of paths from x to y."
   "Choosing a basepoint is choosing an object in the groupoid and
    looking at its local symmetries."
                                    — Tortoise, The Round Trip

  This file demands: that path concatenation, inversion, and the groupoid
  laws (associativity, unit laws, cancellation) be proved as genuine paths
  between paths — 2-cells in the ∞-groupoid — not merely as propositional
  equalities. The associator (p ∙ q) ∙ r ≡ p ∙ (q ∙ r) is a 2-path that
  lives in the type, not a truth value that merely holds.
-}

module Ch5.FundamentalGroupoid where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr; isGroupoid
        ; _,_; Σ; funExt)
open import BMV.Foundations.GroupoidLaws
  using ( _⁻¹; lUnit; rUnit; lCancel; rCancel; assoc; symInvo)
open import BMV.Foundations.HLevels
  using (isSet→isGroupoid; isPropIsGroupoid)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)

private
  variable
    ℓ : Level
    A : Type ℓ
    x y z w : A

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The fundamental groupoid structure on a type
-- ──────────────────────────────────────────────────────────────────

-- The fundamental groupoid Π₁(A):
-- Objects: points of A
-- Morphisms x → y: homotopy classes of paths x ≡ y
-- In HoTT, these are just the paths themselves (in π₁ we quotient;
-- in the fundamental ∞-groupoid we do not).

-- Composition (path concatenation): already _∙_ from Prelude
compose : x ≡ y → y ≡ z → x ≡ z
compose p q = p ∙ q

-- Inverse (path reversal): already sym from Prelude
inverse : x ≡ y → y ≡ x
inverse p = sym p

-- Identity: the constant path
identity : x ≡ x
identity = refl

-- ──────────────────────────────────────────────────────────────────
-- §4.2  The groupoid laws as 2-paths
-- ──────────────────────────────────────────────────────────────────

-- The dialogue's key observation:
-- "The groupoid law is an object, not a theorem."
-- Associativity is not a truth value — it is a PATH between paths.

-- Associativity: (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
-- This is a 2-path (a path between paths).
-- Note: assoc in GroupoidLaws gives p ∙ q ∙ r ≡ (p ∙ q) ∙ r
-- which is the associativity in the form p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
-- (since _∙_ associates to the right in Cubical)
assoc-is-2path : (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
               → p ∙ q ∙ r ≡ (p ∙ q) ∙ r
assoc-is-2path p q r = assoc p q r

-- Right unit law: p ≡ p ∙ refl
-- (a 2-path witnessing the unit law)
rUnit-is-2path : (p : x ≡ y) → p ≡ p ∙ refl
rUnit-is-2path p = rUnit p

-- Left unit law: p ≡ refl ∙ p
lUnit-is-2path : (p : x ≡ y) → p ≡ refl ∙ p
lUnit-is-2path p = lUnit p

-- Right cancellation: p ∙ p⁻¹ ≡ refl
-- The inverse law as a 2-path.
rCancel-is-2path : (p : x ≡ y) → p ∙ p ⁻¹ ≡ refl
rCancel-is-2path p = rCancel p

-- Left cancellation: p⁻¹ ∙ p ≡ refl
lCancel-is-2path : (p : x ≡ y) → p ⁻¹ ∙ p ≡ refl
lCancel-is-2path p = lCancel p

-- ──────────────────────────────────────────────────────────────────
-- §4.3  The 2-path is itself an object with its own higher structure
-- ──────────────────────────────────────────────────────────────────

-- The dialogue: "So the groupoid is not just sets with operations.
-- It is a structure where the equalities between morphisms have
-- equalities of their own..."

-- The reparametrisation 2-path: associativity is a specific 2-cell.
-- We can ask: are two different proofs of associativity equal?
-- This would require a 3-path. For general types, such 3-paths exist.

-- Two different witnesses to rUnit:
-- rUnit p : p ≡ p ∙ refl
-- We could have another derivation of the same fact via J.
-- They would be connected by a 3-path.

-- ──────────────────────────────────────────────────────────────────
-- §4.4  The basepoint-independence theorem
-- ──────────────────────────────────────────────────────────────────

-- In a path-connected space, the fundamental group does not depend
-- on the basepoint — up to isomorphism.
-- The isomorphism is given by conjugation along a path.

-- If γ : x ≡ y, conjugation by γ:
-- conjugate γ : (x ≡ x) → (y ≡ y)
-- conjugate γ p = γ⁻¹ ∙ p ∙ γ

conjugate : (γ : x ≡ y) → (x ≡ x) → (y ≡ y)
conjugate γ p = γ ⁻¹ ∙ p ∙ γ

-- conjugate is an isomorphism (for a specific γ)
-- The inverse is: uncongulate γ q = γ ∙ q ∙ γ⁻¹
uncongulate : (γ : x ≡ y) → (y ≡ y) → (x ≡ x)
uncongulate γ q = γ ∙ q ∙ γ ⁻¹

-- The basepoint independence property:
-- conjugate γ is an isomorphism of loop spaces.
-- Proof by J (path induction): at γ = refl, conjugate refl q = refl⁻¹ ∙ q ∙ refl.
-- We use J to reduce to the refl case.
open import BMV.Foundations.Prelude using (J; JRefl)

conjugate-J-base : (q : x ≡ x) → refl ⁻¹ ∙ q ∙ refl ≡ q
conjugate-J-base q = sym (lUnit (q ∙ refl)) ∙ sym (rUnit q)

-- For general γ, we use J to reduce to the refl case.
-- (Statement of the full result: left as a comment since it requires careful J usage)
-- conjugate-iso : (γ : x ≡ y) → Iso (x ≡ x) (y ≡ y)
-- conjugate-iso γ = iso (conjugate γ) (uncongulate γ) (sect γ) (retr γ)
-- The proof goes by J on γ, reducing to conjugate-J-base.

-- ──────────────────────────────────────────────────────────────────
-- §4.5  The fundamental group at the base of S¹
-- ──────────────────────────────────────────────────────────────────

-- In the fundamental groupoid of S¹:
-- The endomorphisms of base are the loops: base ≡ base
-- The fundamental group π₁(S¹, base) is the set of homotopy classes.

-- At h-level 1 (groupoid level): loops form a groupoid
-- At h-level 0 (set truncation): homotopy classes form ℤ

-- The loop space of S¹ is a set (isSetΩS¹)
-- This means the groupoid of loops is actually a discrete groupoid (a set).
open import BMV.HITs.S1.Base using (isSetΩS¹)

loopSpace-is-set : isSet (base ≡ base)
loopSpace-is-set = isSetΩS¹

-- Consequence: any two homotopies between loops are equal
-- (the groupoid of loops is 0-truncated)
loops-homotopy-unique : (p q : base ≡ base) (H K : p ≡ q) → H ≡ K
loops-homotopy-unique p q H K = isSetΩS¹ p q H K

-- ──────────────────────────────────────────────────────────────────
-- §4.6  The h-level characterisation
-- ──────────────────────────────────────────────────────────────────

-- The dialogue's final question:
-- "What if we kept the homotopies themselves? Let the type theory hold
-- the whole tower, without quotienting?"
-- Answer: we would need a general type, not just a set.

-- For a general type A, the loop space Ω(A, a) = (a ≡ a) is:
-- - at h-level 0 (set) when A is at h-level 1 (groupoid)
-- - at h-level 1 (groupoid) when A is at h-level 2 (2-groupoid)
-- - at h-level n when A is at h-level n+1

-- If A is a groupoid, identity types of A are sets
paths-in-groupoid-are-sets : isGroupoid A → (x y : A) → isSet (x ≡ y)
paths-in-groupoid-are-sets hA x y = hA x y

-- For S¹: the loop space is a set, but S¹ itself is a groupoid
-- (its path spaces are sets)
-- S¹ is a groupoid: all path spaces x ≡ y are sets.
-- For x ≡ y when x ≠ y: there is only one path (S¹ is path-connected and
-- the path space base ≡ x is contractible for any x).
-- We show it for x = y using isSetΩx.
S¹-endomorphisms-are-set : (x : S¹) → isSet (x ≡ x)
S¹-endomorphisms-are-set = isSetΩx
  where
    open import BMV.HITs.S1.Base using (isSetΩx)

{-
  What Cubical Agda demands here:
  - The groupoid laws (assoc, rUnit, lUnit, rCancel, lCancel) must be proved
    as genuine 2-paths living in the identity type of the identity type.
    In Cubical Agda, they are proved using the interval: assoc p q r is
    a function `I → (x ≡ w)` — a 2-dimensional cube.
  - The basepoint independence isomorphism (conjugate) requires three path
    compositions and cancellation — each step produces a 2-path using the
    groupoid laws.
  - `isGroupoid S¹` requires showing that all path spaces of S¹ are sets,
    which follows from `isSetΩS¹` via basechange. This uses the full structure
    of the S¹ HIT.
  - The tower structure is explicit: assoc, rUnit, lUnit are 2-paths;
    asking whether two 2-paths are equal requires a 3-path. No quotienting
    is performed — the structure is native to the types.
  - Contrast with Coq: the groupoid laws are proved by path induction (J),
    not by interval computation; they exist as terms, but their computational
    content differs.
  - Contrast with Lean 4: the groupoid laws exist but collapse under
    proof-irrelevance; the 2-paths assoc, rUnit, etc. are all equal to refl
    in Prop. The hierarchy above floor 0 is erased. ✗
-}
