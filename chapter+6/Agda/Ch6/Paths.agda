{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Paths
  ==================
  "So to say that p and q are 'the same path,' I must provide a term
   H : p =_{a =_A b} q. The witness to their sameness is itself a
   type-theoretic object — a 2-path."
                                    — Achilles, The Keeper's Staircase

  This file demands: that paths be treated as genuine type-theoretic
  objects — functions I → A with definitional endpoints — so that the
  identity type constructor can be applied to them, producing 2-paths
  as first-class terms inhabiting types with their own tower structure.
  Cubical Agda achieves this via the primitive interval I: a path
  p : a ≡ b is literally a function I → A satisfying p i0 ≡ a and
  p i1 ≡ b definitionally, not merely propositionally.
-}

module Ch6.Paths where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_
        ; cong; transport; subst
        ; transportRefl
        ; J; JRefl
        ; isProp; isSet; isContr
        ; _,_; Σ; funExt)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ
    a b c d : A

-- ──────────────────────────────────────────────────────────────────
-- §1.1  Paths as functions from the interval
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, a path p : a ≡ b is a function I → A
-- with p i0 = a and p i1 = b definitionally.
-- The dialogue's first observation: paths are objects, not mere
-- truth values. They are as real as functions.

-- Reflexivity: the constant function on the interval.
refl-is-function : (a : A) → a ≡ a
refl-is-function a = λ i → a

-- Symmetry: reverse the interval direction.
-- If p travels from a to b, sym p travels from b to a.
sym-is-reversal : {a b : A} → a ≡ b → b ≡ a
sym-is-reversal p = λ i → p (~ i)

-- Crab: "A 2-path H : p =_{a =_A b} q is an inhabitant of the
--        identity type of the identity type."
-- In Cubical Agda this is fully concrete: H : I → I → A.

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The tower of n-cells: iterated identity types
-- ──────────────────────────────────────────────────────────────────

-- The dialogue's central observation: the identity type constructor
-- can be applied at every level. This is not a new rule — it is the
-- same rule, applied to whatever type occupies the position.

-- 0-cells: points of A
-- (These are just the terms a : A)

-- 1-cells: paths between points
Cell₁ : (a b : A) → Type _
Cell₁ a b = a ≡ b

-- 2-cells: paths between paths (homotopies)
-- Achilles: "We'd need a 2-path for that."
Cell₂ : {a b : A} (p q : a ≡ b) → Type _
Cell₂ p q = p ≡ q

-- 3-cells: paths between paths between paths
-- Achilles: "We'd need a 3-path for that."
Cell₃ : {a b : A} {p q : a ≡ b} (H K : p ≡ q) → Type _
Cell₃ H K = H ≡ K

-- 4-cells: and so on — the tower continues indefinitely
Cell₄ : {a b : A} {p q : a ≡ b} {H K : p ≡ q} (α β : H ≡ K) → Type _
Cell₄ α β = α ≡ β

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The dialogue situation: two paths, one identity type
-- ──────────────────────────────────────────────────────────────────

-- Achilles's situation: two paths between the same endpoints.
-- To say they are "the same path" requires a 2-path as explicit witness.
-- Tortoise: "Show me." — and Achilles must actually produce the term.

module FirstChallenge
    {a b : A}
    (p q : a ≡ b)
  where

  -- The type of homotopies between p and q:
  Homotopy : Type _
  Homotopy = p ≡ q

  -- Reflexivity: p is trivially homotopic to itself
  trivial-homotopy : p ≡ p
  trivial-homotopy = refl

  -- The Crab's correction: equality of paths requires an inhabitant
  -- of Homotopy, not merely a declaration.

-- ──────────────────────────────────────────────────────────────────
-- §1.4  Two homotopies: the second floor opens
-- ──────────────────────────────────────────────────────────────────

-- Tortoise's observation at the end of Round 1:
-- "The same question can be asked again, one floor up."
-- Two different homotopies H, K : p ≡ q may themselves differ —
-- requiring a 3-path to assert their agreement.

module SecondFloorOpens
    {a b : A}
    {p q : a ≡ b}
    (H K : p ≡ q)
  where

  -- Are H and K the same homotopy? This requires a 3-path.
  Agreement : Type _
  Agreement = H ≡ K

  -- Achilles: "...Oh. We'd need a 3-path for that.
  --            A term of type H =_{p =_{a=b} q} K."
  -- The Crab: "You see where this is going."

-- ──────────────────────────────────────────────────────────────────
-- §1.5  The circle and non-trivial 1-cells
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "Imagine the circle S¹. The loop ℓ and the concatenation
--             ℓ @ ℓ are both paths from base to base. Are they the same?
--             No. Their winding numbers differ."

-- We import the HIT S¹ and record the non-trivial path structure.
open import BMV.HITs.S1.Base
  using (S¹; base; loop)

-- loop : base ≡ base
-- loop ∙ loop : base ≡ base
-- The type (loop ≡ loop ∙ loop) is EMPTY — their winding numbers
-- differ (1 vs 2). No 2-path connects them.
-- This requires the full π₁(S¹) = ℤ computation to prove formally,
-- but we record the type:

loop-type : base ≡ base
loop-type = loop

loop-twice-type : base ≡ base
loop-twice-type = loop ∙ loop

-- The 2-path type (loop ≡ loop ∙ loop) is empty — a topological fact
-- about S¹ that emerges from within HoTT, not imported from outside.

-- ──────────────────────────────────────────────────────────────────
-- §1.6  The h-level hierarchy: how deep is the tower?
-- ──────────────────────────────────────────────────────────────────

-- A type's homotopy dimension is the level at which its tower becomes
-- trivial. The standard h-level predicates capture this:

-- Contractible (h-level -2 = 0 in Agda HLevel): a unique point
isContr-explicit : Type ℓ → Type ℓ
isContr-explicit A = Σ A λ c → (x : A) → c ≡ x

-- Mere proposition (h-level -1 = 1): any two elements are equal
isProp-explicit : Type ℓ → Type ℓ
isProp-explicit A = (x y : A) → x ≡ y

-- Set (h-level 0 = 2): any two parallel paths are equal
isSet-explicit : Type ℓ → Type ℓ
isSet-explicit A = (x y : A) → isProp-explicit (x ≡ y)

-- Groupoid (h-level 1 = 3): identity types are sets
isGroupoid-explicit : Type ℓ → Type ℓ
isGroupoid-explicit A = (x y : A) → isSet-explicit (x ≡ y)

-- For a general type, none of these conditions need hold.
-- The tower is genuinely infinite — that is the ∞-groupoid structure.

-- ──────────────────────────────────────────────────────────────────
-- §1.7  The J-rule applies uniformly at every level
-- ──────────────────────────────────────────────────────────────────

-- The J-rule: to prove P depending on any path p : a ≡ y,
-- it suffices to prove P at refl.
-- Critically: J applies to ANY type — including path types.
-- This is why the tower replicates with no new rules.

J-applied-to-paths : {a : A}
                   → {B : (y : A) → a ≡ y → Type ℓ'}
                   → B a refl
                   → (y : A) (p : a ≡ y)
                   → B y p
J-applied-to-paths {B = B} b y p = J B b p

-- J applied to 2-paths: the same rule, one floor higher.
J-applied-to-2paths : {a b : A} {p : a ≡ b}
                    → {B : (q : a ≡ b) → p ≡ q → Type ℓ'}
                    → B p refl
                    → (q : a ≡ b) (H : p ≡ q)
                    → B q H
J-applied-to-2paths {B = B} b q H = J B b H

-- The Crab: "The same machine runs at every floor."
-- No new rule is ever introduced. The tower is already there,
-- implied by the uniform application of J.

{-
  What Cubical Agda demands here:
  - Paths are genuine functions I → A, not opaque proof terms; this
    makes refl = λ i → a and sym p = λ i → p (~ i) definitional,
    giving the interval-based computational content.
  - The identity type constructor _≡_ is uniformly applicable at
    every level: to types, to path types, to 2-path types. No new
    formation rule is needed at each floor.
  - Each n-cell is a concrete Agda term with computational content,
    not a propositional equality proof that would collapse under UIP.
    The type checker tracks which floor each term lives on.
  - The S¹ HIT: Cubical Agda provides it natively with a path
    constructor; the fact that (loop ≡ loop ∙ loop) is empty is a
    genuine theorem, not an axiom.
  - Contrast with Coq: paths are inductive terms (path_ind is an axiom
    with a computation rule); the interval is not primitive; funext
    requires a separate axiom; 2-paths exist but the computational
    interpretation differs.
  - Contrast with Lean 4: Eq lives in Prop; all paths above floor 0
    are collapsed by proof-irrelevance; Cell₂ exists as a type but has
    at most one inhabitant (refl); the tower collapses at floor 1.
-}
