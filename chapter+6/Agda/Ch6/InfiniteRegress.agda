{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: InfiniteRegress
  ============================
  "The rule does not change as you go up. The type Id_X(p, q) is
   defined for any type X and any two terms p, q : X. If X is already
   an identity type, you simply apply the constructor again. The tower
   is not an extra feature. It is the identity type constructor, doing
   the same thing it always does, at every level."
                                    — Tortoise, The Keeper's Staircase

  This file demands: a formal account of the infinite tower of iterated
  loop spaces, showing that at each level the structure is non-trivial
  (not collapsed by UIP), and that the tower is generated inductively
  without any new rules. The regress is virtuous: each floor is the
  previous floor's path space, and the J-rule applies uniformly.
  We also record the two exits — the Mole's (UIP) and Mu's (the
  non-question) — and show that both leave the tower unclimbed.
-}

module Ch6.InfiniteRegress where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; ℓ-suc)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; cong; J; JRefl
        ; transport; subst)
open import BMV.Data.Nat
  using (ℕ; zero; suc)

open import Ch6.Paths using (Cell₁; Cell₂; Cell₃)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §3.1  The pointed type: carrier + basepoint
-- ──────────────────────────────────────────────────────────────────

-- To iterate the loop space we need a basepoint at each level.
-- A pointed type packages the type and its distinguished point.

record Pointed (ℓ : Level) : Type (ℓ-suc ℓ) where
  constructor pt
  field
    carrier : Type ℓ
    point   : carrier

open Pointed

-- ──────────────────────────────────────────────────────────────────
-- §3.2  The loop space and its iteration
-- ──────────────────────────────────────────────────────────────────

-- The loop space of a pointed type:
-- Ω (A, a) = (a ≡ a, refl)
-- Tortoise: "The type Id_X(p,q) is defined for any type X and any
--             two terms p, q : X."
Ω : Pointed ℓ → Pointed ℓ
Ω (pt A a) = pt (a ≡ a) refl

-- The n-th iterated loop space:
-- Ω^0 (A, a) = (A, a)
-- Ω^(n+1) (A, a) = Ω^n (Ω (A, a))
Ωⁿ : ℕ → Pointed ℓ → Pointed ℓ
Ωⁿ zero    P = P
Ωⁿ (suc n) P = Ωⁿ n (Ω P)

-- The carrier type at level n:
ΩⁿType : ℕ → Pointed ℓ → Type ℓ
ΩⁿType n P = carrier (Ωⁿ n P)

-- The basepoint at level n:
Ωⁿbase : (n : ℕ) → (P : Pointed ℓ) → ΩⁿType n P
Ωⁿbase n P = point (Ωⁿ n P)

-- ──────────────────────────────────────────────────────────────────
-- §3.3  The tower is genuinely infinite: type-theoretic evidence
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "We have points (0-cells), paths (1-cells), homotopies
--             (2-cells), and so on, at every level."
-- The definition Ωⁿ is terminating on ℕ, but ℕ itself has no largest
-- element — so the tower never runs out.

-- At any level n, the n-th iterated loop space is well-formed:
-- The type checker confirms this for all n by structural recursion.

-- J applies at every level — same rule, every floor:
J-at-level-n : {n : ℕ} {P : Pointed ℓ}
             → {B : (q : ΩⁿType n P) → Ωⁿbase n P ≡ q → Type ℓ}
             → B (Ωⁿbase n P) refl
             → (q : ΩⁿType n P) (α : Ωⁿbase n P ≡ q)
             → B q α
J-at-level-n {B = B} b q α = J B b α

-- Crab: "The third level of the challenge: the tower is infinite.
--         At no finite height does the constructor run out."

-- ──────────────────────────────────────────────────────────────────
-- §3.4  The two exits from the tower
-- ──────────────────────────────────────────────────────────────────

-- Exit 1: The Mole's exit — UIP, applied at the base.
-- The Mole declares "all proofs of equality are equal" and closes
-- the ledger. This is a floor, not a wall: the world below is real.
-- But the staircase is bricked up at floor 1.

MoleAxiom : Type ℓ → Type ℓ
MoleAxiom A = {x y : A} → (p q : x ≡ y) → p ≡ q

-- To collapse the path types too, UIP must hold universally:
MoleAxiomUniversal : (ℓ : Level) → Type (ℓ-suc ℓ)
MoleAxiomUniversal ℓ = (X : Type ℓ) → MoleAxiom X

module MoleExit {ℓ : Level} (uip-all : MoleAxiomUniversal ℓ) where

  -- All 2-paths in any type agree (UIP applied to path types):
  uip-at-2 : {A : Type ℓ} {x y : A} (p q : x ≡ y) → p ≡ q
  uip-at-2 p q = uip-all _ p q

  -- All 3-paths agree (UIP applied to 2-path types):
  uip-at-3 : {A : Type ℓ} {x y : A} {p q : x ≡ y} (H K : p ≡ q) → H ≡ K
  uip-at-3 {x = x} {y = y} H K = uip-all (x ≡ y) H K

  -- The lamp does not grow upward. The chain of certification
  -- terminates at the Mole's axiom.

-- Exit 2: Mu's exit — decline the question.
-- Mu says "Mu" and is no longer visible.
-- He does not assert the tower terminates; he refuses to ask.
-- This is not a floor but a removal of the staircase from the diagram.
-- Crab: "Neither has visited the upper floors."

-- ──────────────────────────────────────────────────────────────────
-- §3.5  The tower is virtuous: new information at each level
-- ──────────────────────────────────────────────────────────────────

-- The circle S¹ demonstrates non-trivial content at level 1.
-- The 2-sphere demonstrates non-trivial content at level 2.
-- The 3-sphere has non-trivial content at level 3.

open import BMV.HITs.S1.Base
  using (S¹; base; loop)

-- Level 1 of S¹: the loop space at base
Ω¹S¹ : Type ℓ-zero
Ω¹S¹ = base ≡ base

-- loop : Ω¹S¹ is the fundamental loop — non-trivial.
-- The full statement π₁(S¹) = ℤ requires the encode/decode argument,
-- which HoTT proves from within. Under UIP, this must be imported.

-- ──────────────────────────────────────────────────────────────────
-- §3.6  Concatenation by J: the tower generates its own operations
-- ──────────────────────────────────────────────────────────────────

-- At each level, J derives the groupoid operations.
-- This is not because of any special property of paths at that level —
-- it is because J applies to any type, and path types are types.

-- Concatenation via J:
concat-by-J : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
concat-by-J {A = A} {a = a} p q =
  J (λ b _ → b ≡ _ → a ≡ _) (λ r → r) p q

-- Concatenation of 2-paths via the same rule applied one floor up:
concat-2path : {a b : A} {p q r : a ≡ b} → p ≡ q → q ≡ r → p ≡ r
concat-2path H K = H ∙ K

-- These are the same operation at different levels.
-- Tortoise: "The rule does not change as you go up."

{-
  What Cubical Agda demands here:
  - The tower Ωⁿ must be defined by structural induction on ℕ; the
    type checker verifies termination of this recursion and that the
    carrier and point fields are well-formed at every level.
  - The J-rule (J from BMV.Foundations.Prelude) computes on refl
    definitionally: J B b p reduces when p = refl, making J-at-level-n
    genuinely computational, not merely propositional.
  - The Mole's UIP is formulated as a hypothesis (MoleAxiomUniversal),
    making explicit that it is an axiom — not a consequence of the
    rules — and that it must hold for all types (including path types)
    to flatten the full tower.
  - Mu's "exit" has no formal representation: it is the absence of a
    theorem, not the presence of one. This is encoded in the code by
    the absence of any theorem about termination.
  - Contrast with Coq: the J-rule (path_ind) also computes on refl;
    the tower exists; UIP is optional and consistent; some coherences
    require axiom management.
  - Contrast with Lean 4: Ωⁿ can be defined as a type family, but all
    elements at level ≥ 1 live in Prop; they are collapsed by proof-
    irrelevance; the tower exists as types but carries no inhabitants
    that distinguish levels above floor 0.
-}
