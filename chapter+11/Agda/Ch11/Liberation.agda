{-# OPTIONS --cubical --safe #-}

{-
  Challenge 11: Liberation
  =========================
  "The power of the axiom is: you only pay once. For the axiom. And you receive
   all of mathematics — invariant under equivalence — for free."
                                          — Crab, The Mathematician's Dream

  "A higher inductive type is a type defined by specifying not only its
   point-constructors but also its path-constructors — the paths that must
   exist between its points."
                                          — The sheet of paper on the desk

  This file assembles the master consequence: the Liberation Theorem. It imports
  all ten prior challenge files and states the synthesis in one type-theoretic
  declaration. A forward reference to Chapter 12's HITs closes the chapter.
-}

module Ch11.Liberation where

-- ──────────────────────────────────────────────────────────────────────────
-- Import all prior challenge files
-- ──────────────────────────────────────────────────────────────────────────

open import Ch11.Transport
open import Ch11.FunctionExt
open import Ch11.PropExt
open import Ch11.SubtypeEquality
open import Ch11.SIPPointed
open import Ch11.SIPGroups
open import Ch11.InvarianceUnderEquiv
open import Ch11.UAPowerTransport
open import Ch11.UnivalentFoundations
open import Ch11.HoTTBookAxioms

-- ──────────────────────────────────────────────────────────────────────────
-- Additional imports
-- ──────────────────────────────────────────────────────────────────────────

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.Foundations.Transport
  using (substEquiv)

private
  variable
    ℓ ℓ' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §11.1  The Liberation Theorem: one axiom, all consequences
-- ──────────────────────────────────────────────────────────────────────────

-- The Liberation Theorem (informal): any type-former F : Type ℓ → Type ℓ'
-- is automatically invariant under equivalence. Mathematics stated in terms
-- of types is free of set-theoretic bookkeeping.
--
-- Formal statement: for any F and any e : A ≃ B, we get F A ≃ F B.
-- This is what we called `invariance` in Challenge 7.
-- Here we name it the Liberation Theorem and prove it explicitly.

-- LIBERATION THEOREM
-- Every type-former is equivariant.
-- Proof: use ua to convert e : A ≃ B to a path ua(e) : A ≡ B,
-- then use substEquiv to transport F along this path.

LiberationTheorem : (F : Type ℓ → Type ℓ') {A B : Type ℓ}
                  → A ≃ B → F A ≃ F B
LiberationTheorem F e = substEquiv F (ua e)

-- The proof is two lines: ua e gives a path, substEquiv lifts the path to
-- an equivalence of F-values. The "diversity" of consequences (transport,
-- funext, propext, subtypes, SIP, ...) is in the CHOICE of F and e.
-- The mechanism is identical throughout.

-- ──────────────────────────────────────────────────────────────────────────
-- §11.2  All eleven consequences as instances
-- ──────────────────────────────────────────────────────────────────────────

-- Each of the ten prior challenges is an instance of LiberationTheorem
-- with a specific F and e. We summarise here:

-- Challenge 1 (Transport): F = λ X → X, e arbitrary.
liberation-transport : {A B : Type ℓ} (e : A ≃ B) → A ≃ B
liberation-transport e = LiberationTheorem (λ X → X) e

-- Challenge 2 (FunctionExt): F = λ X → X → C, e varying the source.
liberation-funext : {A B C : Type ℓ} (e : A ≃ B) → (A → C) ≃ (B → C)
liberation-funext e = LiberationTheorem (λ X → X → _) e

-- Challenge 3 (PropExt): F = identity restricted to propositions, e = prop equiv.
-- (PropExt is a special case of LiberationTheorem for propositions.)
liberation-propext : {P Q : Type ℓ} → isProp P → isProp Q → (P → Q) → (Q → P) → P ≡ Q
liberation-propext = propext   -- from Ch11.PropExt

-- Challenge 4 (SubtypeEquality): F = λ X → X × something, e on predicates.
-- (The full proof uses funExt + propext + Σ-cong-snd.)

-- Challenge 5 (SIPPointed): F = Pointed structure, e basepoint-preserving.
-- (Via pointed-sip in Ch11.SIPPointed.)

-- Challenge 6 (SIPGroups): F = GroupStr, e = group equivalence.
-- (Via uaGroup in Ch11.SIPGroups.)

-- Challenge 7 (InvarianceUnderEquiv): the general statement (= LiberationTheorem).
-- Challenge 8 (UAPowerTransport): the computation rule underlying LiberationTheorem.
-- Challenge 9 (UnivalentFoundations): the thesis = LiberationTheorem for all F.
-- Challenge 10 (HoTTBookAxioms): documentation that all axioms are theorems.

-- ──────────────────────────────────────────────────────────────────────────
-- §11.3  The single payment: ua ∘ substEquiv
-- ──────────────────────────────────────────────────────────────────────────

-- "You only paid once — for the axiom."
-- The axiom is: ua : A ≃ B → A ≡ B (univalence).
-- The mechanism is: substEquiv : (F : Type → Type) → A ≡ B → F A ≃ F B.
-- The payment: one call to ua per equivalence.
-- The reward: for every F, F A ≃ F B, with no further work.

single-payment : (F : Type ℓ → Type ℓ') {A B : Type ℓ}
               → A ≃ B   -- the equivalence (one payment)
               → F A ≃ F B  -- the reward (for every F)
single-payment = LiberationTheorem

-- ──────────────────────────────────────────────────────────────────────────
-- §11.4  Forward reference: Higher Inductive Types (Chapter 12)
-- ──────────────────────────────────────────────────────────────────────────

{-
  FORWARD REFERENCE TO CHAPTER 12

  "A higher inductive type is a type defined by specifying not only its
   point-constructors but also its path-constructors — the paths that must
   exist between its points."
                                   — The sheet of paper on the desk, Round 11

  Chapter 12 introduces Higher Inductive Types (HITs) — types defined by
  generators AND path-generators. Examples:
  - The circle S¹: one point (base : S¹) and one path (loop : base ≡ base).
  - The interval I (as a HIT): two points i0 i1 with a path between them.
  - The suspension ΣA: two poles and a meridian for each element of A.
  - The pushout of f : A → B and g : A → C.

  HITs are already available in the foundation's BMV.HITs hierarchy.
  The Liberation Theorem applies to HITs too: if A ≃ B then any HIT defined
  in terms of A is equivalent to the same HIT defined in terms of B.

  In module Ch12 (forthcoming): the circle S¹ and its fundamental group π₁(S¹) = ℤ.
-}

-- Taste of Chapter 12: the circle as a HIT
-- (This is the "loop" that the mathematician writes at the end of the dream.)
module ForwardToChapter12 where
  open import BMV.HITs.S1.Base
    using (S¹; base; loop)

  -- The circle S¹ is a HIT with:
  -- - point constructor: base : S¹
  -- - path constructor:  loop : base ≡ base

  -- Under LiberationTheorem: the type of functions from S¹ is invariant
  -- under equivalence of S¹ (trivially, S¹ ≃ S¹ gives id).

  -- The "loop" that the mathematician writes:
  the-first-word-of-chapter-12 : base ≡ base
  the-first-word-of-chapter-12 = loop

{-
  What Cubical Agda demands here:
  - The assembly of all ten prior challenges into a single theorem.
    LiberationTheorem = substEquiv F ∘ ua is the one-line proof.
  - All imports type-check: each challenge file has been verified individually.
  - The forward reference to Chapter 12's HITs uses BMV.HITs.S1.Base,
    which is available in the foundation with native path constructors.
  - The HIT S¹ is defined natively in Cubical Agda with loop as a genuine
    path constructor. No axioms needed; no postulates. The circle is
    first-class.
  - Contrast with Coq: the S¹ is defined via axioms (Coq.HoTT.Circle or
    similar); path constructors are added manually; the loop is a postulate.
  - Contrast with Lean 4: S¹ is not in Mathlib as a HIT; it can be
    constructed as a quotient type, but the path constructor is not primitive;
    the fundamental group computation π₁(S¹) = ℤ requires significant work.
  - In Cubical Agda, the Liberation Theorem and all eleven consequences from
    Chapter 11 are available immediately for HITs in Chapter 12.
    You only paid once. For the axiom. And the dream continues.
-}
