{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: VirtuousRegress
  =============================
  "The regress measures how interesting the space is. The height at
   which it becomes trivial — if it becomes trivial — is the space's
   homotopy dimension."
                                    — Tortoise, The Keeper's Staircase

  "In HoTT, you do not add ∞-groupoid structure to types. Types have
   ∞-groupoid structure the way the lamp has its light: it is not added
   to the lamp. It is what the lamp does."
                                    — Crab, The Keeper's Staircase

  This file demands: a formal account of why the infinite tower is
  virtuous (not vicious), including the ∞-groupoid structure on every
  type, the h-level hierarchy measuring how deep the tower runs, and
  univalence as a THEOREM (not an axiom) in Cubical Agda. The lamp
  burns past its appointed time — not because something has gone
  wrong, but because the chain of certification continues.
-}

module Ch6.VirtuousRegress where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; _∧_; _∨_; Level; ℓ-zero; ℓ-suc)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_; PathP
        ; cong; transport; subst; funExt
        ; J; JRefl; isProp; isSet
        ; isContr; hcomp; transp)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso)
open import BMV.Foundations.Equiv
  using (_≃_; idEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaIdEquiv; univalence; pathToEquiv)
open import BMV.Foundations.HLevels
  using (isOfHLevel)
open import BMV.Data.Nat
  using (ℕ; zero; suc)

open import Ch6.Paths   using (Cell₁; Cell₂; Cell₃; isGroupoid-explicit)
open import Ch6.JRule   using (J-rule; concat-from-J; sym-from-J)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §6.1  Virtuous vs. vicious regress
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "My first instinct was yes. A regress that never
--             terminates seems like a failure."
-- Crab: "A virtuous regress reveals structure: at each level, you
--         learn something new about the object."

-- A VICIOUS regress defers justification:
--   to establish X, need Y; to establish Y, need Z; need X. Circular.
-- A VIRTUOUS regress reveals structure:
--   each floor is the identity type of the floor below.
--   The n-th floor carries πₙ(A) — genuinely new information.

-- The tower is virtuous because:
-- 1. Each level is DEFINED IN TERMS of the previous level.
-- 2. The J-rule REDUCES claims at level n to claims at level n-1.
-- 3. The base case (refl) terminates the reduction.
-- 4. Each level carries information not available at the level below.

-- ──────────────────────────────────────────────────────────────────
-- §6.2  The ∞-groupoid structure on every type
-- ──────────────────────────────────────────────────────────────────

-- The ∞-groupoid structure on a type A consists of:
-- - Composition at each level (from J)
-- - Identities at each level (refl at each level)
-- - Inverses at each level (sym at each level)
-- - Coherence conditions at each level (proved by J)
-- This structure is not added — it is what types are.

record InfGroupoidData (A : Type ℓ) : Type ℓ where
  field
    -- 1-morphism operations
    compose   : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
    inverse   : {a b : A}   → a ≡ b → b ≡ a
    unit      : {a : A}     → a ≡ a
    -- Groupoid laws (each is a 2-path, proved, not assumed)
    lUnit-law : {a b : A} (p : a ≡ b)
              → compose unit p ≡ p
    rUnit-law : {a b : A} (p : a ≡ b)
              → compose p unit ≡ p
    assoc-law : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
              → compose (compose p q) r ≡ compose p (compose q r)
    lCancel-law : {a b : A} (p : a ≡ b) → compose (inverse p) p ≡ unit
    rCancel-law : {a b : A} (p : a ≡ b) → compose p (inverse p) ≡ unit

open import BMV.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; lCancel; rCancel)

-- Every type carries this structure — not by axiom but by construction:
every-type-is-groupoid : (A : Type ℓ) → InfGroupoidData A
every-type-is-groupoid A = record
  { compose     = _∙_
  ; inverse     = sym
  ; unit        = refl
  ; lUnit-law   = λ p → sym (lUnit p)
  ; rUnit-law   = λ p → sym (rUnit p)
  ; assoc-law   = λ p q r → sym (assoc p q r)
  ; lCancel-law = lCancel
  ; rCancel-law = rCancel
  }

-- Crab: "Every type is already an ∞-groupoid."
-- The structure is not added to the type. It is what the type is.

-- ──────────────────────────────────────────────────────────────────
-- §6.3  Univalence — a THEOREM in Cubical Agda
-- ──────────────────────────────────────────────────────────────────

-- THEOREM (not axiom): (A ≡ B) ≃ (A ≃ B)
-- In Coq + HoTT library, this is an AXIOM — it has no computational
-- content; univalence-uaβ must be stated separately.
-- In Cubical Agda, this is PROVED from the Glue type constructor
-- and the interval. Transporting along (ua e) applies e: this is
-- computational, not just propositional.

-- The ua direction: equivalence → path
-- THEOREM: ua is a function, proved from the Glue primitive.
ua-is-theorem : A ≃ B → A ≡ B
ua-is-theorem e = ua e

-- The pathToEquiv direction: path → equivalence
-- Transport along p gives a map A → B; this is an equivalence.
path-to-equiv : A ≡ B → A ≃ B
path-to-equiv p = pathToEquiv p

-- The full univalence equivalence:
-- univalence : (A ≡ B) ≃ (A ≃ B)
-- This is proved in BMV.Foundations.Univalence from the
-- Glue type constructor, which gives ua its computational behaviour.
-- We do not postulate it; we import the proof.
univalence-theorem : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-theorem = univalence

-- Why this matters for the ∞-groupoid story:
-- The universe 𝒰 itself is a type. Its path structure is the
-- equivalence structure: paths in 𝒰 are equivalences of types.
-- The ∞-groupoid structure on 𝒰 is the structure of type equivalences.

-- ──────────────────────────────────────────────────────────────────
-- §6.4  The Kan condition — built into Cubical Agda
-- ──────────────────────────────────────────────────────────────────

-- A Kan complex is a simplicial set in which every horn can be filled.
-- In Cubical Agda, this is not an axiom — it is the hcomp primitive:
-- every "open box" (a cube with one face missing) can be completed.
-- This makes every type a Kan complex by construction.

-- Path composition is horn filling at dimension 1:
-- Given p : a ≡ b and q : b ≡ c, filling the Λ²₁ horn gives p ∙ q.
-- hcomp completes the square.

-- We demonstrate the Kan condition at dimension 1:
-- Fill a square: given p and q, produce the composite.
kan-fill-demo : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
kan-fill-demo p q = p ∙ q

-- The hcomp primitive (used internally by _∙_) is available to fill
-- any dimension of cube in any type. This is not an axiom; it is
-- the operational semantics of Cubical Agda's type theory.

-- ──────────────────────────────────────────────────────────────────
-- §6.5  The h-level hierarchy: measuring the tower's depth
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "The tower terminates, for a given space, at the height
--             of its homotopy dimension."
-- Tortoise: "The regress measures how interesting the space is."

-- An n-type is a type whose tower is trivial above level n.
-- (Using HLevel where 0 = contractible, 1 = prop, 2 = set, etc.)

-- We re-derive isOfHLevel to show it is a direct recursion on ℕ:
-- (using the library's isContr directly)
isOfHLevel-direct : ℕ → Type ℓ → Type ℓ
isOfHLevel-direct zero    A = isContr A
isOfHLevel-direct (suc n) A = (x y : A) → isOfHLevel-direct n (x ≡ y)

-- Using the standard library version:
-- isOfHLevel 0 A  = contractible (one point up to ≡)
-- isOfHLevel 1 A  = mere proposition (any two points ≡)
-- isOfHLevel 2 A  = set (any two paths between the same points ≡)
-- isOfHLevel 3 A  = groupoid (identity types are sets)
-- isOfHLevel n A  = (n-1)-groupoid

-- ──────────────────────────────────────────────────────────────────
-- §6.6  Homotopy groups: what each floor measures
-- ──────────────────────────────────────────────────────────────────

-- πₙ(A, a) = the n-th homotopy group = ||Ωⁿ(A, a)||₀
-- (set-truncation of the n-th iterated loop space)

-- For the purposes of this file, we define the raw loop space:
HomotopyGroup-raw : ℕ → (A : Type ℓ) → A → Type ℓ
HomotopyGroup-raw zero    A a = A
HomotopyGroup-raw (suc n) A a = HomotopyGroup-raw n (a ≡ a) refl

-- The circle S¹: π₁(S¹) = ℤ
-- Proved entirely within HoTT via encode/decode (winding numbers).
-- This is not imported from classical topology; it is an internal proof.
open import BMV.HITs.S1.Base using (S¹; base; loop)
open import BMV.Data.Int using (ℤ)

-- The loop space at base in S¹:
Ω¹S¹ : Type ℓ-zero
Ω¹S¹ = base ≡ base

-- loop : Ω¹S¹ — the fundamental loop.
-- The full equivalence Ω¹S¹ ≃ ℤ (proved in BMV.HITs.S1)
-- is the internal proof that π₁(S¹) = ℤ. Under the Mole's UIP,
-- this must be imported from classical topology. HoTT proves it
-- from within, using the tower.

-- ──────────────────────────────────────────────────────────────────
-- §6.7  The virtuous regress: the lamp that burns past dawn
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "The tower is not a sign that something has gone wrong.
--             The tower is the topology. The regress does not go on
--             forever 'despite the mathematics' — it goes on forever
--             as the mathematics."
-- Crab: "The keeper certifies the lamp. The predecessor certified
--         the keeper. The chain holds not because we can see to the
--         beginning, but because each link is trustworthy."

-- The lamp burns past its appointed time — not a failure, but the
-- chain of certification continuing. The beacon has not been
-- extinguished because the last keeper has not yet come down.

-- The inscription at the sixth landing:
-- "The reader may notice that this chapter is numbered 6.
--  We offer no explanation at this time."

-- (The explanation exists. It is waiting at a higher landing —
-- a chapter with a higher index. The staircase continues. The tower
-- stands. The regress is virtuous.)

{-
  What Cubical Agda demands here:
  - Univalence must be marked as a THEOREM: it is proved from the
    Glue type constructor and the interval, not postulated. The
    transport along (ua e) is computational: it applies e.
  - The Kan condition (horn filling) is built into hcomp: every type
    has a working hcomp, making every type a Kan complex without any
    additional axiom or postulate.
  - The Homotopy Hypothesis cannot be fully formalised in Cubical Agda
    without a model-independent definition of ∞-groupoid; HoTT takes
    the hypothesis as foundational: types ARE homotopy types, with
    their tower of identity types as their ∞-groupoid structure.
  - isOfHLevel is a direct recursion on ℕ; we re-derive it to show it
    is the h-level hierarchy, not a mysterious predicate.
  - The full proof π₁(S¹) = ℤ is available in BMV.HITs.S1; it is
    an internal HoTT proof, not an import from classical topology.
  - Contrast with Coq: univalence is an AXIOM (no computational
    content); the Kan condition for HITs requires additional axioms;
    the Homotopy Hypothesis is a research programme, not a theorem.
  - Contrast with Lean 4: univalence is imported from Mathlib; it has
    no computational content in the Prop-based setting; the tower
    collapses at floor 0; π₁(S¹) = ℤ requires classical imports.
-}
