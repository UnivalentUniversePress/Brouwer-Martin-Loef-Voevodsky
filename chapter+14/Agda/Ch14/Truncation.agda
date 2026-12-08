{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2–4, 10–11: Truncation
  =================================
  "Let us see what the chemical bath can do."
  — Tortoise, The Specification Game

  This file demands: native HIT path constructors for propositional
  truncation. In Cubical Agda, the constructor `squash₁ : ∀ (x y : ∥A∥₁) → x ≡ y`
  is a genuine path constructor — the interval I witnesses the path
  computationally. The universal property is proved by elimination
  into a mere proposition, not by an axiom. The n-truncation ‖A‖_n
  (from BMV.HITs.Truncation.Base) similarly uses native higher path
  constructors for each level n.
-}

module Ch14.Truncation where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr; isGroupoid
        ; isContr→isProp
        ; funExt; _,_; Σ-syntax; fst; snd)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc; _+_)
open import BMV.Foundations.HLevels
  using ( isOfHLevel; isOfHLevelSuc; isOfHLevelΠ; TypeOfHLevel
        ; isOfHLevelPath')
open import BMV.Foundations.Isomorphism
  using (Iso; iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)

-- Propositional truncation as a HIT
open import BMV.HITs.PropositionalTruncation.Base
  using (∥_∥₁; ∣_∣₁; squash₁)
open import BMV.HITs.PropositionalTruncation.Properties as PropTrunc
  using (isPropPropTrunc; elim) renaming (rec to rec₁; map to map₁)

-- n-truncation as a HIT (hub-and-spoke construction)
open import BMV.HITs.Truncation.Base
  using (hLevelTrunc; ∥_∥_; ∣_∣ₕ)
open import BMV.HITs.Truncation.Properties as NTrunc
  using ( isOfHLevelTrunc; truncIdempotent
        ; univTrunc)
  renaming (rec to recₙ; elim to elimₙ; map to mapₙ)

private
  variable
    ℓ ℓ' : Level
    A B P : Type ℓ
    n : ℕ

-- ──────────────────────────────────────────────────────────────────
-- §1  Propositional truncation ‖A‖₋₁ as a HIT (Rounds 3–4)
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, ∥A∥₁ is defined natively as:
--
--   data ∥_∥₁ (A : Type ℓ) : Type ℓ where
--     ∣_∣₁  : A → ∥ A ∥₁
--     squash₁ : ∀ (x y : ∥ A ∥₁) → x ≡ y
--
-- The path constructor `squash₁` is a genuine cubical path, not an axiom.
-- This is the "sq" constructor from the dialogue: ∀ a b → |a| = |b|.

-- ‖A‖₋₁ is a mere proposition:
propTrunc-isProp : isProp ∥ A ∥₁
propTrunc-isProp = isPropPropTrunc

-- The truncation map |–| : A → ∥A∥₁
truncate₋₁ : A → ∥ A ∥₁
truncate₋₁ = ∣_∣₁

-- ──────────────────────────────────────────────────────────────────
-- §2  Universal property of ‖A‖₋₁ (Round 4 — The Mole's Paradise)
-- ──────────────────────────────────────────────────────────────────

-- The Mole's triumph: every map A → P (where P is a mere proposition)
-- factors uniquely through ‖A‖₋₁.
--
-- Proof strategy: use the eliminator `rec₁` from PropositionalTruncation.
-- Given isPropP : isProp P and f : A → P, `rec₁ isPropP f` gives the
-- factorisation f̄ : ∥A∥₁ → P. This is definitionally correct on ∣a∣₁.

propTrunc-universalProperty
  : (isPropP : isProp P)
  → (f : A → P)
  → ∥ A ∥₁ → P
propTrunc-universalProperty = rec₁

-- The factorisation computes on points:
propTrunc-factor-computes
  : (isPropP : isProp P)
  → (f : A → P)
  → (a : A)
  → propTrunc-universalProperty isPropP f ∣ a ∣₁ ≡ f a
propTrunc-factor-computes isPropP f a = refl

-- The factorisation is unique (any two maps ∥A∥₁ → P to a prop are equal):
propTrunc-factor-unique
  : (isPropP : isProp P)
  → (g h : ∥ A ∥₁ → P)
  → g ≡ h
propTrunc-factor-unique {P = P} isPropP g h =
  -- Proof: funExt, then eliminate from ∥A∥₁; path in P is a prop
  -- since paths in a proposition are contractible (isOfHLevelPath' gives isProp of paths)
  funExt (elim (λ x → isContr→isProp (isOfHLevelPath' 0 isPropP (g x) (h x)))
               (λ a → isPropP (g ∣ a ∣₁) (h ∣ a ∣₁)))

-- The existential quantifier of set-theoretic logic is propositional
-- truncation of a sigma type: ∃ x : A, P x  :=  ∥ Σ A P ∥₁
-- This recovers the Mole's world: witness required to construct, not recoverable.

∃-as-truncation
  : (A : Type ℓ)
  → (P : A → Type ℓ')
  → Type (ℓ-max ℓ ℓ')
∃-as-truncation A P = ∥ Σ-syntax A P ∥₁

-- ──────────────────────────────────────────────────────────────────
-- §3  n-truncation ‖A‖_n in general (Rounds 2, 10)
-- ──────────────────────────────────────────────────────────────────

-- The foundation implements ‖A‖_n via the hub-and-spoke
-- construction (BMV.HITs.Truncation.Base). The key theorem:
-- ∥A∥ₙ is an n-type.

n-trunc-is-n-type : (n : ℕ) → isOfHLevel n (∥ A ∥ n)
n-trunc-is-n-type = isOfHLevelTrunc

-- The truncation map — the "development process" (Round 10):
truncation-map : (n : ℕ) → A → ∥ A ∥ n
truncation-map n = ∣_∣ₕ

-- Functoriality: a map f : A → B induces ‖f‖ : ‖A‖ₙ → ‖B‖ₙ
trunc-map : (n : ℕ) → (A → B) → ∥ A ∥ n → ∥ B ∥ n
trunc-map n f = mapₙ f

-- Idempotency: if A is already an n-type, ‖A‖ₙ ≡ A
trunc-idempotent : (n : ℕ) → isOfHLevel n A → ∥ A ∥ n ≡ A
trunc-idempotent = truncIdempotent

-- ──────────────────────────────────────────────────────────────────
-- §4  Universal property of n-truncation (Round 11)
-- ──────────────────────────────────────────────────────────────────

-- Every map from A to an n-type factors uniquely through ‖A‖ₙ.
-- Crab's statement: "The specification determines the space uniquely
-- up to equivalence."
--
-- The library provides this as univTrunc (an Iso):
-- univTrunc n : Iso (∥A∥ₙ → B.fst) (A → B.fst)  for B : TypeOfHLevel ℓ n

-- The universal property (adjunction) for n-truncation.
-- univTrunc n gives the Iso (hLevelTrunc n A → B.fst) ≅ (A → B.fst)
-- for any B : TypeOfHLevel ℓ n.
-- This is the adjunction between n-truncated types and all types,
-- stated without the word "adjoint" — as Tortoise says: "the specification
-- determines the space uniquely up to equivalence."
--
-- We directly re-export univTrunc as the universal property:
nTrunc-universalProperty = univTrunc

-- ──────────────────────────────────────────────────────────────────
-- §5  Postnikov sections (the tower maps)
-- ──────────────────────────────────────────────────────────────────

-- The section maps of the Postnikov tower:
-- ‖A‖_{n+1} → ‖A‖_n
-- These exist by the universal property: ‖A‖_n is an n-type,
-- which is also a (n+1)-type (by isOfHLevelSuc).
-- So the map ∣–∣ : A → ‖A‖_n factors through ‖A‖_{n+1}.

postnikov-section : (n : ℕ) → ∥ A ∥ (1 + n) → ∥ A ∥ n
postnikov-section n =
  -- recₙ at level (1+n) needs codomain to be a (1+n)-type.
  -- ∥A∥_n is an n-type; n-types are also (1+n)-types via isOfHLevelSuc.
  recₙ (isOfHLevelSuc n (isOfHLevelTrunc n)) (∣_∣ₕ)

-- The section commutes with the truncation maps on points:
postnikov-section-commutes : (n : ℕ) (a : A)
  → postnikov-section {A = A} n (∣ a ∣ₕ) ≡ (∣ a ∣ₕ)
postnikov-section-commutes n a = refl

{-
  What Cubical Agda demands here:
  - The HIT ∥A∥₁ (propositional truncation) has a genuine path
    constructor squash₁ built from the cubical interval I. This is
    not an axiom — it has computational content. The constructor
    directly witnesses that any two elements of ∥A∥₁ are equal by
    a path in ∥A∥₁ itself.
  - The n-truncation ∥A∥ₙ is defined via the hub-and-spoke HIT,
    which generalises the propositional case. At each level n, the
    spoke constructor provides a genuine (n+1)-dimensional path
    structure that collapses all spheres of dimension n.
  - The eliminator `recₙ` computes definitionally on point
    constructors: recₙ h f ∣a∣ₕ reduces to f a. This computational
    content is essential for postnikov-section-commutes to hold by
    refl.
  - The universal property (univTrunc) is a theorem, not an axiom.
    It follows from the HIT eliminator's definitional behaviour.
  - Contrast with Coq + HoTT library: propositional truncation is
    also a HIT (squash constructor), and the universal property also
    holds. However, computation is controlled by the path_ind
    axiom rather than the cubical interval, so some definitional
    equalities become propositional.
  - Contrast with Lean 4 + Mathlib: `Trunc` is a Prop-valued
    quotient; the tower collapses above h-level 0. The n-truncation
    for n ≥ 1 is not natively available as a HIT — one must use
    Prop-valued quotients or postulate. The Mole's world (∥A∥₋₁)
    IS available (as Prop), but the full tower is not.
-}
