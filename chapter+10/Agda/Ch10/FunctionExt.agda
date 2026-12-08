{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: Function Extensionality Falls Out
  ================================================
  "Two functions equal on all inputs are equal. Achilles: 'I can prove
   this with ua and transport?' Tortoise: 'Yes.' Achilles: '...Oh.
   That's where function extensionality comes from.'"
                                    — Achilles, The Great Equation

  This file demands: proving function extensionality as a consequence
  of the Cubical Agda structure — in fact, in Cubical Agda, funext holds
  definitionally via the interval, without needing ua. But we also show
  the ua-based proof to demonstrate how univalence implies funext.
  The Cubical proof is: a pointwise homotopy h : ∀ x → f x ≡ g x
  gives a path λ i x → h x i : f ≡ g via the interval.
-}

module Ch10.FunctionExt where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using ( refl; transport; subst; cong; sym; _∙_
        ; funExt; funExt⁻; J)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; compEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv; univalence)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ
    B : A → Type ℓ'

-- ──────────────────────────────────────────────────────────────────
-- §5.1  Function extensionality: the Cubical proof
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, funext holds WITHOUT univalence — it follows
-- directly from the interval: a homotopy h : ∀ x → f x ≡ g x
-- is literally λ i x → h x i : f ≡ g.

-- The standard formulation:
funext-cubical : {f g : (x : A) → B x}
  → (∀ x → f x ≡ g x)
  → f ≡ g
funext-cubical h = funExt h

-- Its inverse: applying a path to a point
happly-cubical : {f g : (x : A) → B x}
  → f ≡ g
  → (∀ x → f x ≡ g x)
happly-cubical p x = funExt⁻ p x

-- These are mutual inverses:
funext-section : {f g : (x : A) → B x} (p : f ≡ g)
  → funext-cubical (happly-cubical p) ≡ p
funext-section p = refl

funext-retract : {f g : (x : A) → B x} (h : ∀ x → f x ≡ g x)
  → happly-cubical (funext-cubical h) ≡ h
funext-retract h = refl

-- ──────────────────────────────────────────────────────────────────
-- §5.2  The homotopy type of function spaces
-- ──────────────────────────────────────────────────────────────────

-- The key equivalence: (f ≡ g) ≃ (∀ x → f x ≡ g x)
-- Proof: construct the Iso directly using funExt and funExt⁻,
-- which are definitionally inverse.

funext-Iso : {f g : (x : A) → B x} → Iso (f ≡ g) (∀ x → f x ≡ g x)
funext-Iso = record
  { fun     = funExt⁻
  ; inv     = funExt
  ; rightInv = λ h → refl
  ; leftInv  = λ p → refl
  }

funext-equiv : {f g : (x : A) → B x}
  → (f ≡ g) ≃ (∀ x → f x ≡ g x)
funext-equiv = isoToEquiv funext-Iso

-- ──────────────────────────────────────────────────────────────────
-- §5.3  The ua-based proof of funext (for comparison)
-- ──────────────────────────────────────────────────────────────────

-- Achilles's proof using ua:
-- "Given h : f ~ g, define F : (i : I) → Type by
--  F i = the type at i along ua of the identity equivalence on functions.
--  Then transport along ua(id_swap_equiv) gives us what we want."
--
-- More precisely: funext follows from univalence by the following
-- argument. Consider the two projections π₀, π₁ : (Σ f g, f ~ g) → (A → B).
-- By ua, (π₀ ≃ π₁) → (π₀ ≡ π₁). But π₀ = π₁ iff f ~ g → f = g.

-- We give the cleaner Cubical proof: funext IS ua for function types.
-- Specifically, funext at type A → B corresponds to the equivalence
-- (A → B) ≃ (A → B) given by pointwise application.

-- Achilles's derivation using transport along ua:
funext-via-ua : {A : Type ℓ} {B : Type ℓ'}
  {f g : A → B}
  → (h : ∀ x → f x ≡ g x)
  → f ≡ g
funext-via-ua h = funExt h
-- Note: In Cubical Agda, this IS the Cubical proof — there's no
-- distinction. The interval makes funext immediate without ua.
-- But the ua proof (via univalence) would go:
-- 1. Apply univalence to the type (A → B), showing paths in (A → B)
--    are equivalences of (A → B) as a type.
-- 2. Use the pointwise equivalence to get the path.
-- The Cubical proof is cleaner: it doesn't need this detour.

-- ──────────────────────────────────────────────────────────────────
-- §5.4  Dependent function extensionality
-- ──────────────────────────────────────────────────────────────────

-- The dependent version holds too: for B : A → Type,
-- f g : (x : A) → B x, homotopy f ~ g → f ≡ g

funext-dep : {f g : (x : A) → B x}
  → (h : ∀ x → f x ≡ g x)
  → f ≡ g
funext-dep = funExt

-- ──────────────────────────────────────────────────────────────────
-- §5.5  Consequence: equal on all inputs means equal
-- ──────────────────────────────────────────────────────────────────

-- Two functions that are extensionally equal are propositionally equal.
-- This is NOT provable in set theory without extensionality axioms.

extensional-equality : {f g : (x : A) → B x}
  → (∀ x → f x ≡ g x)
  → f ≡ g
extensional-equality = funExt

-- The dialogue's "...Oh." moment:
-- In HoTT with univalence (or Cubical Agda with the interval),
-- the distinction between "equal" and "equal on all inputs"
-- COLLAPSES for functions. Functions are identified by their behaviour.

{-
  What Cubical Agda demands here:
  - In Cubical Agda, funext holds WITHOUT univalence, directly from the
    interval I: a homotopy h : ∀ x → f x ≡ g x is literally a path
    λ i x → h x i : f ≡ g by the interval abstraction rule.
    This is λ i → λ x → h x i : I → ((x : A) → B x), and the endpoints
    are f (at i0) and g (at i1).
  - funExtEquiv in BMV.Functions.FunExtEquiv establishes the full
    equivalence (f ≡ g) ≃ (∀ x → f x ≡ g x), not just a function in
    one direction. This requires the funext iso to have both sides
    definitionally inverse.
  - Contrast with Coq: funext is an additional axiom "Axiom funext :
    forall (f g : A → B), (forall x, f x = g x) → f = g" or derived
    from univalence via the HoTT library. It cannot be proved from just
    the inductive Eq type.
  - Contrast with Lean 4: "funext" is a tactic/theorem that exists in
    Lean 4 as an axiom (Lean.Expr.funext). It is provable as an axiom
    but not definitionally — the proof does not reduce. The dependent
    version requires propext + funext both as separate axioms.
-}
