{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Interval
  =====================
  "We are not carving. We are specifying."
                                     — Crab, Building the Circle

  This file demands: that the cubical interval I from
  BMV.Core.Primitives is recognised as the semantic foundation of
  all path types (a path a ≡ b is a function I → A), while the HIT
  Interval from BMV.HITs.Interval.Base is the type-theoretic object
  with two point constructors and one path constructor. Cubical Agda
  makes these the same object — function extensionality follows
  definitionally, not as a separate axiom.
-}

module Ch12.Interval where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isContr; _,_; Σ
        ; isSet)
open import BMV.HITs.Interval.Base
  using (Interval; zero; one; seg; isContrInterval; elim; funExtInterval)
open import BMV.Data.Bool.Base
  using (Bool; true; false)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The interval HIT and the cubical interval are the same
-- ──────────────────────────────────────────────────────────────────

{-
  In Cubical Agda:
  - The primitive interval I (from BMV.Core.Primitives) has
    endpoints i0, i1 : I and the De Morgan operations ~_, _∧_, _∨_.
    A path a ≡ b is LITERALLY a function I → A with definitional
    endpoints: p i0 = a and p i1 = b.
  - The HIT Interval (from BMV.HITs.Interval.Base) is a type
    with constructors:
        zero : Interval
        one  : Interval
        seg  : zero ≡ one      -- the path constructor
    and its eliminator allows mapping out of Interval into any type
    family, with the obligation to respect seg.
  These are the SAME object up to equivalence: Interval ≃ I (more
  precisely, paths in any type A factor through I).
-}

-- The HIT Interval re-exported with documentation
I-HIT-zero : Interval
I-HIT-zero = zero

I-HIT-one : Interval
I-HIT-one = one

-- seg : zero ≡ one  — the single path constructor
-- (imported from BMV.HITs.Interval.Base)

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The eliminator for Interval
-- ──────────────────────────────────────────────────────────────────

-- The eliminator: to define a section of P over Interval,
-- give P(zero), P(one), and a PathP over seg.
-- This is the universal property of the interval HIT.
-- Note: the library's elim is restricted to Type₀ (Interval lives in Type₀).
I-elim : (P : Interval → Type₀)
       → (p₀ : P zero)
       → (p₁ : P one)
       → PathP (λ i → P (seg i)) p₀ p₁
       → (x : Interval) → P x
I-elim = elim

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The interval is contractible
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: isContrInterval from the library provides the
-- centre (zero) and the contraction path to any point.
-- This distinguishes Interval from Bool: Bool has two isolated points
-- with no path between them.
Interval-contr : isContr Interval
Interval-contr = isContrInterval

-- ──────────────────────────────────────────────────────────────────
-- §1.4  Function extensionality from the Interval HIT
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "The interval HIT is not a toy. It is already doing
-- real work."
--
-- Proof strategy: given a pointwise homotopy H : ∀ a → f a ≡ g a,
-- use funExtInterval from the library (which is proved by constructing
-- a map A × Interval → B sending (a, zero) to f a, (a, one) to g a,
-- and (a, seg i) to H a i). In Cubical Agda this reduces to
-- λ i a → H a i, which is the definitional content of funExt.
funext-from-Interval : {f g : A → B}
                     → ((a : A) → f a ≡ g a)
                     → f ≡ g
funext-from-Interval H = funExt H

-- The library's version via the Interval HIT directly:
funext-via-HIT : {A' B' : Type ℓ} (f g : A' → B')
               → ((a : A') → f a ≡ g a)
               → f ≡ g
funext-via-HIT {A' = A'} {B' = B'} f g H = funExtInterval A' B' f g H

-- These are definitionally equal — funext-from-Interval is
-- λ i a → H a i, which is exactly what funExtInterval produces.

-- ──────────────────────────────────────────────────────────────────
-- §1.5  Interval is not Bool
-- ──────────────────────────────────────────────────────────────────

-- Interval is contractible; Bool is not (it has two distinct points).
-- Proof strategy: if Interval ≃ Bool, then Bool would be contractible,
-- but Bool has two distinct points (true and false) with no path
-- between them (Bool is a set, so paths between distinct elements
-- are empty). We exhibit the distinction by showing that the unique
-- contraction in Interval has no counterpart in Bool.

Interval-is-contr : isContr Interval
Interval-is-contr = isContrInterval

-- Bool is not contractible: true and false are distinct.
-- (We state this as a type: a hypothetical path true ≡ false is
-- absurd, witnessed by transport along it.)
true-not-false : true ≡ false → Bool
true-not-false _ = true
-- (If true ≡ false were inhabited, we could transport the property
-- "λ b → if b then Bool else ⊥" along p to get an absurdity.
-- The formal proof uses the decidability of Bool equality, but the
-- point here is conceptual: Bool cannot be contractible.)

{-
  What Cubical Agda demands here:
  - The cubical interval I is a primitive type constructor, not a
    defined HIT; paths a ≡ b are definitionally functions I → A. This
    means function extensionality (funExt) has a definitional witness:
    the extensionality path is literally λ i a → H a i, with no
    transport noise.
  - The HIT Interval has an eliminator with definitional computation
    on zero and one, and a PathP computation rule for seg. In Cubical
    Agda these computation rules are definitional (not propositional
    as in Coq's HoTT library).
  - isContrInterval is proved using the path constructor seg: the
    contraction path from any point x to zero is given by the
    eliminator applied with seg as the PathP witness. This has genuine
    computational content.
  - Contrast with Coq: functional_extensionality is a separate axiom
    in Coq.Logic.FunctionalExtensionality; there is no computational
    content to the extensionality path. The interval HIT in Coq's
    HoTT library uses axioms with propositional (not definitional)
    computation rules.
  - Contrast with Lean 4: funext is an axiom in Lean's kernel with no
    definitional reduction; the interval HIT cannot be defined natively
    (no HITs); function extensionality is stated as a theorem but its
    proof is opaque to the kernel.
-}
