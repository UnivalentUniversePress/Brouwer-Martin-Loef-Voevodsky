{-# OPTIONS --cubical --safe #-}

{-
  Challenge 9: Univalent Foundations
  ====================================
  "The thesis of univalent foundations: all mathematical structure is invariant
   under equivalence. For any groupoid-valued type family F, the type Σ_{A:U} F(A)
   has the property that equivalent elements are equal. For F = id, this is just
   univalence."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the univalence theorem itself — proved as a theorem in Cubical
  Agda via Glue types, not postulated as an axiom. The file states the univalent
  foundations thesis in type-theoretic terms and demonstrates it for F = id.
  Univalence (theorem, not axiom) is marked explicitly wherever it appears.
-}

module Ch11.UnivalentFoundations where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; invEq; idEquiv; isEquiv
        ; invEquiv; compEquiv; equivEq)
open import BMV.Foundations.Univalence
  using (ua; uaβ; ~uaβ; univalence; pathToEquiv; uaη)
open import BMV.Foundations.Transport
  using (substEquiv)

private
  variable
    ℓ ℓ' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §9.1  Univalence: the theorem (not an axiom)
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, univalence is a THEOREM proved via Glue types.
-- The statement: the canonical map idtoeqv : (A ≡ B) → (A ≃ B) is an equivalence.
-- Equivalently: (A ≡ B) ≃ (A ≃ B).

-- THEOREM (Voevodsky/Coquand): Univalence holds in Cubical Agda.
-- This is NOT an axiom — it is proved from the Glue type construction.

univalence-theorem : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-theorem = univalence
-- Note: `univalence` from BMV.Foundations.Univalence is the THEOREM.
-- Its proof uses Glue types and is in the foundation.

-- The two directions:
-- - idtoeqv (path-to-equiv): (A ≡ B) → (A ≃ B)
idtoeqv : {A B : Type ℓ} → A ≡ B → A ≃ B
idtoeqv = pathToEquiv

-- - ua (equiv-to-path): (A ≃ B) → (A ≡ B)
-- Already imported as `ua` from BMV.Foundations.Univalence.

-- The two computation rules:
-- - idtoeqv (ua e) = e
open import BMV.Foundations.Univalence using (pathToEquiv-ua)
ua-then-idtoeqv : {A B : Type ℓ} (e : A ≃ B) → pathToEquiv (ua e) ≡ e
ua-then-idtoeqv e = pathToEquiv-ua e

-- - ua (idtoeqv p) = p
idtoeqv-then-ua : {A B : Type ℓ} (p : A ≡ B) → ua (pathToEquiv p) ≡ p
idtoeqv-then-ua p = uaη p

-- ──────────────────────────────────────────────────────────────────────────
-- §9.2  The Univalent Foundations Thesis
-- ──────────────────────────────────────────────────────────────────────────

-- The thesis: all mathematical structure is invariant under equivalence.
-- Type-theoretic version: for any type-former F : Type ℓ → Type ℓ',
-- and for any two equivalent types A ≃ B, the types F(A) and F(B) are equivalent.
--
-- Moreover: in the Σ-type Σ_{A:Type ℓ} F(A), elements over equivalent types
-- are connected by a path.

-- The foundational principle: elements of Σ Type F over equivalent bases are equal.
-- This specialises to F = id as: (A, a₀) ≡ (B, b₀) iff A ≡ B and a₀ ≡ b₀ over the path.
-- For F = id the Σ-type is Σ (Type ℓ) (λ A → A), i.e., "the type of all pointed types"
-- in the broadest sense (type with an element).

-- For F = id: the SIP says (A, a) ≡ (B, b) iff ∃ e : A ≃ B with e(a) = b.
-- This is exactly what we proved in Challenge 5 (SIPPointed).
-- Here we state it using ua∙ from BMV.Foundations.Pointed.Base.

open import BMV.Foundations.Pointed.Base using (ua∙)

univalent-sigma : {A B : Type ℓ} (a : A) (b : B) (e : A ≃ B)
               → equivFun e a ≡ b
               → (A , a) ≡ (B , b)   -- path in Σ (Type ℓ) (λ X → X)
univalent-sigma a b e preserved = ua∙ e preserved

-- ──────────────────────────────────────────────────────────────────────────
-- §9.3  Consequences: what the thesis buys
-- ──────────────────────────────────────────────────────────────────────────

-- Any proposition about a type A is automatically transportable to B:
proposition-transport : {A B : Type ℓ} (e : A ≃ B)
                      → (P : Type ℓ → Type ℓ')
                      → P A → P B
proposition-transport e P = transport (cong P (ua e))

-- Two equivalent types are "the same" from the perspective of any predicate:
-- (This is just transport, but stated as the univalent foundations thesis.)
univalent-thesis : {A B : Type ℓ} (e : A ≃ B)
                 → (P : Type ℓ → Type ℓ') → P A ≡ P B
univalent-thesis e P = cong P (ua e)

-- ──────────────────────────────────────────────────────────────────────────
-- §9.4  Consistency note
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles asks: "so everything we have been doing is consistent?"
-- Tortoise: "consistent and computable."
--
-- In Cubical Agda, consistency follows from:
-- 1. The Glue type construction (Coquand et al., 2018) provides a model
--    of Cubical Type Theory in which univalence holds definitionally.
-- 2. Cubical Type Theory has a set-theoretic model (simplicial sets).
-- 3. Therefore Cubical Agda is consistent relative to ZFC + inaccessible cardinals.
--
-- The Agda --safe flag ensures no inconsistent axioms are postulated.

-- We mark this note as a comment, not a theorem (consistency is metatheoretical).
{-
  CONSISTENCY NOTE:
  All proofs in this file and in the BMV Chapter 11 Agda code use --cubical --safe.
  No axioms are postulated. Univalence is proved as a theorem.
  The foundation is consistent by the model in simplicial sets / cubical sets.
-}

{-
  What Cubical Agda demands here:
  - univalence: the theorem (A ≡ B) ≃ (A ≃ B), proved from Glue types.
    This is the central theorem of Cubical Agda. It is NOT an axiom.
    The Glue type provides the computational content: ua followed by transport
    reduces to the equivalence function (uaβ).
  - ua and pathToEquiv as inverse functions: ua ∘ pathToEquiv = id and
    pathToEquiv ∘ ua = id (both propositionally, via uaη and pathToEquiv-ua).
  - The Univalent Foundations Thesis (that all mathematics is invariant under
    equivalence) follows from univalence + transport. It is not a new axiom.
  - Contrast with Book HoTT: univalence is added as an AXIOM (Axiom 2.10.3).
    It does not compute. The computation rule uaβ holds propositionally but
    not definitionally. Consistency is established by separate model-theoretic
    argument (simplicial sets model, Kapulkin-Lumsdaine).
  - Contrast with Lean 4: Lean 4 does not have univalence. Lean 4 + Mathlib
    has propext and funext as axioms but not the full univalence for Types.
    The Univalent Foundations Thesis cannot be stated, let alone proved, in Lean 4.
-}
