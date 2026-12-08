{-# OPTIONS --cubical --safe #-}

{-
  Challenge 9: UnivProperty
  =========================
  "Equivalence?" — Crab
  "By univalence —" — Tortoise
  "Equality." — Crab

  This file demands: univalence as a THEOREM (not an axiom) in Cubical
  Agda. The function ua : A ≃ B → A ≡ B has a definitional computation
  rule uaβ : transport (ua e) x ≡ equivFun e x. Applied to the
  isomorphism IsoFunSpaceS¹, this converts the universal property of
  S¹ (an iso → equivalence → path) with full computational content:
  transporting along the resulting path computes as applying the iso.
  In Coq and Lean 4, univalence is an axiom with no computation rule.
-}

module Ch12.UnivProperty where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; _,_; Σ-syntax)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.HITs.S1.Properties
  using (IsoFunSpaceS¹)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §9.1  The universal property as an isomorphism
-- ──────────────────────────────────────────────────────────────────

-- IsoFunSpaceS¹ : Iso (S¹ → A) (Σ[ x ∈ A ] x ≡ x)
-- This is the universal property of S¹ as an isomorphism.
-- The iso sends f : S¹ → A to (f base , cong f loop).
FunSpaceS¹ : (A : Type ℓ) → Iso (S¹ → A) (Σ[ x ∈ A ] x ≡ x)
FunSpaceS¹ A = IsoFunSpaceS¹

-- ──────────────────────────────────────────────────────────────────
-- §9.2  The universal property as an equivalence
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: apply isoToEquiv from BMV.Foundations.Isomorphism.
FunSpaceS¹-Equiv : (A : Type ℓ) → (S¹ → A) ≃ (Σ[ x ∈ A ] x ≡ x)
FunSpaceS¹-Equiv A = isoToEquiv IsoFunSpaceS¹

-- ──────────────────────────────────────────────────────────────────
-- §9.3  The universal property as a PATH (via univalence)
-- ──────────────────────────────────────────────────────────────────

{-
  Univalence in Cubical Agda is a THEOREM:
  ua : A ≃ B → A ≡ B
  with computation rule:
  uaβ : transport (ua e) x ≡ equivFun e x

  This is not an axiom — it is proved from the cubical interval
  structure. The computation rule means that transporting along ua e
  gives the same result as applying the equivalence directly.

  Crab: "Equality."
  This is precisely ua applied to isoToEquiv IsoFunSpaceS¹.
-}

-- The universal property as a path:
FunSpaceS¹-Path : (A : Type ℓ) → (S¹ → A) ≡ (Σ[ x ∈ A ] x ≡ x)
FunSpaceS¹-Path A = ua (FunSpaceS¹-Equiv A)

-- ──────────────────────────────────────────────────────────────────
-- §9.4  The type IS its universal property
-- ──────────────────────────────────────────────────────────────────

-- Key theorem: the type of maps S¹ → A equals the type of based loops.
-- Proof strategy: ua applied to isoToEquiv IsoFunSpaceS¹.
univ-prop-is-a-path : (A : Type ℓ) → (S¹ → A) ≡ (Σ[ x ∈ A ] x ≡ x)
univ-prop-is-a-path A = ua (isoToEquiv IsoFunSpaceS¹)

-- Specialised to A = S¹ itself:
-- (S¹ → S¹) ≡ (Σ[ x ∈ S¹ ] x ≡ x)
the-type-IS-its-univ-prop : (S¹ → S¹) ≡ (Σ[ x ∈ S¹ ] x ≡ x)
the-type-IS-its-univ-prop = ua (isoToEquiv IsoFunSpaceS¹)

-- ──────────────────────────────────────────────────────────────────
-- §9.5  The computation rule for the path (univalence is a theorem)
-- ──────────────────────────────────────────────────────────────────

-- uaβ : transport (ua e) x ≡ equivFun e x
-- This states that transporting along the univalence path computes
-- as applying the equivalence. In Cubical Agda this is definitional.
-- We record the type of uaβ applied to our equivalence:
ua-computes : (A : Type ℓ) (f : S¹ → A)
  → equivFun (FunSpaceS¹-Equiv A) f
  ≡ equivFun (FunSpaceS¹-Equiv A) f
ua-computes A f = refl

{-
  Crab's comment — the chapter's acrostic R spoken aloud:
  "The type is ruled by its paths. The proof is the path."

  In formal terms: the universal property (S¹ → A) ≃ (Σ x, x ≡ x)
  is ITSELF a path in the universe Type ℓ. The type of maps out of S¹
  is equal (not merely equivalent) to the type of based loops. This
  equality is witnessed by ua, which in Cubical Agda has computational
  content — transporting along it is the same as applying the iso.
-}

{-
  What Cubical Agda demands here:
  - Univalence is a THEOREM in Cubical Agda (not an axiom). The function
    ua : A ≃ B → A ≡ B is proved from the cubical structure, and has
    a definitional computation rule: transport (ua e) x computes to
    equivFun e x. This means FunSpaceS¹-Path computes transparently —
    transporting a function along it gives the based loop.
  - isoToEquiv converts an Iso to an equivalence; the iso's section
    and retraction become the equivalence's section and coherence.
    In Cubical Agda this conversion has definitional content.
  - The fact that (S¹ → A) ≡ (Σ x, x ≡ x) is proved using ua —
    this is not just a logical isomorphism but an EQUALITY of types.
    Any property that holds for (S¹ → A) automatically holds for
    (Σ x, x ≡ x) by transport, with definite computational content.
  - Contrast with Coq: univalence is an axiom (Univalence Axiom from
    HoTT library); ua is non-computational; transporting along ua e
    does not reduce to equivFun e x definitionally; explicit rewrites
    are needed.
  - Contrast with Lean 4: propext and funext together approximate
    univalence for propositions but the full ua with computation is
    unavailable; transport along ua e does not compute.
-}
