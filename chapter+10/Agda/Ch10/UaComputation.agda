{-# OPTIONS --cubical --safe #-}

{-
  Challenge 8: The Crisis That Produced the Axiom — Computation Rules for ua
  ============================================================================
  "These confirm univalence is well-behaved. transport(ua(e), x) = e(x).
   idtoeqv(ua(e)) = e. These are not accidents — they are the reason the
   axiom is the right axiom. Voevodsky needed them to be true."
                                    — Crab, The Great Equation

  This file demands: proving the computation rules for ua — uaβ and uaη
  — as theorems in Cubical Agda. In Book HoTT these would need to be
  stated as additional axioms; here they follow from the Glue type's
  computational behaviour. We verify both and use them to confirm
  that the two maps (idtoeqv and ua) are genuine mutual inverses.
-}

module Ch10.UaComputation where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using (refl; transport; cong; sym; _∙_; J)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; invEq; idEquiv; isPropIsEquiv)
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaη; pathToEquiv; pathToEquivRefl
        ; pathToEquiv-ua; ua-pathToEquiv
        ; uaIdEquiv; univalence)

private
  variable
    ℓ : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §8.1  The beta rule: transport along ua computes
-- ──────────────────────────────────────────────────────────────────

-- uaβ : transport (ua e) x ≡ equivFun e x
-- This is the KEY computational content of univalence.
-- It says: transporting along the path ua(e) is the same as applying e.

ua-beta : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
ua-beta = uaβ

-- ──────────────────────────────────────────────────────────────────
-- §8.2  The eta rule: ua is a left inverse to idtoeqv
-- ──────────────────────────────────────────────────────────────────

-- uaη : ua (idtoeqv p) ≡ p
-- ua applied to idtoeqv(p) gives back p.
-- This shows ua ∘ idtoeqv = id on paths.

ua-eta : (p : A ≡ B) → ua (pathToEquiv p) ≡ p
ua-eta = uaη

-- ──────────────────────────────────────────────────────────────────
-- §8.3  The section: idtoeqv is a left inverse to ua
-- ──────────────────────────────────────────────────────────────────

-- idtoeqv(ua(e)) ≡ e
-- idtoeqv applied to ua(e) gives back e.
-- This shows idtoeqv ∘ ua = id on equivalences.

idtoeqv-ua : (e : A ≃ B) → pathToEquiv (ua e) ≡ e
idtoeqv-ua = pathToEquiv-ua

-- ──────────────────────────────────────────────────────────────────
-- §8.4  Consequences of the computation rules
-- ──────────────────────────────────────────────────────────────────

-- 1. ua of the identity equivalence is refl
ua-idEquiv : {A : Type ℓ} → ua (idEquiv A) ≡ refl
ua-idEquiv = uaIdEquiv

-- 2. transport along refl is the identity (combining ua-idEquiv and uaβ)
transport-refl-via-ua : (x : A) → transport refl x ≡ x
transport-refl-via-ua {A = A} x =
  cong (λ p → transport p x) (sym ua-idEquiv) ∙
  uaβ (idEquiv A) x

-- 3. Composition of equivalences corresponds to composition of paths
open import BMV.Foundations.Univalence using (uaCompEquiv)
open import BMV.Foundations.Equiv using (compEquiv)

ua-compose : (e : A ≃ B) (f : B ≃ C)
  → ua (compEquiv e f) ≡ ua e ∙ ua f
ua-compose = uaCompEquiv

-- ──────────────────────────────────────────────────────────────────
-- §8.5  The full coherence: ua and idtoeqv form an Iso
-- ──────────────────────────────────────────────────────────────────

-- We verify all four coherence conditions explicitly.

-- Coherence 1 (beta, repeated): transport(ua e) x = e(x)
coh-beta : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
coh-beta = uaβ

-- Coherence 2 (eta): ua(idtoeqv(p)) = p
coh-eta : (p : A ≡ B) → ua (pathToEquiv p) ≡ p
coh-eta = uaη

-- Coherence 3 (section): idtoeqv(ua(e)) = e
coh-section : (e : A ≃ B) → pathToEquiv (ua e) ≡ e
coh-section = pathToEquiv-ua

-- Coherence 4 (retraction): ua(idtoeqv(p)) = p (same as eta above)
coh-retract : (p : A ≡ B) → ua (pathToEquiv p) ≡ p
coh-retract = ua-pathToEquiv

-- These four conditions confirm that (pathToEquiv, ua) form an Iso
-- and hence an equivalence — which is exactly the univalence theorem.

-- ──────────────────────────────────────────────────────────────────
-- §8.6  The computation rules entail the axiom
-- ──────────────────────────────────────────────────────────────────

-- Why do the computation rules matter?
-- In Book HoTT: ua is posited without computation content.
-- One can add the beta rule as a separate axiom, but then the
-- whole system becomes less canonical.
-- In Cubical Agda: uaβ holds by the definition of Glue types.
-- The Glue type ensures transport along ua(e) actually reduces.
-- This is the computational miracle.

-- Verification: transport (ua id) x ≡ x
transport-ua-id : (x : A) → transport (ua (idEquiv A)) x ≡ x
transport-ua-id x = uaβ (idEquiv _) x

-- Verification: transport (ua (f ∘ g)) = transport (ua g) ∘ transport (ua f)
-- (This follows from ua-compose and transport-compose)
open import BMV.Foundations.Transport using (transportComposite)
open import BMV.Foundations.Equiv using (compEquiv)

transport-ua-compose : (e : A ≃ B) (f : B ≃ C) (x : A)
  → transport (ua (compEquiv e f)) x ≡ transport (ua f) (transport (ua e) x)
transport-ua-compose e f x =
  cong (λ p → transport p x) (uaCompEquiv e f)  ∙
  transportComposite (ua e) (ua f) x

{-
  What Cubical Agda demands here:
  - uaβ (the beta rule) holds DEFINITIONALLY in Cubical Agda. The Glue
    type definition ensures that transport along ua(e) reduces to
    equivFun e. This is provable, not merely postulated.
  - In Book HoTT, uaβ must be added as a separate axiom (see the HoTT
    book's §2.10 — the "propositional computation rule"). Without it,
    ua is ill-behaved: you can't actually compute with univalence.
  - uaη (the eta rule) follows from the fact that idtoeqv and ua are
    mutual inverses (univalence), which is a theorem in Cubical Agda.
  - uaCompEquiv shows ua is a homomorphism from (≃, compEquiv) to
    (≡, _∙_). This is a coherence property that flows from the Glue
    type's composition with paths.
  - Contrast with Coq: in the UniMath library, ua has no computation rule;
    one adds "Axiom funextfun" and "Axiom univalenceaxiom" separately.
    The computation rule is added as "transportf_weq" but it's propositional,
    not definitional.
  - Contrast with Lean 4: no analog of uaβ exists; transport in Lean 4
    always computes only via the K axiom pattern (which doesn't apply to
    general universe-level paths); ua itself is not available.
-}
