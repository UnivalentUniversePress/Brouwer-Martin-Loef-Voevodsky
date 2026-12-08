{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: What Transport Carries
  =====================================
  "Transport is what equality in the universe actually means.
   If A ≡ B, everything true of A is true of B — carried across
   by transport. The path p : A ≡ B is not just a witness;
   it is the vehicle."
                                    — Tortoise, The Great Equation

  This file demands: that transport along a path in the universe (a path
  p : A ≡ B) be shown to be functorial — preserving composition and
  reflexivity — and that the computation rule uaβ be demonstrated:
  transport (ua e) x ≡ equivFun e x. This is the key computational
  content of univalence in Cubical Agda.
-}

module Ch10.Transport where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using ( refl; transport; subst; cong; sym; _∙_
        ; J; JRefl; transportRefl; funExt)
open import BMV.Foundations.Transport
  using (transportComposite; substComposite)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv; pathToEquiv-ua; isEquivTransport)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §2.1  Transport: moving along a path in the universe
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "If p : A ≡ B, then transport p : A → B.
--            It carries elements from A to B."

-- transport is built into BMV.Foundations.Prelude.
-- We record its basic properties:

-- (i) transport refl x = x (definitionally in Cubical Agda)
transport-refl : (x : A) → transport refl x ≡ x
transport-refl = transportRefl

-- (ii) transport is functorial: transport (p ∙ q) = transport q ∘ transport p
transport-compose : (p : A ≡ B) (q : B ≡ C) (x : A)
  → transport (p ∙ q) x ≡ transport q (transport p x)
transport-compose = transportComposite

-- (iii) transport along any path is an equivalence
transport-is-equiv : (p : A ≡ B) → isEquiv (transport p)
transport-is-equiv = isEquivTransport

-- ──────────────────────────────────────────────────────────────────
-- §2.2  Transport in a type family
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "Transport is not just for the base type.
--            Given B : A → Type and p : x ≡ y, we can transport
--            an element of B x to B y along p."

-- subst is transport in a type family
subst-refl : (B : A → Type ℓ') {x : A} (b : B x)
  → subst B refl b ≡ b
subst-refl B b = transportRefl b

-- Substitution is functorial
subst-compose : (B : A → Type ℓ') {x y z : A}
  (p : x ≡ y) (q : y ≡ z) (b : B x)
  → subst B (p ∙ q) b ≡ subst B q (subst B p b)
subst-compose = substComposite

-- ──────────────────────────────────────────────────────────────────
-- §2.3  The univalence computation rule: uaβ
-- ──────────────────────────────────────────────────────────────────

-- The critical theorem: when the path is ua(e), transport acts as e.
-- This is the COMPUTATIONAL CONTENT of univalence.

-- In Cubical Agda, uaβ holds by computation (definitionally in the
-- Glue type sense). This does NOT hold in Book HoTT or Coq+HoTT
-- where ua is a postulate with no computation rule.

ua-computation : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
ua-computation = uaβ

-- ──────────────────────────────────────────────────────────────────
-- §2.4  Transport demonstrates: equality in Universe ↔ coercion
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "So a path p : A ≡ B *is* a coercion function? Not just
--            'something from which we can extract' a coercion?"
-- Tortoise: "Yes. The path IS the transport. They are the same data."

-- In Cubical Agda, a path p : A ≡ B in the universe literally gives
-- transport p : A → B as the function along it.
-- This is the interval-based computation:

path-as-coercion : (p : A ≡ B) → A → B
path-as-coercion p = transport p

-- And the coercion is an equivalence:
path-gives-equiv : (p : A ≡ B) → A ≃ B
path-gives-equiv p = pathToEquiv p

-- Round-trip: pathToEquiv (ua e) ≡ e
-- This is the inverse direction of the univalence isomorphism.
equiv-round-trip : (e : A ≃ B) → pathToEquiv (ua e) ≡ e
equiv-round-trip = pathToEquiv-ua

-- ──────────────────────────────────────────────────────────────────
-- §2.5  Transfer of structure along equality
-- ──────────────────────────────────────────────────────────────────

-- The philosophical upshot: if two types are equal, ALL structure
-- transfers across. We illustrate with a type-valued predicate P.

-- If A ≡ B and x : P(A), then transport proves x : P(B)
transfer-property : (P : Type ℓ → Type ℓ') {A B : Type ℓ}
  → A ≡ B → P A → P B
transfer-property P p pA = subst P p pA

-- In particular, if A is a set and A ≡ B, then B is a set.
-- (We need the isSet predicate for this.)
open import BMV.Foundations.Prelude using (isSet)

transfer-isSet : {A B : Type ℓ} → A ≡ B → isSet A → isSet B
transfer-isSet p = subst isSet p

{-
  What Cubical Agda demands here:
  - The definitional computation rule for transport: in Cubical Agda,
    transport refl x reduces to x (modulo transportRefl, which shows
    this holds propositionally). The Glue type makes ua computation
    hold: transport (ua e) x ≡ equivFun e x by uaβ.
  - uaβ is proved, not postulated. In Book HoTT/Coq+HoTT, ua has no
    such computation rule; one can only prove transport behaviour
    using the axiom + coherence witnesses.
  - substComposite and transportComposite are in BMV.Foundations.Transport
    (not BMV.Foundations.Prelude); these are proved from the
    interval's structure.
  - Contrast with Coq: transport has the same type but the computation
    rule for ua-paths is absent; one must add a separate computation axiom
    (which is not always added).
  - Contrast with Lean 4: Eq.mpr and Eq.subst exist but operate in Prop;
    there is no universe-level transport with the univalence computation
    rule; the ua computation rule is completely absent.
-}
