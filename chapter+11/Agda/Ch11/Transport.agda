{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Transport
  ======================
  "Propositionally equal — a path, and the library proves it in one line.
   But here is the cubical difference: the left side *runs*. Transport along
   ua(e) is a program, and on any concrete input its value is the value of e x."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the uaβ computation rule. Even in Cubical Agda, uaβ is a
  *propositional* equality — proved (in essentially one line, a transport along
  a constant family, i.e. transportRefl), not a definitional reduction rule of
  the schema. The genuine cubical gain over Book HoTT is not definitional
  equality but the absence of stuck terms: transport along ua(e) is a program,
  and every closed instance evaluates to the value of e (canonicity). In
  axiomatic HoTT the same closed term is stuck on the postulated ua.
-}

module Ch11.Transport where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1; ~_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; transport; subst
        ; transportRefl; isProp; isSet; isContr
        ; _,_; Σ; funExt)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv; propBiimpl→Equiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §1.1  Subst / transport: the axiom's first consequence
-- ──────────────────────────────────────────────────────────────────────────

-- subst is the primitive mechanism: given P : A → Type, a proof p : a ≡ b,
-- and an element x : P a, produce an element of P b.
--
-- In Cubical Agda, transport and subst are the same operation expressed
-- at different levels of generality.

-- Record the type of subst explicitly (it lives in BMV.Foundations.Prelude)
subst-type : (P : A → Type ℓ') {a b : A} → a ≡ b → P a → P b
subst-type P p x = subst P p x

-- ──────────────────────────────────────────────────────────────────────────
-- §1.2  The ua-β computation rule: the critical fact
-- ──────────────────────────────────────────────────────────────────────────

-- When the path is produced by ua(e), transport computes as applying e.
-- Key theorem: transport along ua(e) gives equivFun e applied to x.
transport-ua-computes : {A B : Type ℓ} (e : A ≃ B) (x : A)
                      → transport (ua e) x ≡ equivFun e x
transport-ua-computes e x = uaβ e x

-- ──────────────────────────────────────────────────────────────────────────
-- §1.3  Transport carries all properties at once: the "keys still fit" lemma
-- ──────────────────────────────────────────────────────────────────────────

-- Given an equivalence e : A ≃ B and a property P : B → Type,
-- any element of P(e(a)) can be transported back along ua to give P at a.

-- If P holds of e(a), it holds of transport(ua e, a) — by uaβ.
keys-still-fit : {A B : Type ℓ} (e : A ≃ B) (P : B → Type ℓ') (a : A)
               → P (equivFun e a)
               → P (transport (ua e) a)
keys-still-fit e P a p = subst P (sym (uaβ e a)) p

-- Transport over ua(e) makes P at transport(ua e, a) equal to P at e(a).
keys-fit-iff : {A B : Type ℓ} (e : A ≃ B) (P : B → Type ℓ') (a : A)
             → P (transport (ua e) a) ≡ P (equivFun e a)
keys-fit-iff e P a = cong P (uaβ e a)

-- ──────────────────────────────────────────────────────────────────────────
-- §1.4  Transport along refl: the identity
-- ──────────────────────────────────────────────────────────────────────────

-- Transport along refl does nothing (propositionally).
transport-refl-effect : {A : Type ℓ} (x : A) → transport refl x ≡ x
transport-refl-effect x = transportRefl x

-- ──────────────────────────────────────────────────────────────────────────
-- §1.5  The master computation rule for predicates
-- ──────────────────────────────────────────────────────────────────────────

-- transport^U(ua(e), P) = P ∘ e
-- Concretely: if e : A ≃ B and P : B → Type ℓ', then for a : A,
--   subst (λ X → X → Type ℓ') (sym (ua e)) P a ≡ P (equivFun e a)
-- i.e., transporting the predicate P from B back to A along sym(ua e),
-- and evaluating at a, gives P(e(a)).
--
-- Proof strategy: by the definition of transport at function types,
-- (subst (λ X → X → Type) (sym p) P) a = P (transport p a).
-- Then transport (ua e) a ≡ equivFun e a by uaβ.

master-transport-rule : {A B : Type ℓ} (e : A ≃ B) (P : B → Type ℓ') (a : A)
                      → subst (λ X → X → Type ℓ') (sym (ua e)) P a
                      ≡ P (equivFun e a)
master-transport-rule e P a =
  -- subst (λ X → X → Type) (sym (ua e)) P a
  -- = P (transport (ua e) a)   [transport in function type, path reversed]
  -- ≡ P (equivFun e a)          [by uaβ]
  cong P (uaβ e a)

{-
  What Cubical Agda demands here:
  - The uaβ computation rule: transport (ua e) x ≡ equivFun e x.
    In Cubical Agda this is a PROPOSITIONAL equality — the library proves it
    in one line via transportRefl (transport along ua e unfolds to equivFun e x
    wrapped in transports along constant families). It is NOT definitional:
    refl does not prove it. What Cubical Agda adds is canonicity — closed
    instances of transport (ua e) x evaluate to actual values, with no stuck
    subterms, because ua is a defined term rather than an axiom.
  - subst is the primary transport mechanism: (P : A → Type) → a ≡ b → P a → P b.
    Unlike in Coq (where J provides this), in Cubical Agda transport is a
    primitive that computes on the interval.
  - The propositional equality transport(refl, x) = x (via transportRefl)
    ensures that transport "costs nothing" when the path is trivial — note
    that even this is propositional, not definitional, in Cubical Agda.
  - Contrast with Coq + HoTT: uaβ also holds propositionally there, but
    transport along the postulated path_universe e is STUCK on closed inputs —
    the axiom has no computational behaviour, so closed terms need not
    evaluate to values.
  - Contrast with Lean 4: Eq lives in Prop; transport is trivially equality
    (since all proofs of P a are equal to proofs of P b when a = b in Prop);
    no computational content; keys do not "carry" — they are simply reused.
-}
