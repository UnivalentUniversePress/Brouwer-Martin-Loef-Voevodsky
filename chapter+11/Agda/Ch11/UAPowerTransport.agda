{-# OPTIONS --cubical --safe #-}

{-
  Challenge 8: UA Power Transport
  ==================================
  "transport^U(ua(e), P) = P ∘ e⁻¹ — that transport in the universe along ua
   carries predicates by precomposition with the inverse equivalence; this is
   the master computation rule."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the combination of uaβ and ~uaβ (transport along sym(ua e)
  = invEq e) to establish the master computation rule. This is the single equation
  from which all invariance consequences flow: transport a predicate P : B → Type
  back along ua(e) to get a predicate on A, and it equals P ∘ invEq e.
-}

module Ch11.UAPowerTransport where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv; invEquiv; equivEq)
open import BMV.Foundations.Univalence
  using (ua; uaβ; ~uaβ)
open import BMV.Foundations.Transport
  using (substEquiv)

private
  variable
    ℓ ℓ' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §8.1  The master computation rule: forward direction
-- ──────────────────────────────────────────────────────────────────────────

-- transport along ua(e): transport (ua e) x = equivFun e x
-- This is uaβ (already in BMV.Foundations.Univalence):

ua-transport-fwd : {A B : Type ℓ} (e : A ≃ B) (x : A)
                 → transport (ua e) x ≡ equivFun e x
ua-transport-fwd e x = uaβ e x

-- ──────────────────────────────────────────────────────────────────────────
-- §8.2  The master computation rule: backward direction
-- ──────────────────────────────────────────────────────────────────────────

-- transport along sym(ua(e)): transport (sym (ua e)) x = invEq e x
-- This is ~uaβ (already in BMV.Foundations.Univalence):

ua-transport-bwd : {A B : Type ℓ} (e : A ≃ B) (x : B)
                 → transport (sym (ua e)) x ≡ invEq e x
ua-transport-bwd e x = ~uaβ e x

-- ──────────────────────────────────────────────────────────────────────────
-- §8.3  Transport of predicates in the universe
-- ──────────────────────────────────────────────────────────────────────────

-- transport^U(ua(e), P) = P ∘ invEq e
-- Formally: subst (λ X → X → Type ℓ') (sym (ua e)) P a = P (invEq e a)
--
-- Wait — let us be careful. The predicate P : B → Type ℓ' is being transported
-- along sym(ua e) : B ≡ A. At i=i0 we have B, at i=i1 we have A.
-- Transport in function type: the argument is transported in the DOMAIN
-- along the reverse path.
-- So: subst (λ X → X → Type ℓ') (sym (ua e)) P
--   : A → Type ℓ'
--   = λ a → P (transport (sym (sym (ua e))) a)
--   = λ a → P (transport (ua e) a)
--   = λ a → P (equivFun e a)         [by uaβ]
--
-- The master rule: the transported predicate evaluates to P(e(a)).

master-pred-transport : {A B : Type ℓ} (e : A ≃ B) (P : B → Type ℓ') (a : A)
                      → subst (λ X → X → Type ℓ') (sym (ua e)) P a
                      ≡ P (equivFun e a)
master-pred-transport e P a = cong P (uaβ e a)

-- The "other" direction: subst (λ X → X → Type) (ua e) P a = P (invEq e a)
-- where P : A → Type ℓ' and a : B.

master-pred-transport-fwd : {A B : Type ℓ} (e : A ≃ B) (P : A → Type ℓ') (b : B)
                           → subst (λ X → X → Type ℓ') (ua e) P b
                           ≡ P (invEq e b)
master-pred-transport-fwd e P b = cong P (~uaβ e b)

-- ──────────────────────────────────────────────────────────────────────────
-- §8.4  The master equation at the universe level
-- ──────────────────────────────────────────────────────────────────────────

-- In full generality: transporting a type family F : B → Type ℓ' along
-- a path p : A ≡ B in the universe gives a family (subst F p⁻¹ _) on A.
-- When p = ua e for e : A ≃ B, this computes as F ∘ e.

-- We state the combined master rule as a function:
master-rule : {A B : Type ℓ} (e : A ≃ B) (F : Type ℓ → Type ℓ')
            → F A ≃ F B
master-rule e F = substEquiv F (ua e)

-- The function transporting a fiber: given x in F(A), produce x' in F(B).
master-rule-fun : {A B : Type ℓ} (e : A ≃ B) (F : Type ℓ → Type ℓ')
                → F A → F B
master-rule-fun e F = equivFun (master-rule e F)

-- The backward map: given y in F(B), produce y' in F(A).
master-rule-bwd : {A B : Type ℓ} (e : A ≃ B) (F : Type ℓ → Type ℓ')
                → F B → F A
master-rule-bwd e F = invEq (master-rule e F)

-- ──────────────────────────────────────────────────────────────────────────
-- §8.5  All consequences are instances of the master rule
-- ──────────────────────────────────────────────────────────────────────────

-- Transport (Challenge 1): F = P ∘ e, special case of master rule.
-- FunctionExt (Challenge 2): F = (A →_), master rule gives pre-composition.
-- PropExt (Challenge 3): F restricted to propositions.
-- SubtypeEquality (Challenge 4): F = Σ A ∘ (predicate).
-- SIPPointed (Challenge 5): F = PointedStr, master rule + ua∙.
-- SIPGroups (Challenge 6): F = GroupStr, master rule + GroupPath.
-- InvarianceUnderEquiv (Challenge 7): the general statement of master rule.
-- UAPowerTransport (this file): the master rule stated explicitly.

-- Summary theorem: all of the above are instances of:
-- ∀ (F : Type ℓ → Type ℓ') (e : A ≃ B), F A ≃ F B
-- This is master-rule above. The "power of univalence" in one equation.

{-
  What Cubical Agda demands here:
  - uaβ: transport (ua e) x ≡ equivFun e x — the forward computation rule.
  - ~uaβ: transport (sym (ua e)) x ≡ invEq e x — the backward computation rule.
    Both are proved in BMV.Foundations.Univalence via the Glue type.
  - The master-pred-transport rule (transport of predicates) follows from uaβ
    by a single cong P application. The key: function transport acts on the
    domain argument, and that domain transport is exactly uaβ.
  - substEquiv: the packaged equivalence version of transport.
    substEquiv F (ua e) : F A ≃ F B for any type-former F.
  - In Cubical Agda, ALL of these computation rules hold propositionally via
    uaβ/~uaβ. At the definitional level, the Glue reduction fires automatically.
    The propositional versions are needed for explicit proofs.
  - Contrast with Coq: uaβ is propositional but the transport does NOT
    reduce definitionally; every computation requires an explicit rewrite step;
    this is the "bookkeeping" that univalent foundations eliminates.
  - Contrast with Lean 4: uaβ holds for the Prop-level Eq, but Type-level
    transport does not have the univalence computation rule; the master equation
    cannot be stated because ua is not available for Type.
-}
