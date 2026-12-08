{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: Invariance Under Equivalence
  ==========================================
  "If you can state what it means for a mathematical structure to exist on a
   type A — and if that statement uses only the operations of type theory —
   then any equivalent type B has the same structures. Not just isomorphic
   structures. The same structures, transported across the equivalence."
                                           — Tortoise, The Mathematician's Dream

  This file demands: substEquiv from BMV.Foundations.Transport, which
  converts a path a ≡ b into an equivalence P a ≃ P b for any type family P.
  Combined with ua, this gives the invariance principle: A ≃ B implies F(A) ≃ F(B)
  for any type-former F. The master computation rule transport^U(ua e, P) = P ∘ e⁻¹
  is the underlying equation.
-}

module Ch11.InvarianceUnderEquiv where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; invEq; idEquiv; isEquiv
        ; invEquiv; compEquiv; equivEq)
open import BMV.Foundations.Univalence
  using (ua; uaβ; ~uaβ)
open import BMV.Foundations.Transport
  using (substEquiv)
open import BMV.Data.Sigma.Base
  using (_×_)
open import BMV.Algebra.Group.Base
  using (Group; GroupStr)

private
  variable
    ℓ ℓ' ℓ'' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §7.1  The invariance principle: statement
-- ──────────────────────────────────────────────────────────────────────────

-- For any type-former F : Type ℓ → Type ℓ' and any equivalence e : A ≃ B,
-- F(A) ≃ F(B).
--
-- Proof: the path ua(e) : A ≡ B, combined with substEquiv F (ua e), gives
-- an equivalence F(A) ≃ F(B).

invariance : {A B : Type ℓ} (F : Type ℓ → Type ℓ') → A ≃ B → F A ≃ F B
invariance F e = substEquiv F (ua e)

-- ──────────────────────────────────────────────────────────────────────────
-- §7.2  The master computation rule
-- ──────────────────────────────────────────────────────────────────────────

-- The master equation: transport^U(ua e, P) at a : A equals P(e(a)).
-- For the identity functor F = id, invariance id e should be e itself
-- (up to propositional equality).

-- substEquiv id (ua e) as an equivalence has underlying function transport(ua e).
-- By uaβ, transport(ua e) x = equivFun e x for all x.
-- Therefore substEquiv id (ua e) ≡ e (by equivEq + funExt + uaβ).

invariance-id-is-e : {A B : Type ℓ} (e : A ≃ B)
                   → substEquiv (λ X → X) (ua e) ≡ e
invariance-id-is-e e = equivEq (funExt (λ x → uaβ e x))

-- ──────────────────────────────────────────────────────────────────────────
-- §7.3  Concrete examples of invariance
-- ──────────────────────────────────────────────────────────────────────────

-- Example 1: F(A) = A → C (function space, source varies)
-- If A ≃ B, then (A → C) ≃ (B → C).
invariance-fun-source : {A B : Type ℓ} (C : Type ℓ') → A ≃ B → (A → C) ≃ (B → C)
invariance-fun-source C e = invariance (λ X → X → C) e

-- Example 2: F(A) = C → A (function space, target varies)
-- If A ≃ B, then (C → A) ≃ (C → B).
invariance-fun-target : {A B : Type ℓ} (C : Type ℓ') → A ≃ B → (C → A) ≃ (C → B)
invariance-fun-target C e = invariance (λ X → C → X) e

-- Example 3: F(A) = A × A (pairs)
-- If A ≃ B, then (A × A) ≃ (B × B).
invariance-product : {A B : Type ℓ} → A ≃ B → (A × A) ≃ (B × B)
invariance-product e = invariance (λ X → X × X) e

-- ──────────────────────────────────────────────────────────────────────────
-- §7.4  Invariance for group structures
-- ──────────────────────────────────────────────────────────────────────────

-- F(A) = GroupStr(A): the type of group structures on A.
-- If A ≃ B, then GroupStr A ≃ GroupStr B.
-- This is the foundation of the SIP for groups from the previous challenge.

invariance-GroupStr : {A B : Type ℓ} → A ≃ B → GroupStr A ≃ GroupStr B
invariance-GroupStr e = invariance GroupStr e

-- ──────────────────────────────────────────────────────────────────────────
-- §7.5  The "isEquivariant" predicate: types invariant under equivalence
-- ──────────────────────────────────────────────────────────────────────────

-- A type-former F is equivariant if equivalent inputs give equivalent outputs.
-- Every F : Type ℓ → Type ℓ' is equivariant (by invariance above).

isEquivariant : (F : Type ℓ → Type ℓ') → Type (ℓ-max (ℓ-suc ℓ) ℓ')
isEquivariant {ℓ} F = {A B : Type ℓ} → A ≃ B → F A ≃ F B

-- Every type-former is equivariant:
every-F-is-equivariant : (F : Type ℓ → Type ℓ') → isEquivariant F
every-F-is-equivariant F = invariance F

{-
  What Cubical Agda demands here:
  - substEquiv : (P : A → Type ℓ') → a ≡ b → P a ≃ P b
    This converts a PATH (a ≡ b) into an EQUIVALENCE (P a ≃ P b).
    The key step: ua(e) is a path in Type, and substEquiv applied to
    any type-former F gives an equivalence F(A) ≃ F(B).
  - ua : (A ≃ B) → (A ≡ B) — univalence as a theorem in Cubical Agda.
    The composition substEquiv F ∘ ua converts equivalences to equivalences
    through the path. This is the "one payment" mechanism.
  - equivEq : (equivFun e₁ ≡ equivFun e₂) → e₁ ≡ e₂
    Equivalences are equal iff their underlying functions are equal.
    This is used to prove invariance-id-is-e via funExt + uaβ.
  - The fact that invariance works for ANY type-former F is a theorem,
    not a principle that needs checking case-by-case. Every F is equivariant.
  - Contrast with Coq: invariance can be proved for specific F but requires
    explicit case analysis and the univalence axiom; there is no single
    theorem that covers all type-formers uniformly.
  - Contrast with Lean 4: invariance holds for type-formers in Lean 4's type
    theory, but only at the Prop level (proof-irrelevant); for data-carrying
    types, Lean 4 does not have a uniform invariance theorem without explicit
    funext/propext axioms per case.
-}
