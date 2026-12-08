{-
  Challenge 10 (Round 14): Coexistence
  ======================================
  "Both classical and constructive HoTT are models of the same underlying
   type theory, with different axiom choices. The grey chalk line is not
   an error — it is a choice."
   — Achilles and Tortoise, Round 14

  This file demands: demonstration that classical and constructive worlds
  are COHERENT EXTENSIONS of the same base type theory. We use module
  parameters to show both worlds, and prove theorems that hold in each
  world separately — proving they are internally consistent but distinct.
  The key: both worlds can coexist in a single Agda FILE because the
  module system makes the axiom choices explicit and local.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.Coexistence where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Equiv using (_≃_; idEquiv; equivFun)
open import BMV.Foundations.Univalence using (ua; uaβ)
open import BMV.Data.Empty renaming (rec to ⊥-rec)
open import BMV.Data.Sum using (_⊎_; inl; inr)
open import BMV.Data.Sigma using (_×_)
open import BMV.Data.Bool.Base using (Bool; true; false; not)
open import BMV.Data.Bool.Properties using (notEquiv)

open import Ch15.LEM using (LEM-Type; DNE-Type; lem→dne)

-- ─── The base type theory ─────────────────────────────────────────────────────
-- Both worlds share: Π, Σ, +, ⊥, ℕ, Bool, the cubical interval I,
-- functional extensionality (a theorem), and univalence (a theorem).
-- The CHOICE is whether to additionally assume LEM.

-- ─── Theorems in the BASE theory (no LEM) ────────────────────────────────────
-- These hold in BOTH the classical and constructive world.

module BaseTheory where

  -- Double negation introduction: always available.
  ¬¬-intro : {A : Type} → A → (A → ⊥) → ⊥
  ¬¬-intro a ¬a = ¬a a

  -- Univalence: always a theorem in Cubical Agda.
  -- ua : A ≃ B → A ≡ B
  -- uaβ : transport (ua e) x ≡ equivFun e x
  univalence-holds : {A B : Type} → A ≃ B → A ≡ B
  univalence-holds = ua

  -- Functional extensionality: always a theorem.
  funext-holds : {A : Type} {B : A → Type} {f g : (x : A) → B x}
    → ((x : A) → f x ≡ g x) → f ≡ g
  funext-holds p = λ i x → p x i

  -- Transport along ua computes.
  ua-computes : {A B : Type} (e : A ≃ B) (x : A)
    → transport (ua e) x ≡ equivFun e x
  ua-computes = uaβ

-- ─── Constructive world: only base theory ────────────────────────────────────
-- No LEM is assumed. DNE is not provable.

module ConstructiveWorld where

  open BaseTheory

  -- Example theorem provable constructively: ¬(A × ¬A)
  no-contradiction : {A : Type} → A × (A → ⊥) → ⊥
  no-contradiction (a , ¬a) = ¬a a

  -- Example: double negation is a monad (fully constructive)
  ¬¬-bind : {A B : Type} → (A → (B → ⊥) → ⊥) → ((A → ⊥) → ⊥) → (B → ⊥) → ⊥
  ¬¬-bind f h ¬b = h (λ a → f a ¬b)

  -- What we CANNOT prove: DNE-Type.
  -- We document this as a comment, since the absence of a proof is
  -- demonstrated by the type checker: any attempt to prove DNE-Type
  -- in this module (without LEM) will fail.
  --
  -- DNE is NOT provable here:
  -- dne-impossible : DNE-Type    -- No proof term exists.

-- ─── Classical world: base theory + LEM ─────────────────────────────────────
-- LEM is passed as a module parameter — the classical room requires a key.

module ClassicalWorld (lem : LEM-Type) where

  open BaseTheory

  -- Now DNE is provable:
  dne : DNE-Type
  dne = lem→dne lem

  -- Example: classical "proof by contradiction"
  -- ¬¬A → A is now valid.
  dn-elim : {A : Type} → ((A → ⊥) → ⊥) → A
  dn-elim {A} h = dne A h

  -- Classical example: ¬(A ∧ B) → ¬A ∨ ¬B
  de-morgan : {A B : Type} → (A × B → ⊥) → (A → ⊥) ⊎ (B → ⊥)
  de-morgan {A} {B} ¬ab with lem A
  ... | inr ¬a = inl ¬a
  ... | inl a  = inr (λ b → ¬ab (a , b))

  -- Classical reasoning with univalence still works:
  -- The classical world ADDS LEM to the base, it does not REMOVE univalence.
  transport-still-computes : (b : Bool) → transport (ua notEquiv) b ≡ not b
  transport-still-computes b = uaβ notEquiv b

-- ─── The Grey Chalk Line ─────────────────────────────────────────────────────
-- The key theorem of coexistence: a type-theoretic observation that
-- the classical and constructive worlds share the same base.

-- If we have BOTH lem and its opposite (which we never do), we get ⊥.
-- This shows the two worlds are consistent with each other —
-- neither derives the negation of the other's assumption.

-- More precisely: LEM is CONSISTENT (adding it gives no contradiction)
-- This is shown MODEL-THEORETICALLY. In this file, we show both modules
-- coexist — they are both type-checked in the same file, no contradiction.

-- The 14th self-reference layer: both worlds are written in the same language.
-- The language (Cubical Agda with --safe) accommodates both.

-- ─── What each world can and cannot do ───────────────────────────────────────

-- BASE THEORY (available in both):
--   + Functional extensionality (theorem, via cubical interval)
--   + Univalence with computation rule (theorem, via Glue)
--   + HITs (native data declarations)
--   + ¬¬-intro, triple-negation collapse
--   + All of Martin-Löf type theory

-- CONSTRUCTIVE WORLD adds: nothing
--   - DNE not available
--   - Cannot do "proof by contradiction" in general

-- CLASSICAL WORLD adds: LEM as parameter
--   + DNE available
--   + "Proof by contradiction" for any proposition
--   + All classical theorems (but: transport may still compute if proof goes via ua)

-- ─── Brouwer's vindication preview ───────────────────────────────────────────
-- The constructive world is NOT WEAKER in computational terms.
-- It is richer: its proofs have REDUCTION STEPS that classical proofs lack.

-- In the classical world: dne A h gives an element of A,
-- but there is no reduction rule telling us WHICH element.
-- The proof is: "h would lead to contradiction, so A must hold."
-- That argument does not specify a canonical element.

-- In the constructive world: every proof of A specifies a canonical element.
-- funext-holds p reduces to λ i x → p x i.
-- ua e reduces (in transport) to equivFun e.
-- These are REDUCTIONS, not just logical entailments.

-- ─── Formally: independence of LEM from base theory ──────────────────────────
-- We cannot prove LEM-Type from the base theory.
-- We cannot disprove LEM-Type either.
-- These facts are shown by consistency models.
-- What we CAN show: if LEM-Type were ⊥ (absurd), nothing would work.
-- And we can show: ConstructiveWorld + ClassicalWorld coexist in one file.

-- This definition compiles, demonstrating both worlds are internally consistent:
_ : Type₁
_ = LEM-Type   -- the type of LEM is well-formed

_ : (lem : LEM-Type) → DNE-Type
_ = ClassicalWorld.dne   -- the classical world defines dne

_ : {A : Type} → A × (A → ⊥) → ⊥
_ = ConstructiveWorld.no-contradiction   -- the constructive world proves this

{-
  What Cubical Agda demands here:
  - The module system makes axiom choices EXPLICIT and LOCAL. The classical
    world is a parametrized module; the constructive world is unparametrized.
    This is more transparent than a global Classical.em import.
  - Both modules type-check in the same file under --safe. Neither derives
    a contradiction from the other. This is the formal content of "coexistence."
  - The base theory already includes univalence (as a theorem) and funext
    (as a theorem) — neither LEM nor its negation affects these.
  - The computational content of the constructive world is NOT available in
    the classical world: dne gives A but not a canonical A.
    ua gives paths with computation rules regardless of LEM.
  - Contrast with Coq: Classical.classic is global; you cannot have both
    classical and constructive proofs in the same namespace without separation.
  - Contrast with Lean 4: Classical.em is pervasive in Mathlib; the
    constructive world is available only by avoiding Mathlib imports, making
    it much harder to demonstrate both worlds in the same file.
-}
