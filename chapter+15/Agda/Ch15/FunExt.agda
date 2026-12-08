{-
  Challenge 6 (Rounds 7 + 9): Functional Extensionality as a Theorem
  ====================================================================
  "If funext computes in Cubical Agda, what else computes that was an axiom before?"
  Tortoise: "Univalence." A silence.
  — Achilles and Tortoise, Round 9

  This file demands: the cubical interval to prove funExt. In Cubical Agda,
  `funExt p = λ i x → p x i` — this is not just logically valid but definitionally
  equal. The proof term has a concrete reduction. In Coq, funext is an axiom
  with no computation rule.

  Note: Round 7 ("Same Proof?") is covered here as a comment module — it
  concerns proof identity and h-levels, which are documented conceptually
  rather than as a standalone challenge.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.FunExt where

open import BMV.Foundations.Prelude
open import BMV.Core.Primitives using (I; i0; i1; PathP)

-- ─── Round 7 (conceptual bridge): Same proof? ─────────────────────────────────
-- Crab asks: are the classical and constructive proofs of the same proposition
-- "the same proof" in HoTT?
--
-- Answer: in HoTT, two proofs of the same proposition P are equal if and only if
-- P is a mere proposition (h-level -1). For higher-level types, proofs can differ.
--
-- Example: two functions f, g : ℕ → ℕ that agree pointwise. Are they equal?
-- The Mole says yes (same proposition). Brouwer's ghost says no — different
-- constructions. Both are right at different levels:
--   - As propositions (in Prop/hProp): proofs of (f = g) are all equal.
--   - As constructions: the specific PATH f ≡ g may matter (e.g., for transport).
-- This distinction is what funext is about.

-- ─── Functional extensionality — the statement ────────────────────────────────

funExt-statement : {A : Type} {B : A → Type} (f g : (x : A) → B x) → Type
funExt-statement f g = ((x : _) → f x ≡ g x) → f ≡ g

-- ─── Functional extensionality — the proof ────────────────────────────────────
-- In Cubical Agda, `funExt` from BMV.Foundations.Prelude is a THEOREM.
-- The proof is: `funExt p = λ i x → p x i`
-- This is the cubical interval at work: a path between functions is literally
-- a function from I to (A → B).

-- Re-proving it here to exhibit the term:
my-funExt : {A : Type} {B : A → Type} {f g : (x : A) → B x}
  → ((x : A) → f x ≡ g x)
  → f ≡ g
my-funExt p = λ i x → p x i

-- THE COMPUTATION: my-funExt p reduces to λ i x → p x i.
-- This means: transport along (my-funExt p) COMPUTES.
-- When Achilles "runs the reduction", he sees the term normalize immediately.

-- ─── The reduction check ──────────────────────────────────────────────────────
-- Applying funExt to refl gives refl definitionally.
-- Proof: funExt (λ x → refl) = λ i x → refl i = λ i x → {f x} = refl.

funExt-refl : {A : Type} {B : A → Type} (f : (x : A) → B x)
  → my-funExt (λ x → refl {x = f x}) ≡ refl
funExt-refl f = refl
-- This holds by definitional equality! No additional proof needed.
-- refl works here because λ i x → (λ _ → f x) i = λ i x → f x = refl.

-- ─── FunExt equivalence ───────────────────────────────────────────────────────
-- The inverse of funExt is happly (function application at a point).

happly : {A : Type} {B : A → Type} {f g : (x : A) → B x}
  → f ≡ g
  → (x : A) → f x ≡ g x
happly p x = λ i → p i x

-- Round-trip: happly (funExt p) = p
funExt-section : {A : Type} {B : A → Type} {f g : (x : A) → B x}
  → (p : (x : A) → f x ≡ g x)
  → happly (my-funExt p) ≡ p
funExt-section p = refl
-- Again: definitionally equal! happly (λ i x → p x i) x = λ i → (λ i x → p x i) i x = p x.

-- ─── Using the library funExt ─────────────────────────────────────────────────
-- The BMV.Foundations.Prelude funExt works for dependent paths:

library-funExt-demo : {A : Type} {B : A → Type} {f g : (x : A) → B x}
  → ((x : A) → f x ≡ g x) → f ≡ g
library-funExt-demo = funExt

-- ─── What the Mole cannot replicate ──────────────────────────────────────────
-- In classical/axiomatic systems, funext is an AXIOM.
-- An axiom has no reduction rule: transport along an axiomatic funext path
-- does not reduce to anything — it blocks computation.
-- The difference is not logical (both give f ≡ g) but COMPUTATIONAL.

-- In Cubical Agda:
--   transport (my-funExt p) f  ≡  f  (definitionally, when p = λ _ → refl)
-- In Coq with funext axiom:
--   transport (functional_extensionality p) f  -- STUCK; does not reduce.

{-
  What Cubical Agda demands here:
  - The cubical interval I with i0, i1 : I, allowing paths to be literally
    functions from I. The term `λ i x → p x i` has type `f ≡ g` by the
    definition of paths as I-indexed families.
  - This is NOT an axiom: funExt has a concrete normal form. When the type
    checker evaluates it, it gets `λ i x → p x i`.
  - The round-trip laws (funExt-section and funExt-refl) hold by `refl` —
    definitional equality, not propositional equality. This is uniquely Cubical.
  - Round 7 conceptual note: two proofs of `f ≡ g` are the same if `f ≡ g` is a
    mere proposition (if A → B is a set, paths between functions are props). For
    general function types, the specific path can carry information.
  - Contrast with Coq: `functional_extensionality` is an axiom in the Coq HoTT
    library. It has no computation rule. Transport along it blocks.
  - Contrast with Lean 4: `funext` is a tactic that produces a proof, but the
    proof term is not `λ i x → p x i`; it is a structural derivation without
    the interval. The computational content is absent.
-}
