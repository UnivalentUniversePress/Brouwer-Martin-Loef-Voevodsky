{-
  Challenge 2 (Rounds 2 + 6): Double Negation Elimination and the DNE Translation
  =================================================================================
  "They prove the same proposition... but they are not the same proof."
  "Does it compute?" Nobody answers yet.
  — Achilles and Tortoise, Round 2

  This file demands: the explicit separation of ¬¬A (a constructively
  meaningful type) from A (which requires LEM or DNE to obtain). The
  double negation monad is fully constructive; its collapse is not.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.DNE where

open import BMV.Foundations.Prelude
open import BMV.Data.Empty renaming (rec to ⊥-rec)
open import BMV.Data.Sum using (_⊎_; inl; inr)
open import BMV.Data.Nat using (ℕ)

open import Ch15.LEM using (LEM-Type; DNE-Type; lem→dne)

-- ─── Double negation types ────────────────────────────────────────────────────
-- ¬¬ A is fully constructive — it is just a function type.

¬_ : Type → Type
¬ A = A → ⊥

¬¬_ : Type → Type
¬¬ A = ¬ (¬ A)

-- ─── Constructive facts about double negation ─────────────────────────────────

-- Double negation introduction: ALWAYS available without LEM.
¬¬-intro : {A : Type} → A → ¬¬ A
¬¬-intro a ¬a = ¬a a

-- The double negation monad map: from A → B we get ¬¬A → ¬¬B.
¬¬-map : {A B : Type} → (A → B) → ¬¬ A → ¬¬ B
¬¬-map f h ¬b = h (λ a → ¬b (f a))

-- The double negation monadic bind: (A → ¬¬B) → ¬¬A → ¬¬B.
¬¬-bind : {A B : Type} → (A → ¬¬ B) → ¬¬ A → ¬¬ B
¬¬-bind f h ¬b = h (λ a → f a ¬b)

-- Triple negation collapses to single negation — constructively!
-- Proof: given h : ¬¬¬A and a : A, we need ⊥.
-- We have ¬¬-intro a : ¬¬A, apply h to get ⊥.
¬¬¬-to-¬ : {A : Type} → ¬¬ (¬ A) → ¬ A
¬¬¬-to-¬ h a = h (¬¬-intro a)

-- ─── The DNE translation (Round 6) ────────────────────────────────────────────
-- Every classical theorem has a constructive analogue via A ↦ ¬¬A.
-- The translation of a type A is ¬¬A.
-- Key property: ¬¬(A → B) → ¬¬A → ¬¬B (the translated implication).

dn-app : {A B : Type} → ¬¬ (A → B) → ¬¬ A → ¬¬ B
dn-app hf ha ¬b = ha (λ a → hf (λ f → ¬b (f a)))

-- The translation preserves conjunctions:
-- ¬¬(A × B) ← ¬¬A × ¬¬B (this direction is always constructive).
dn-pair-intro : {A B : Type} → ¬¬ A → ¬¬ B → ¬¬ (Σ A (λ _ → B))
dn-pair-intro ha hb ¬ab = ha (λ a → hb (λ b → ¬ab (a , b)))

-- ─── DNE failure without LEM ──────────────────────────────────────────────────
-- We CANNOT prove DNE-Type constructively. The closest we can do is note that
-- for decidable types the elimination holds (see DecEq.agda).
-- Here we show: assuming DNE gives us LEM.
-- Note: DNE is used at the *different* type A ⊎ ¬A, not at A itself.
-- Stability of A alone (¬¬A → A) does not decide A: every ¬B is stable.

dne→lem : DNE-Type → LEM-Type
dne→lem dne A = dne (A ⊎ (A → ⊥)) h
  where
    h : ¬¬ (A ⊎ (A → ⊥))
    h f = f (inr (λ a → f (inl a)))

-- ─── Classical DNE from LEM ───────────────────────────────────────────────────

module ClassicalDNE (lem : LEM-Type) where

  dne : DNE-Type
  dne = lem→dne lem

  -- Classical example: double-negation of existence does not witness.
  -- Constructive: ¬¬(Σ ℕ P) — we have a proof by contradiction.
  -- Classical: from ¬¬(Σ ℕ P) we "get" the witness. But what IS the witness?
  -- The classical proof does not exhibit n; it argues impossibility of absence.

  -- The key difference: ¬¬(Σ n, P n) and Σ n, ¬¬(P n) are classically equiv
  -- but constructively only one direction holds:
  strong-to-weak : {P : ℕ → Type}
    → Σ ℕ (λ n → ¬¬ (P n))
    → ¬¬ (Σ ℕ P)
  strong-to-weak (n , h) ¬s = h (λ pn → ¬s (n , pn))

  -- The reverse (¬¬Σ → Σ) requires DNE on the full existential.
  -- With classical DNE we get the Σ directly:
  dn-elim-sigma : {P : ℕ → Type}
    → ¬¬ (Σ ℕ P)
    → Σ ℕ P
  dn-elim-sigma {P} h = dne (Σ ℕ P) h

{-
  What Cubical Agda demands here:
  - ¬¬A is defined purely as a function type (A → ⊥) → ⊥; this is fully
    constructive and does not require any interval machinery.
  - The type checker enforces that ¬¬A → A cannot be proved without LEM:
    any attempted proof would need to produce an element of A from thin air.
  - The monad structure on ¬¬ (bind, map) shows that the double negation
    monad is a genuine constructive object — it is the continuation monad
    restricted to ⊥.
  - dne→lem demonstrates that DNE and LEM are EQUIVALENT as types — using
    the continuation trick to produce a choice without a witness.
  - Contrast with Coq: in Coq + HoTT library, ¬¬A is a Prop and
    proof-irrelevance means the monad structure is trivial; the distinction
    between ¬¬A and A is logically present but computationally invisible.
  - Contrast with Lean 4: ¬¬A → A is provable from Classical.em, making the
    constructive/classical boundary invisible unless you avoid importing Mathlib.
-}
