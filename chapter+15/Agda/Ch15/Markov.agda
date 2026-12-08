{-
  Challenge 5 (Round 8): The Markov Principle
  ============================================
  "MP is constructively admissible — any model of constructive mathematics can
   be extended to include it — but it is not provable from the base rules.
   It lives on the line."
   — Tortoise, Round 8

  This file demands: honest acknowledgment that the Markov principle cannot be
  proved from Cubical Agda's base rules. We POSTULATE it and mark it explicitly.
  This file therefore drops --safe (postulates violate --safe).
  It is NOT imported by the top-level literate narrative.

  NOTE: --safe is deliberately omitted. This file demonstrates the grey line:
  a principle that is constructively admissible but not constructively provable.
-}
{-# OPTIONS --cubical #-}
module Ch15.Markov where

open import BMV.Foundations.Prelude
open import BMV.Data.Nat using (ℕ; zero; suc)
open import BMV.Data.Bool.Base using (Bool; true; false)
open import BMV.Data.Empty renaming (rec to ⊥-rec)
open import BMV.Data.Sum using (_⊎_; inl; inr)

open import Ch15.LEM using (LEM-Type; lem→dne)

-- ─── The Markov Principle ─────────────────────────────────────────────────────
-- MP: if P is decidable and ¬¬(∃n, P n = true), then ∃n, P n = true.
-- Equivalently: for decidable P, the double negation of ∃ collapses.

MP-Type : Type
MP-Type = (P : ℕ → Bool)
  → ((Σ ℕ (λ n → P n ≡ true) → ⊥) → ⊥)
  → Σ ℕ (λ n → P n ≡ true)

-- ─── MP follows from LEM (classical proof) ────────────────────────────────────
-- This is easy: LEM gives DNE, and DNE gives MP for any predicate.

lem→mp : LEM-Type → MP-Type
lem→mp lem P h = lem→dne lem (Σ ℕ (λ n → P n ≡ true)) h

-- ─── The Markov Principle as a postulate ──────────────────────────────────────
-- MP is constructively ADMISSIBLE (consistent to add) but not PROVABLE.
-- We postulate it here, explicitly marking it as non-constructive.
-- Brouwer's ghost pauses. The chalk rests on the grey line.

postulate
  markov : MP-Type

{- NOTE: markov cannot be proved from:
   - The cubical interval I (which gives funext and ua)
   - The usual type formers (Π, Σ, +, ⊥, ℕ)
   - Univalence (ua and uaβ)
   It requires either LEM or a separate constructive postulate.
   The grey line: it is not in the left column (LEM is stronger),
   nor provably in the right column (constructive base).
-}

-- ─── What MP gives us ─────────────────────────────────────────────────────────
-- With markov, we can extract witnesses from decidable double-negated existence.

module WithMarkov where

  -- MP applied: given ¬¬(∃n, P n = true), extract the witness.
  -- This is the ONLY thing markov gives us — direct extraction.
  extract : (P : ℕ → Bool)
    → ((Σ ℕ (λ n → P n ≡ true) → ⊥) → ⊥)
    → Σ ℕ (λ n → P n ≡ true)
  extract P h = markov P h

  -- MP as a search principle: if it's not the case that no n satisfies P,
  -- the search succeeds (given P is a Bool predicate).


-- ─── Position of MP in the spectrum ──────────────────────────────────────────
-- lem→mp : LEM-Type → MP-Type   (MP follows from the stronger LEM)
-- No arrow MP-Type → LEM-Type   (MP is genuinely weaker than LEM)
-- This is the grey chalk line: stronger than constructive, weaker than classical.

{-
  What Cubical Agda demands here:
  - This file uses `postulate` without --safe. This is the honest approach:
    the Markov principle cannot be proved from Cubical Agda's primitive rules,
    so it must be postulated if we want to use it.
  - The type MP-Type is fully expressible in constructive Cubical Agda — the
    issue is not type formation but proof construction.
  - lem→mp shows that MP follows from LEM — so MP is in the "classical" room
    at a minimum. But MP is strictly weaker than LEM.
  - The `markov` postulate is the grey line made formal: chalk that belongs
    partly in each column, provably belonging to neither alone.
  - This file is NOT imported by the top-level literate narrative (BrouwersVindication)
    because doing so would make the entire development non-safe.
  - Contrast with Coq: MP is studied as a separate axiom in classical Coq,
    also postulated when needed. The story is the same: admissible but not provable.
  - Contrast with Lean 4: MP is not in Mathlib and is outside the standard
    framework; it plays the same intermediate role.
-}
