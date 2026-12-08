{-
  Challenge 4 (Round 5): Decidable Equality
  ==========================================
  "So there's a spectrum inside the constructive world? Not everything without
   LEM is equally non-classical."
   — Achilles and Tortoise, Round 5

  This file demands: the `Discrete` type from BMV.Relation.Nullary.Base,
  Hedberg's theorem (Discrete → isSet) from the library, and the explicit
  demonstration that ℕ and Bool have decidable equality without any LEM postulate.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.DecEq where

open import BMV.Foundations.Prelude
open import BMV.Data.Empty renaming (rec to ⊥-rec)
open import BMV.Data.Sum using (_⊎_; inl; inr)
open import BMV.Data.Nat using (ℕ; zero; suc)
open import BMV.Data.Bool.Base using (Bool; true; false; _≟_)
open import BMV.Relation.Nullary.Base using (Discrete; Dec; yes; no)
open import BMV.Relation.Nullary.Base using (Separated)
open import BMV.Relation.Nullary.Properties
  using (Discrete→isSet; Discrete→Separated; Separated→isSet)
open import BMV.Data.Nat.Properties using (discreteℕ; isSetℕ)

-- ─── Discrete: the type of decidable equality ────────────────────────────────
-- Discrete A = ∀ (a b : A) → Dec (a ≡ b)
-- This is the constructive notion of decidable equality.
-- It is a TYPE — not a boolean function, but a function returning Dec.

-- ─── ℕ has decidable equality ────────────────────────────────────────────────
-- From the library: discreteℕ : Discrete ℕ
-- We can use it directly:

ℕ-is-discrete : Discrete ℕ
ℕ-is-discrete = discreteℕ

-- Let's demonstrate it concretely:
example-2≡2 : Dec (2 ≡ 2)
example-2≡2 = ℕ-is-discrete 2 2

example-2≢3 : Dec (2 ≡ 3)
example-2≢3 = ℕ-is-discrete 2 3

-- ─── Bool has decidable equality ─────────────────────────────────────────────
-- From the library: _≟_ : Discrete Bool

Bool-is-discrete : Discrete Bool
Bool-is-discrete = _≟_

-- ─── Discrete implies isSet (Hedberg's theorem) ───────────────────────────────
-- The foundation provides Discrete→isSet : Discrete A → isSet A
-- This is Hedberg's theorem: decidable equality implies UIP at the set level.

ℕ-is-set : isSet ℕ
ℕ-is-set = Discrete→isSet discreteℕ
-- (also available directly as isSetℕ from the library)

Bool-is-set : isSet Bool
Bool-is-set = Discrete→isSet Bool-is-discrete

-- ─── Classical reasoning without LEM: case analysis on Dec ───────────────────
-- For types with decidable equality, we can do case analysis WITHOUT LEM.

-- Example: for ℕ, we can reason "either n = m or n ≠ m" constructively.
nat-eq-or-neq : (n m : ℕ) → (n ≡ m) ⊎ (n ≡ m → ⊥)
nat-eq-or-neq n m with ℕ-is-discrete n m
... | yes p = inl p
... | no  f = inr f

-- This lets us prove classically-flavoured results for ℕ without global LEM:
nat-trichotomy-example : (n : ℕ) → (n ≡ 0) ⊎ (n ≡ 0 → ⊥)
nat-trichotomy-example n = nat-eq-or-neq n 0

-- ─── The boundary: types WITHOUT decidable equality ──────────────────────────
-- Not all types are discrete. A general function type A → B typically isn't.
-- For such types, we cannot perform case analysis without LEM.
-- The Mole's ledger: "Natural numbers — decidable. I use this constantly."
-- But the Mole doesn't notice that he's using decidability, not LEM.

-- ─── Beyond Hedberg: stable (separated) equality ─────────────────────────────
-- Hedberg generalises from decidable to *stable* equality: it suffices that
-- ¬¬(a ≡ b) → a ≡ b.  The proof needs funext (to see that ¬¬(a ≡ b) is a
-- proposition), which in Cubical Agda is a theorem.  The library calls such
-- types `Separated`.  Unlike Discrete, Separated is closed under function types:
-- ℕ → ℕ has no decidable equality, but its equality is stable.

-- Stability is inherited pointwise; funExt reassembles the pointwise paths.
separatedΠ : {A : Type} {B : A → Type}
           → ((x : A) → Separated (B x)) → Separated ((x : A) → B x)
separatedΠ s f g ¬¬p =
  funExt λ x → s x (f x) (g x) (λ ¬q → ¬¬p (λ p → ¬q (funExt⁻ p x)))

separated-ℕ→ℕ : Separated (ℕ → ℕ)
separated-ℕ→ℕ = separatedΠ (λ _ → Discrete→Separated ℕ-is-discrete)

isSet-ℕ→ℕ : isSet (ℕ → ℕ)
isSet-ℕ→ℕ = Separated→isSet separated-ℕ→ℕ

-- ─── Summary: the spectrum of decidability ────────────────────────────────────
-- Classical reasoning about an element of A is available WITHOUT LEM when:
--   • A has decidable equality (Discrete A)
--   • This includes: ℕ, Bool, and any type built from these by × and ⊎

{-
  What Cubical Agda demands here:
  - `Discrete` is imported from `BMV.Relation.Nullary.Base` — the exact
    module, from the foundation.
  - `Discrete→isSet` (Hedberg's theorem) is from `BMV.Relation.Nullary.Properties`.
  - The Dec type has constructors `yes` and `no`, making case analysis explicit:
    the proof term says "yes, here is the path" or "no, here is the refutation."
  - ℕ and Bool have library proofs of decidability. We can use these directly
    without reproving them, and the case-split on `ℕ-is-discrete n m` gives
    classical-flavoured reasoning for free.
  - The spectrum insight: Discrete A allows "local" classical reasoning about A's
    equality without a global LEM axiom. This is precisely what the Mole is
    accidentally using in his ledger — not LEM, but decidability.
  - Contrast with Coq: Coq's typeclass system also provides decidable equality
    via `EqDec`; Hedberg's theorem is proved in the HoTT library. The story is
    structurally similar.
  - Contrast with Lean 4: `DecidableEq` is a typeclass in Lean 4; `Nat.decEq`
    gives it for ℕ. Having `DecidableEq A` enables `if a == b then ... else ...`
    without `Classical`. The computational content is the same; the h-level
    awareness (Hedberg → isSet) is less prominent in Lean 4.
-}
