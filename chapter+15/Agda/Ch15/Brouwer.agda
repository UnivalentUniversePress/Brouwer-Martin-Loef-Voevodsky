{-
  Challenge 11 (Round 15): Brouwer Smiles
  =========================================
  "Brouwer's constructive programme is vindicated by Cubical type theory.
   Classical mathematics is not wrong — it is a different country.
   The grey line remains."
   — Crab, Round 15

  This file is the synthesis. It imports all challenge files (except Markov,
  which uses postulate and violates --safe), and demonstrates the full
  constructive programme in one coherent development.

  Brouwer's ghost smiles not at the Mole, but at the blackboard.
  The grey chalk line remains. Both columns are full. Both are correct.
  They prove the same theorems by different means, with different
  computational content. The line between them is not a problem.
  It is the question Chapter ∞ will ask.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.Brouwer where

-- ─── Import all challenge modules ────────────────────────────────────────────
-- Each import is Brouwer's vindication expressed as a type-checked file.

open import Ch15.LEM
  using ( LEM-Type; DNE-Type
        ; lem→dne
        ; stability-of-negation
        )

open import Ch15.DNE
  using ( ¬_; ¬¬_
        ; ¬¬-intro; ¬¬-map; ¬¬-bind; ¬¬¬-to-¬
        ; dne→lem
        )

open import Ch15.PropExt
  using (propExt; HProp; HProp-ext; empty-prop-unique; inhabited-prop-is-unit)

open import Ch15.DecEq
  using ( ℕ-is-discrete; Bool-is-discrete
        ; ℕ-is-set; Bool-is-set
        ; nat-eq-or-neq
        )

open import Ch15.FunExt
  using (my-funExt; happly; funExt-section; funExt-refl)

open import Ch15.CubicalInterval
  using ( refl-as-function; sym-via-interval
        ; path-at-endpoint
        ; transp-demo; concat-via-hcomp
        ; sym-sym-is-id
        )

open import Ch15.UnivalenceTheorem
  using ( ua-is-a-theorem; uaβ-demo
        ; ua-roundtrip-1; ua-roundtrip-2
        ; ua-id-is-refl; univalence-theorem
        ; uaβ-computes-true; uaβ-computes-false
        )

open import Ch15.ComputationalHIT
  using ( swap-path; TwoPoint; north; south; bridge
        ; transport-swap-true; transport-swap-false
        ; bool-path-true-to-false
        ; achilles-verifies
        )

open import Ch15.Coexistence
  -- Imports both worlds as module structures

open import BMV.Foundations.Prelude
open import BMV.Foundations.Equiv using (_≃_; equivFun)
open import BMV.Foundations.Univalence using (ua)
open import BMV.Data.Empty using (⊥)
open import BMV.Data.Sum using (_⊎_)
open import BMV.Data.Nat using (ℕ)

-- ─── Brouwer's vindication: the full constructive programme ──────────────────

-- 1. LEM is an optional axiom. Without it, mathematics still works.
--    The constructive world is coherent and complete.
constructive-is-coherent : {A : Type} → A → (A → ⊥) → ⊥
constructive-is-coherent a ¬a = ¬a a

-- 2. Double negation is a monad — without LEM.
double-negation-monad : {A B : Type} → (A → B) → ((A → ⊥) → ⊥) → (B → ⊥) → ⊥
double-negation-monad = ¬¬-map

-- 3. Propositional extensionality is a THEOREM (derived from univalence).
propext-is-theorem : {A B : Type} → isProp A → isProp B → (A → B) → (B → A) → A ≡ B
propext-is-theorem = propExt

-- 4. Decidable equality gives classical reasoning about specific types WITHOUT LEM.
ℕ-decidable-without-lem : (n m : ℕ) → (n ≡ m) ⊎ (n ≡ m → ⊥)
ℕ-decidable-without-lem = nat-eq-or-neq

-- 5. Functional extensionality is a THEOREM (via the cubical interval).
funext-is-theorem : {A : Type} {B : A → Type} {f g : (x : A) → B x}
  → ((x : A) → f x ≡ g x) → f ≡ g
funext-is-theorem = my-funExt
-- The proof: λ i x → p x i
-- This is the term. It computes. Brouwer was right that proofs should compute.

-- 6. The cubical interval gives paths computational content.
sym-by-computation : {A : Type} {a b : A} → a ≡ b → b ≡ a
sym-by-computation = sym-via-interval
-- sym (sym p) ≡ p holds by refl — a definitional reduction.

-- 7. Univalence is a THEOREM in Cubical type theory.
univalence-is-theorem : {A B : Type} → A ≃ B → A ≡ B
univalence-is-theorem = ua-is-a-theorem
-- Proof via Glue. No axiom. Has a body. Computes.

-- 8. Transport along ua COMPUTES — the definitive vindication.
transport-computes : {A B : Type} (e : A ≃ B) (x : A)
  → transport (ua e) x ≡ equivFun e x
transport-computes = BaseTheory.ua-computes
-- This is not a theorem proved from axioms. It is a REDUCTION RULE.
-- The left side reduces. This is the computation rule for Glue.

-- 9. HITs are native — no axioms needed.
--    TwoPoint is a data declaration with a path constructor.
--    The type checker accepts it directly.
two-point-HIT-north : TwoPoint
two-point-HIT-north = north

-- 10. Both worlds coexist — neither contradicts the other.
coexistence-demo : Type₁
coexistence-demo = LEM-Type
-- The type LEM-Type is well-formed. Its inhabitedness is a choice.
-- ClassicalWorld (lem : LEM-Type) : adds classical reasoning.
-- ConstructiveWorld : works without it.

-- ─── Brouwer's summary (Rounds 1–15) ─────────────────────────────────────────
-- Round  1: LEM is a type, not a law. (LEM.agda)
-- Round  2: ¬¬ is a monad. DNE requires LEM. (DNE.agda)
-- Round  3: propExt is derived from ua — both theorems. (PropExt.agda)
-- Round  4: Classical and constructive worlds coexist. (LEM.agda, ClassicalWorld)
-- Round  5: Discrete types support classical reasoning without LEM. (DecEq.agda)
-- Round  6: The ¬¬ translation maps classical to constructive. (DNE.agda)
-- Round  7: Same proposition, different computational content. (FunExt.agda)
-- Round  8: Markov: admissible but not provable. (Markov.agda — separate)
-- Round  9: funExt is proved by λ i x → p x i. It computes. (FunExt.agda)
-- Round 10: I, i0, i1, ∧, ∨, ~, hcomp — the interval machinery. (CubicalInterval.agda)
-- Round 11: ua is a theorem. uaβ holds. (UnivalenceTheorem.agda)
-- Round 12: The Mole concedes computational content. (UnivalenceTheorem.agda)
-- Round 13: A HIT demonstrating computational univalence. (ComputationalHIT.agda)
-- Round 14: Coexistence of both worlds in base type theory. (Coexistence.agda)
-- Round 15: This file. Brouwer smiles.

-- ─── The grey chalk line ─────────────────────────────────────────────────────
-- Classical mathematics is not wrong.
-- Constructive mathematics is not incomplete.
-- They are different COUNTRIES built on the same LANGUAGE.
-- The grey line is the boundary. It is not an error.

-- Achilles reaches for the chalk.
-- Brouwer's ghost shakes his head once.
-- Achilles puts the chalk down.

{-
  What Cubical Agda demands here:
  - Every import in this file is a THEOREM, not an axiom (except Markov, which is
    deliberately excluded). This file compiles under --safe, demonstrating that
    the entire development is axiom-free.
  - The module imports make the mathematical structure visible: each challenge
    file addresses one aspect of the constructive programme.
  - Brouwer's vindication is formal: the fact that this file type-checks under
    --cubical --safe IS the vindication. The programme is:
      (a) funext as theorem — checked
      (b) ua as theorem — checked
      (c) propext as theorem derived from ua — checked
      (d) transport computes — checked (uaβ)
      (e) HITs native — checked (TwoPoint)
    All of these together constitute what Brouwer asked for: a constructive
    foundation where proofs COMPUTE, not just EXIST.
  - Contrast with Coq: several of these (ua, funext) require axioms in Coq's
    HoTT library. A synthesis file like this one would require postulates.
  - Contrast with Lean 4: ua, funext, and HITs are either axioms or unavailable.
    A synthesis file like this one cannot be written with --safe.
  - The Mole's last line: "Your tunnels lead to a different country. But they
    are well-made tunnels." He is right. The country has computation.
-}
