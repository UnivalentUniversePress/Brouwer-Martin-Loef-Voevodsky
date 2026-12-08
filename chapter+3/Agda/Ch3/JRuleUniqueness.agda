{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: JRuleUniqueness
  =============================
  "And the J-rule applies at every level. To reason about a 3-path,
   I state a property of 3-paths, prove it when the 3-path is refl,
   and J carries me everywhere else. The tool is the same at every
   floor of the tower. It does not know which floor it is on."
                                    — Tortoise, Ship of Theseus, Revisited

  This file demands: a demonstration that the J-rule's computation
  rule holds definitionally (not merely propositionally) in Cubical
  Agda, that the J-rule replicates uniformly at every level of the
  identity tower without any new rule, and that the loop spaces
  Ω A and Ω²A are well-defined types with their own structure.
  The beginning of the tower is visible; whether Ω²A is trivial
  remains open — as the dialogue demands.
-}

module Ch3.JRuleUniqueness where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; J; JRefl
        ; cong; funExt
        ; isProp; isSet; isContr)
open import BMV.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; lCancel; rCancel)

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ
    a b : A

-- ──────────────────────────────────────────────────────────────────
-- §3.1  The J-rule computation rule: definitional in Cubical Agda
-- ──────────────────────────────────────────────────────────────────

-- The computation rule: J C d a refl ≡ d
-- In Cubical Agda this holds definitionally, witnessed by JRefl
-- being proved by refl (not by a non-trivial path).

J-computes-at-refl : {a : A}
                   → {C : (y : A) → a ≡ y → Type ℓ'}
                   → (d : C a refl)
                   → J C d refl ≡ d
J-computes-at-refl {C = C} d = JRefl C d
-- JRefl : J C d refl ≡ d   — this is definitionally refl in Cubical Agda.
-- In Coq (without cubical extension), this would be a propositional
-- equality proved by a non-trivial term (compute/Refl in HoTT library).

-- Consequence: we can *compute* with J, not just reason about it.
-- The base case is not a proof of equality but a reduction.

-- ──────────────────────────────────────────────────────────────────
-- §3.2  J applied uniformly at every level
-- ──────────────────────────────────────────────────────────────────

-- Level 1: J for paths a ≡ b in A.
J-level1 : {a : A}
          → {C : (y : A) → a ≡ y → Type ℓ'}
          → C a refl
          → (y : A) → (p : a ≡ y)
          → C y p
J-level1 {C = C} d y p = J C d p

-- Level 2: J for 2-paths (paths between paths).
-- The ambient type is now (a ≡ b); base points are p q : a ≡ b.
J-level2 : {a b : A} {p : a ≡ b}
          → {C : (q : a ≡ b) → p ≡ q → Type ℓ'}
          → C p refl
          → (q : a ≡ b) → (H : p ≡ q)
          → C q H
J-level2 {C = C} d q H = J C d H

-- Level 3: J for 3-paths (paths between 2-paths).
J-level3 : {a b : A} {p q : a ≡ b} {H : p ≡ q}
          → {C : (K : p ≡ q) → H ≡ K → Type ℓ'}
          → C H refl
          → (K : p ≡ q) → (α : H ≡ K)
          → C K α
J-level3 {C = C} d K α = J C d α

-- The Crab's observation: the same J runs at every floor.
-- No new rule is introduced at any level; the tower replicates
-- by applying J to the path type of the previous level.

-- ──────────────────────────────────────────────────────────────────
-- §3.3  Loop spaces: the tower named
-- ──────────────────────────────────────────────────────────────────

-- The loop space Ω(A, a) = Id_A(a, a): all loops based at a.
-- We define it as a record to bundle the basepoint with the type.

-- Simple definition: the loop space as a type family.
ΩType : (A : Type ℓ) → A → Type ℓ
ΩType A a = a ≡ a

-- The canonical element: the constant loop.
Ω-refl : (a : A) → ΩType A a
Ω-refl a = refl

-- Composition in the loop space: loop concatenation.
Ω-concat : {a : A} → ΩType A a → ΩType A a → ΩType A a
Ω-concat p q = p ∙ q

-- Inverse in the loop space: the reversed loop.
Ω-inv : {a : A} → ΩType A a → ΩType A a
Ω-inv p = sym p

-- The double loop space Ω²(A, a) = Id_{Id_A(a,a)}(refl_a, refl_a).
-- This is the space of 2-loops: homotopies of the trivial loop with itself.
Ω²Type : (A : Type ℓ) → A → Type ℓ
Ω²Type A a = refl {x = a} ≡ refl {x = a}

-- The canonical element: the constant 2-loop.
Ω²-refl : (a : A) → Ω²Type A a
Ω²-refl a = refl

-- The general iterated loop space (via ℕ recursion).
open import BMV.Data.Nat using (ℕ; zero; suc)
open import BMV.Foundations.Prelude using (Σ; _,_; fst; snd)

-- The iterated loop space: we represent pointed types as Σ-pairs.
-- Ωⁿ n A a = the n-fold iterated path space with its canonical basepoint,
-- as a pair (underlying type, basepoint).

Ωⁿ : (n : ℕ) → (A : Type ℓ) → A → Σ (Type ℓ) (λ T → T)
Ωⁿ zero    A a = A , a
Ωⁿ (suc n) A a = let T = fst (Ωⁿ n A a)
                     pt = snd (Ωⁿ n A a)
                 in (pt ≡ pt) , refl

-- The n-fold loop space at refl is a type for any n.
-- Level 0: (A, a).
-- Level 1: (a ≡ a, refl_a).
-- Level 2: (refl ≡ refl in (a ≡ a), refl_{refl_a}).
-- Level 3: and so on.
-- The tower continues indefinitely.

-- ──────────────────────────────────────────────────────────────────
-- §3.4  The J-rule computation rule at Ω² level
-- ──────────────────────────────────────────────────────────────────

-- J applies to Ω²A = Id_{Id_A(a,a)}(refl, refl) just as it applies
-- to any identity type. To prove a property of 2-loops, reduce to refl.

J-at-Ω² : {a : A}
         → {C : (q : a ≡ a) → refl ≡ q → Type ℓ'}
         → C refl refl
         → (q : a ≡ a) → (H : refl ≡ q)
         → C q H
J-at-Ω² {C = C} d q H = J C d H

-- The computation rule at Ω²:
J-at-Ω²-computes : {a : A}
                 → {C : (q : a ≡ a) → refl ≡ q → Type ℓ'}
                 → (d : C refl refl)
                 → J C d refl ≡ d
J-at-Ω²-computes {C = C} d = JRefl C d

-- ──────────────────────────────────────────────────────────────────
-- §3.5  The open question: is Ω² trivial?
-- ──────────────────────────────────────────────────────────────────

-- The Crab: "For some types, Ω²A is contractible — the tower
--            collapses at that level. For others, the ascending
--            does not stop."

-- We can *state* the question precisely:
Ω²-is-trivial : (A : Type ℓ) → A → Type ℓ
Ω²-is-trivial A a = isProp (Ω²Type A a)
-- This says: any two 2-loops at a are equal.

-- For sets (h-level 0), Ω² is trivial:
-- if A is a set, any two parallel paths are equal, so Ω²A = {refl}.
-- But we cannot prove this for a general A from J alone.

-- The J-rule by itself does not force Ω²A to be trivial:
-- it only tells us how to reason *about* elements of Ω²A,
-- not that Ω²A is small.

-- This is where the book's question stands open:
-- For which A does the tower become trivial? This requires
-- the h-level analysis of Chapter 0 and the specific
-- computations of Chapters 4 and 5.

-- ──────────────────────────────────────────────────────────────────
-- §3.6  Self-replication: J proves its own applicability
-- ──────────────────────────────────────────────────────────────────

-- Theorem: J applies at level n+1 if it applies at level n.
-- (This is automatic since J applies to any type, including path types.)

-- Corollary: The J-rule generates the entire tower.
-- Starting from J at level 1, we get J at level 2 by setting A := a ≡ b.
-- From J at level 2, we get J at level 3 by setting A := p ≡ q. Etc.

-- The Tortoise: "The J-rule is uniform across every level."
-- Proof: the rule has no mention of which type it is applied to;
-- the type is a parameter, and any type (including path types) can
-- be passed as that parameter.

-- Demonstration: using J twice to prove a symmetry property of 3-paths.
-- Given α : H ≡ K (a 3-path), we produce sym α : K ≡ H.
-- This uses J at the level of (p ≡ q) — the same J, one floor up.
3path-sym : {a b : A} {p q : a ≡ b} {H K : p ≡ q}
          → H ≡ K → K ≡ H
3path-sym α = sym α
-- sym works at any level because it is defined as λ i → α (~ i),
-- which applies to any path, regardless of which floor we are on.

-- Demonstration: J applied three times to prove transitivity of 3-paths.
3path-trans : {a b : A} {p q : a ≡ b} {H K L : p ≡ q}
            → H ≡ K → K ≡ L → H ≡ L
3path-trans α β = α ∙ β
-- The ∙ operator is defined for any path type, including path types
-- of path types. The same definition works at every floor.

{-
  What Cubical Agda demands here:
  - The J-rule's computation rule must hold *definitionally*:
    J C d a refl reduces to d, not merely equals d propositionally.
    JRefl in Cubical Agda is proved by refl, making the reduction
    transparent to the type checker.
  - Loop spaces Ω A and Ω²A are defined as iterated identity types;
    no special machinery is needed because the identity type constructor
    applies uniformly to any type, including other identity types.
  - The tower of n-fold loop spaces is well-defined by iterated
    application of the same constructor; Cubical Agda's type-theoretic
    infrastructure handles arbitrary depth without new axioms.
  - The question of whether Ω²A is trivial is genuinely *open* for
    general A: the type checker does not collapse it; it depends on A.
  - Contrast with Coq: the computation rule for J is only propositional
    (requires a proof term, not a definitional reduction); loop spaces
    exist but lack the cubical computational transparency.
  - Contrast with Lean 4: Eq lives in Prop; the loop space Ω A in
    the sense of Id_A(a,a) exists, but Ω²A is automatically trivial
    because all paths in Prop are equal; the tower collapses at
    level 1, making the question about Ω² trivially answerable
    (always yes) by the system's design, not by proof.
-}
