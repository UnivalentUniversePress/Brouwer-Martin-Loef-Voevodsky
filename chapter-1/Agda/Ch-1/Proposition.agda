{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Proposition
  ========================
  "They prove the same proposition. The proposition is either true or false.
   If it is true, all proofs of it are equivalent. That is what a proposition is."
                                       — the Mole, The Verdict

  This file demands: a genuine proof-relevant identity type so that isProp can be
  stated as a non-trivial proposition rather than a definitional truth — Cubical
  Agda's interval-based paths mean that the all-proofs-equal condition is a real
  mathematical claim, not a consequence of collapsing all proofs to refl.
-}

module Ch-1.Proposition where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; ℓ-suc; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_
        ; cong; transport; subst
        ; J; JRefl
        ; isProp; isSet; isContr
        ; isContr→isProp
        ; isProp→isSet
        ; isPropIsContr
        ; isPropIsProp
        ; _,_; Σ; fst; snd)
open import BMV.Foundations.HLevels
  using ( isPropΠ
        ; isPropΠ2
        ; isProp→isOfHLevelSuc)
open import BMV.HITs.PropositionalTruncation.Base
  using (∥_∥₁; ∣_∣₁; squash₁)
open import BMV.HITs.PropositionalTruncation.Properties
  using ( isPropPropTrunc
        ; elim)
  renaming (rec to ∥∥-rec)
open import BMV.Data.Empty.Base
  using (⊥)
  renaming (rec to ⊥-rec)
open import BMV.Data.Empty.Properties
  using (isProp⊥)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1.1  Mere propositions — the mathematical form of a binary verdict
-- ──────────────────────────────────────────────────────────────────

-- A mere proposition is a type with at most one element.
-- The Mole: "The proposition is either true or false. If it is true,
--            all proofs of it are equivalent."
-- In Cubical Agda, this is not a definitional truth but a genuine
-- condition that can be proved or refuted.

-- isProp is already defined in BMV.Foundations.Prelude:
--   isProp A = (x y : A) → x ≡ y
-- We re-state it for clarity:

isProp-explicit : (A : Type ℓ) → Type ℓ
isProp-explicit A = (x y : A) → x ≡ y

-- The empty type ⊥ is a proposition: it is trivially "all proofs equal"
-- because there are no proofs.
isProp⊥-direct : isProp ⊥
isProp⊥-direct = isProp⊥

-- The unit type ⊤ in our framework can be expressed as a contractible type.
-- A contractible type is one with exactly one element — the true proposition
-- with a canonical proof.

-- ──────────────────────────────────────────────────────────────────
-- §1.2  isProp is itself a proposition
-- ──────────────────────────────────────────────────────────────────

-- The Mole's claim has a type-theoretic echo: the property of being
-- a proposition is itself a proposition. Two proofs that A is a
-- proposition are the same proof.

isPropIsProp-direct : isProp (isProp A)
isPropIsProp-direct = isPropIsProp

-- Proof strategy: isProp A = (x y : A) → x ≡ y
-- This is a Π-type whose codomain is path types.
-- By isPropΠ2, it suffices to show each path space is a proposition.
-- Since A is a proposition, its path spaces are contractible (h-level -2),
-- hence propositions.

-- ──────────────────────────────────────────────────────────────────
-- §1.3  isProp implies isSet: propositions have h-level 0
-- ──────────────────────────────────────────────────────────────────

-- A mere proposition has trivial path structure at every level:
-- any two paths between two points are equal (the type is a set).

isProp→isSet-direct : isProp A → isSet A
isProp→isSet-direct = isProp→isSet

-- ──────────────────────────────────────────────────────────────────
-- §1.4  Propositional truncation ∥A∥₁ — the HIT
-- ──────────────────────────────────────────────────────────────────

-- Given any type A, we can form its propositional truncation ∥A∥₁.
-- This is a Higher Inductive Type with:
--   - a constructor  ∣_∣₁ : A → ∥A∥₁  (every element of A maps in)
--   - a path constructor  squash₁ : ∀ x y → x ≡ y  (all elements identified)
--
-- The Mole's world at h-level -1 is exactly this: inhabited or not,
-- nothing else.

-- The truncation is a proposition:
∥A∥₁-isProp : isProp ∥ A ∥₁
∥A∥₁-isProp = isPropPropTrunc

-- Every element of A maps into the truncation:
inject : A → ∥ A ∥₁
inject = ∣_∣₁

-- The universal property: to map out of ∥A∥₁ into a proposition P,
-- it suffices to give a map A → P.
-- This is the constructive analogue of classical existence.
truncation-rec : {P : Type ℓ'} → isProp P → (A → P) → ∥ A ∥₁ → P
truncation-rec = ∥∥-rec

-- ──────────────────────────────────────────────────────────────────
-- §1.5  Russell's paradox as a type-level impossibility
-- ──────────────────────────────────────────────────────────────────

-- The archive burned because the comprehension axiom allowed R = {x : x ∉ x}.
-- In type theory, the universe hierarchy prevents this from being well-typed.
-- We model the situation:

-- A naive "set" is modelled as a predicate on a universe level.
-- The Russell predicate: does a "set" (predicate) not contain itself?
-- In type theory this is: does P not satisfy P P?

-- The Russell predicate applied to itself gives a contradiction.
-- We model R as the type of "sets that do not contain themselves,"
-- where "containment" is typed membership.

module RussellModel where

  -- Model: a "set" at level ℓ is a predicate  P : Type ℓ → Type ℓ
  -- "x ∈ P" means P x
  -- The Russell predicate: R(P) = ¬(P P) = (P P → ⊥)
  -- Does R satisfy its own membership condition?
  -- R ∈ R  means  R R  means  ¬(R R)

  -- We state the paradox as a type-level proof of ⊥.
  -- The key: if R ∈ R then R ∉ R, and vice versa.

  -- Step 1: define the Russell type
  --   R = λ P → (P P → ⊥)
  -- Note: in Cubical Agda (or any MLTT), this definition is NOT
  -- well-typed at a single universe level because P : Type ℓ → Type ℓ
  -- would require P to inhabit its own domain. This is exactly what
  -- the type hierarchy prevents: P would need to be in Type ℓ,
  -- but P P would require P : Type ℓ → Type ℓ to be in Type ℓ,
  -- which forces a universe inconsistency.
  --
  -- We make this concrete by working within a closed type,
  -- showing that if such a type R existed, we could derive ⊥.

  -- Assume we have a type R with the Russell property:
  --   R ↔ (R → ⊥)
  -- i.e., R is true iff R is false.
  module Paradox (R : Type ℓ)
                 (into  : R → (R → ⊥))   -- R ∈ R implies R ∉ R
                 (outof : (R → ⊥) → R)   -- R ∉ R implies R ∈ R
    where

    -- The verdict: such R cannot be inhabited without contradiction.
    verdict : ⊥
    verdict = into self self
      where
        -- If R existed with these properties, we could build
        -- a self-defeating element:
        self : R
        self = outof (λ r → into r r)

    -- The shorter proof: Achilles's two lines.
    -- "R ∈ R ↔ R ∉ R  ∴  ⊥"
    verdict' : ⊥
    verdict' = let self = outof (λ r → into r r) in into self self

  -- Proof strategy: "self = outof (λ r → into r r)" constructs
  -- the Russell element — it is in R (via outof) because any
  -- element of R immediately contradicts itself (via into). Then
  -- "into self self" applies the Russell property twice to derive ⊥.

-- ──────────────────────────────────────────────────────────────────
-- §1.6  The universe hierarchy blocks the self-referential type
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda (following Martin-Löf), the universe hierarchy is:
--   Type ℓ : Type (ℓ-suc ℓ)
-- A type P : Type ℓ → Type ℓ cannot inhabit Type ℓ itself,
-- because P would need to be applied to itself to form R P,
-- requiring P : Type ℓ, but P takes arguments of Type ℓ —
-- so P P would need P : Type ℓ and P : Type ℓ → Type ℓ simultaneously,
-- which would require Type ℓ : Type ℓ (Russell's other paradox, Girard).
-- The type checker enforces ℓ-suc ℓ > ℓ and catches this.

-- The hierarchy: each universe is in the next.
hierarchy-witness : Type ℓ → Type (ℓ-suc ℓ)
hierarchy-witness {ℓ = ℓ} _ = Type ℓ
-- Type ℓ : Type (ℓ-suc ℓ), so no type contains itself.

-- ──────────────────────────────────────────────────────────────────
-- §1.7  The verdict is a mere proposition
-- ──────────────────────────────────────────────────────────────────

-- "Naive set theory is inconsistent" is itself a mere proposition:
-- either provable (and all proofs are equivalent) or not.
-- The Mole's satisfaction: the verdict is binary.

-- The proposition "there exists a proof of ⊥" is a proposition:
-- ∥ ⊥ ∥₁ is a proposition, and it is equivalent to ⊥.

verdictIsProp : isProp ∥ ⊥ ∥₁
verdictIsProp = isPropPropTrunc

-- Opening Tortoise's question: "What would a rule have to look like,
-- to survive being pointed at its own output?"
-- The answer begins in the next chapter: a type that can speak about
-- itself only through the universe hierarchy — a type former that
-- cannot be applied to types at the same level as itself.
-- That discipline is the foundation that outlasted the fire.

{-
  What Cubical Agda demands here:
  - isProp A = (x y : A) → x ≡ y is a real condition, not a
    definitional truth; the identity type _≡_ is proof-relevant and
    interval-based, so this condition can genuinely fail (e.g., for
    Bool, the paths true ≡ true and true ≡ false are distinct).
  - The propositional truncation ∥A∥₁ is a native HIT with a path
    constructor squash₁; Cubical Agda accepts it without axioms,
    constructing it via the hcomp/transp primitives.
  - The Russell paradox proof (RussellModel.Paradox) is a genuine
    Agda term; the type checker verifies it terminates. The fact that
    the Russell type cannot be defined at a single universe level is
    enforced structurally by the level system (Type ℓ : Type (ℓ-suc ℓ)).
  - isPropIsProp is a proved theorem, not a postulate: the proof uses
    isPropΠ2 and the fact that paths in a proposition are contractible.
  - Contrast with Coq: propositional truncation requires either the
    Prop universe (with proof-irrelevance by definitional equality) or
    an axiom; the HIT formulation needs additional axioms.
  - Contrast with Lean 4: Prop is proof-irrelevant by definition;
    isProp is automatically satisfied by every Prop; the condition
    carries no information. The tower collapses: ∥A∥₁ for a Prop A
    is just A, and all propositions are definitionally proof-irrelevant.
    The Mole's world is the default world; there is no higher world
    to contrast it with.
-}
