{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: ContractibleAndProp
  =================================
  "A contractible type is... one that provably has only one thing in it?"
  "One thing up to path."
                                    — Achilles and Tortoise, The Spectrum of Sameness

  This file demands: that contractibility and mere propositions be defined as
  genuine Σ- and Π-types with computational content, and that the theorem
  "contractible implies proposition" be proved constructively by building the
  connecting path from the contraction — the J-rule and path operations are
  required, not merely cited.
-}

module Ch8.ContractibleAndProp where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; isContr; isProp; isSet
        ; isContr→isProp
        ; isProp→isSet
        ; isPropIsContr
        ; isPropIsProp
        ; Σ-syntax
        ; _,_)
open import BMV.Foundations.HLevels
  using ( isPropIsSet
        ; isOfHLevelSuc)
open import BMV.Data.Unit.Base
  using (Unit; tt)
open import BMV.Data.Unit.Properties
  using (isContrUnit; isPropUnit; isSetUnit)
open import BMV.Data.Empty
  using (⊥; isProp⊥)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1.1  Contractible types: the quietest level (-2)
-- ──────────────────────────────────────────────────────────────────

-- isContr A := Σ[ c ∈ A ] ((x : A) → c ≡ x)
-- A center of contraction c, together with a path from c to every element.
-- Already defined in BMV.Foundations.Prelude; we recall the expansion:

isContr-spelled-out : Type ℓ → Type ℓ
isContr-spelled-out A = Σ[ c ∈ A ] ((x : A) → c ≡ x)

-- The unit type Unit is the canonical contractible type.
contractible-unit : isContr Unit
contractible-unit = isContrUnit

-- ──────────────────────────────────────────────────────────────────
-- §1.2  Mere propositions: h-level -1
-- ──────────────────────────────────────────────────────────────────

-- isProp A := (x y : A) → x ≡ y
-- All elements are connected by paths; the proof carries no information
-- beyond the fact of truth.

isProp-spelled-out : Type ℓ → Type ℓ
isProp-spelled-out A = (x y : A) → x ≡ y

-- The unit type is also a proposition:
prop-unit : isProp Unit
prop-unit = isPropUnit

-- ──────────────────────────────────────────────────────────────────
-- §1.3  Theorem 8.1: Contractible types are propositions
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: given (c, φ) : isContr A, for any x y : A we have
-- φ x : c ≡ x  and  φ y : c ≡ y.
-- Composing sym (φ x) ∙ φ y gives  x ≡ y.
-- The standard library version:

contr-implies-prop : isContr A → isProp A
contr-implies-prop = isContr→isProp

-- Explicit construction showing the path being built:
contr-implies-prop-explicit : isContr A → isProp A
contr-implies-prop-explicit (c , φ) x y = sym (φ x) ∙ φ y

-- ──────────────────────────────────────────────────────────────────
-- §1.4  Propositions that are not contractible
-- ──────────────────────────────────────────────────────────────────

-- The empty type ⊥ is a proposition (vacuously) but NOT contractible
-- (there is no center of contraction — no term of type ⊥ exists).

⊥-is-prop : isProp ⊥
⊥-is-prop = isProp⊥

-- An occupied proposition is contractible.
occupied-prop-is-contr : isProp A → A → isContr A
occupied-prop-is-contr h a = a , h a

-- ──────────────────────────────────────────────────────────────────
-- §1.5  The hierarchy: isProp → isSet
-- ──────────────────────────────────────────────────────────────────

-- Every proposition is a set: its identity types are propositions,
-- so any two proofs of x ≡ y are themselves equal.
prop-implies-set : isProp A → isSet A
prop-implies-set = isProp→isSet

-- ──────────────────────────────────────────────────────────────────
-- §1.6  H-level predicates are themselves propositions (Theorem 8.4)
-- ──────────────────────────────────────────────────────────────────

-- The gauge is simpler than the objects it measures: isContr, isProp, isSet
-- are themselves mere propositions — at most one proof of each.

hlevel-pred-is-prop-contr : (A : Type ℓ) → isProp (isContr A)
hlevel-pred-is-prop-contr A = isPropIsContr

hlevel-pred-is-prop-prop : (A : Type ℓ) → isProp (isProp A)
hlevel-pred-is-prop-prop A = isPropIsProp

hlevel-pred-is-prop-set : (A : Type ℓ) → isProp (isSet A)
hlevel-pred-is-prop-set A = isPropIsSet

{-
  What Cubical Agda demands here:
  - isContr and isProp are genuine Σ- and Π-types, not opaque predicates;
    the proof of "contr implies prop" literally constructs the path
    sym (φ x) ∙ φ y using interval-based path operations.
  - contr-implies-prop-explicit typechecks definitionally: sym and ∙ are
    computed from the interval I, no extra axiom is required.
  - isPropIsContr is a proved theorem (not a postulate): two proofs of
    isContr A are connected by a path, via path-over-path reasoning.
  - Contrast with Coq: the same construction (path_ind twice) works but
    paths are inductive, not interval-based; definitional reduction at refl
    may require explicit rewrites. ✓
  - Contrast with Lean 4: isProp lives in Prop; all proofs are definitionally
    equal by proof irrelevance; the construction sym (φ x) ∙ φ y cannot be
    inspected, and the tower above h-level 0 collapses at the type-theoretic
    level. ✗
-}
