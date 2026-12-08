{-
  Challenge 7 (Round 10): The Cubical Interval
  ==============================================
  "Every path in Cubical Agda is a function from I."
  Crab: "This is the machine."
  — Crab and Achilles, Round 10

  This file demands: the interval I as a primitive — not a type in any universe
  but a separate kind (IUniv). The operations ∧, ∨, ~ and the eliminators
  transp, hcomp are the machinery that gives paths computational content.
  This file is the most Cubical-specific in the chapter.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.CubicalInterval where

open import BMV.Foundations.Prelude
open import BMV.Core.Primitives
  using (I; i0; i1; _∧_; _∨_; ~_; hcomp; transp; PathP)

-- ─── The Interval I ───────────────────────────────────────────────────────────
-- I is a primitive object in Cubical Agda.
-- It is NOT a type in Type₀ or any universe — it lives in IUniv.
-- i0, i1 : I are its endpoints.
-- Paths are literally functions I → A:

-- A path a ≡ b is `PathP (λ _ → A) a b`, which definitionally is `I → A`
-- with the constraint that (p i0) = a and (p i1) = b.

-- ─── Paths are functions from I ───────────────────────────────────────────────
-- Demonstration: a path is literally λ i → ... with i : I.

refl-as-function : {A : Type} (a : A) → a ≡ a
refl-as-function a = λ _ → a
-- The underscore ranges over I. The path is the constant function.

sym-via-interval : {A : Type} {a b : A} → a ≡ b → b ≡ a
sym-via-interval p = λ i → p (~ i)
-- ~_ reverses the interval: ~ i0 = i1, ~ i1 = i0.

-- ─── The operations on I ──────────────────────────────────────────────────────
-- ∧ : min (meet)    — (i ∧ j) is i0 when either is i0
-- ∨ : max (join)    — (i ∨ j) is i1 when either is i1
-- ~_ : reversal     — ~ i0 = i1, ~ i1 = i0

-- Using ∧ to fill a path:
-- If p : a ≡ b, then (λ i → p (i ∧ j)) restricts the path to [0, j].
-- path-at-endpoint q j : a ≡ q j
-- At j = i0: λ i → q (i ∧ i0) = λ i → q i0 = λ i → a  (constant at a)
-- At j = i1: λ i → q (i ∧ i1) = λ i → q i  (the full path)
path-at-endpoint : {A : Type} {a b : A} → (q : a ≡ b) → (j : I) → a ≡ q j
path-at-endpoint {a = a} q j = λ i → q (i ∧ j)
-- At j = i0: λ i → p (i ∧ i0) = λ i → p i0 = λ i → a  (constant at a)
-- At j = i1: λ i → p (i ∧ i1) = λ i → p i  (the full path)

-- ─── transp: the elimination rule for the interval ────────────────────────────
-- transp (λ i → A i) φ a₀ : A i1
-- where φ is a "formula" indicating where A is already constant.

transp-demo : {A : Type} (a : A) → transp (λ _ → A) i1 a ≡ a
transp-demo a = refl
-- transp with formula i1 (= "everywhere constant") is definitionally the identity.
-- The formula φ : I tells transp "the family is already constant on [φ, i1]".
-- When φ = i1, the transport is trivially the identity by a REDUCTION RULE.

-- ─── hcomp: homogeneous composition ──────────────────────────────────────────
-- hcomp fills a "horn" — given sides of a square, produces the missing face.
-- This is what makes path composition and the groupoid laws hold definitionally.

-- Path concatenation via hcomp:
-- Given p : a ≡ b and q : b ≡ c, produce r : a ≡ c.
concat-via-hcomp : {A : Type} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
concat-via-hcomp {a = a} p q = λ i →
  hcomp (λ j → λ { (i = i0) → a
                  ; (i = i1) → q j })
        (p i)
-- The box: bottom is p i, right side goes from p i1 = b to c via q,
-- left side is constant at a. hcomp fills the top to give the composite.

-- ─── Demonstrating definitional reduction ─────────────────────────────────────
-- Key theorem: sym (sym p) ≡ p DEFINITIONALLY.
sym-sym-is-id : {A : Type} {a b : A} (p : a ≡ b) → sym (sym p) ≡ p
sym-sym-is-id p = refl
-- Because sym (sym p) = λ i → (λ i → p (~ i)) (~ i) = λ i → p (~ (~ i)) = λ i → p i = p.

-- ─── The Mole's question: "What type does I have?" ───────────────────────────
-- Answer: I does not have a type in any universe. It is a "kind" (IUniv).
-- The Mole has never worked with a kind that is not a type.
-- The consequences: you cannot have (λ _ → I) as a type family.
-- But you CAN use I in the indices of PathP.

-- ─── Paths as PathP ──────────────────────────────────────────────────────────
-- PathP allows dependent paths: PathP (λ i → A i) a b
-- where a : A i0 and b : A i1.

-- Homogeneous paths _≡_ are PathP (λ _ → A):
homo-to-pathP : {A : Type} {a b : A} → a ≡ b → PathP (λ _ → A) a b
homo-to-pathP p = p  -- definitionally equal

{-
  What Cubical Agda demands here:
  - I is a primitive — it is NOT a type in any universe. Crab: "It is a kind."
    The Mole is genuinely puzzled because he has never worked with a kind.
  - transp (λ _ → A) i0 a ≡ a holds by DEFINITIONAL equality (the reduction
    rule), not by a propositional proof. This is what makes transport along
    refl compute.
  - hcomp is what fills cubes — it requires specifying faces (partial elements)
    and computes the missing face. This is the source of all the composition
    and coherence laws.
  - sym (sym p) ≡ p by refl: definitionally! In Coq, this requires a path;
    in Lean 4 with Eq in Prop, it is trivial for different reasons. In Cubical
    Agda, it is a genuine definitional computation via ~ (~ i) = i.
  - Contrast with Coq: no interval; J is an axiom with a computation rule for
    refl only; hcomp does not exist; composition is proved propositionally.
  - Contrast with Lean 4: no interval; Eq is in Prop and J is a one-liner;
    there is no cubical machinery; computational content of paths is absent.
-}
