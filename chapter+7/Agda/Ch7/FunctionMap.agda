{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: FunctionMap
  ========================
  "There is no way to write a function in type theory that violates the
   path structure. The rules of the theory prevent it. You cannot define
   a function on a type that behaves differently on two terms that are
   connected by a path."
                                        — Tortoise, The Map and the Territory

  This file demands: that ap_f (called cong in Cubical Agda) be proved from
  the J-rule, not postulated; and that its composition law congFunct be proved,
  showing that every type-theoretic function is automatically a functor on
  path spaces — i.e., automatically continuous in the topological sense.
-}

module Ch7.FunctionMap where

open import Ch7.TypeSpace
open import Ch7.TermPoint

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; J)
open import BMV.Foundations.GroupoidLaws
  using (congFunct; lUnit; rUnit)

private
  variable
    ℓ ℓ' ℓ'' : Level
    A B C     : Type ℓ
    a b c     : A
    f g h     : A → B

-- ──────────────────────────────────────────────────────────────────────────
-- §3.1  The third correspondence: function ↔ continuous map
-- ──────────────────────────────────────────────────────────────────────────

-- The third entry in the dictionary:
--
--   f : A → B  — a function      |   f : X → Y  — a continuous map
--
-- The key theorem: every type-theoretic function automatically carries
-- paths to paths. This is the ap (or cong) construction.

-- ──────────────────────────────────────────────────────────────────────────
-- §3.2  The ap construction (cong in Cubical Agda)
-- ──────────────────────────────────────────────────────────────────────────

-- ap_f (p : a ≡ b) : f(a) ≡ f(b)
-- Proof strategy: by path induction (J-rule), it suffices to prove the
-- case p = refl, where the result follows from refl_{f(a)}.
-- In Cubical Agda: cong f p = λ i → f (p i) — simply apply f pointwise.

-- We re-derive ap to show it arises from the interval, not from an axiom:
ap : (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i → f (p i)

-- This is definitionally equal to cong from the library:
ap≡cong : (f : A → B) {a b : A} (p : a ≡ b) → ap f p ≡ cong f p
ap≡cong f p = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §3.3  Functoriality of ap
-- ──────────────────────────────────────────────────────────────────────────

-- ap respects reflexivity:
ap-refl : (f : A → B) {a : A} → ap f (refl {x = a}) ≡ refl
ap-refl f = refl

-- ap respects symmetry (path reversal):
ap-sym : (f : A → B) {a b : A} (p : a ≡ b) → ap f (sym p) ≡ sym (ap f p)
ap-sym f p = refl   -- definitional in Cubical Agda (sym p = λ i → p (~ i))

-- ap respects path composition: ap f (p ∙ q) ≡ ap f p ∙ ap f q
-- (This is congFunct from BMV.Foundations.GroupoidLaws)
ap-comp : (f : A → B) {a b c : A} (p : a ≡ b) (q : b ≡ c)
        → ap f (p ∙ q) ≡ ap f p ∙ ap f q
ap-comp f p q = congFunct f p q

-- ap composes: ap (g ∘ f) p ≡ ap g (ap f p)
ap-functorial : (f : A → B) (g : B → C) {a b : A} (p : a ≡ b)
              → ap (λ x → g (f x)) p ≡ ap g (ap f p)
ap-functorial f g p = refl   -- definitional: both sides are λ i → g (f (p i))

-- ──────────────────────────────────────────────────────────────────────────
-- §3.4  Automatic continuity: the key theorem
-- ──────────────────────────────────────────────────────────────────────────

-- Every function f : A → B in type theory is a morphism of path spaces:
-- it sends paths in A to paths in B in a way that respects the groupoid
-- structure (composition, identity, inverse). This is what "continuous"
-- means in the topological dictionary.

-- Summary of the automatic continuity properties:
record IsContinuous {ℓ₁ ℓ₂ : Level} {A : Type ℓ₁} {B : Type ℓ₂} (f : A → B) : Type (ℓ-max ℓ₁ ℓ₂) where
  field
    -- Sends the identity path to the identity path
    pres-refl : {a : A} → ap f (refl {x = a}) ≡ refl
    -- Sends path composition to path composition
    pres-comp : {a b c : A} (p : a ≡ b) (q : b ≡ c) → ap f (p ∙ q) ≡ ap f p ∙ ap f q

open IsContinuous

every-function-is-continuous : (f : A → B) → IsContinuous f
every-function-is-continuous f = record
  { pres-refl = ap-refl f
  ; pres-comp = ap-comp f
  }

-- ──────────────────────────────────────────────────────────────────────────
-- §3.5  Achilles's realisation: the constant function
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles worried: the constant function const_b sends every path to the
-- constant path. But that IS continuous — a constant map is always continuous.
-- Achilles was confusing "sends paths to non-trivial paths" with "continuous."

const-f : {A B : Type ℓ} (b : B) → A → B
const-f b _ = b

-- The constant function sends every path to refl_b:
const-ap : {A B : Type ℓ} (b : B) {a a' : A} (p : a ≡ a')
         → ap (const-f b) p ≡ refl
const-ap b p = refl   -- definitional: λ i → b is the constant path at b

{-
  What Cubical Agda demands here:
  - ap is definitional: cong f p = λ i → f (p i). This means ap-refl,
    ap-sym, and ap-functorial are all proved by refl — they hold
    definitionally, not just propositionally. In Coq, these would require
    a path-induction proof with J.
  - congFunct (ap respects composition) requires a non-trivial
    path-filling argument: cong f (p ∙ q) and cong f p ∙ cong f q agree,
    but p ∙ q is defined via hcomp (not pointwise), so the proof is not
    simply refl.
  - Every function A → B is automatically continuous: there is no type
    of discontinuous functions because the path structure is not a
    separate condition but is built into what paths are.
  - Contrast with Coq: ap is a defined function; ap_refl and ap_comp are
    proved by path_ind; definitional equality is weaker; the automation
    is less complete.
  - Contrast with Lean 4: congr exists, but since Eq is in Prop and all
    paths are trivial (up to proof irrelevance), the continuous-map
    interpretation collapses: all functions map all paths to the unique
    proof of f a = f a.
-}
