{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: Homotopy
  =====================
  "A homotopy between f and g is a term of type: f ∼ g := Π(a:A) f(a) =_B g(a).
   For every point a, a path from f(a) to g(a). The sliding finger is a function
   that assigns to each a a path witnessing that the two routes agree at a."
                                        — Tortoise, The Map and the Territory

  This file demands: that homotopies be defined as dependent function types
  into path types (not as a separate HIT or interval-parameterised notion),
  and that the equivalence relation properties be proved by lifting the path
  structure pointwise. The interval [0,1] is internalised by the path types.
-}

module Ch7.Homotopy where

open import Ch7.TypeSpace
open import Ch7.TermPoint
open import Ch7.FunctionMap
open import Ch7.PathSpace

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; J
        ; funExt; funExt⁻)
open import BMV.Homotopy.Base
  using (_∼_; ∼-refl; funExt∼)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ
    f g h : A → B

-- ──────────────────────────────────────────────────────────────────────────
-- §5.1  The fifth correspondence: homotopy ↔ continuous homotopy
-- ──────────────────────────────────────────────────────────────────────────

-- The fifth entry in the dictionary:
--
--   H : f ∼ g  — a homotopy   |   H : A × [0,1] → B — a continuous homotopy
--
-- A homotopy f ∼ g is defined as: ∀ (a : A) → f a ≡ g a
-- The interval [0,1] of topology is internalised by the path types.

-- ──────────────────────────────────────────────────────────────────────────
-- §5.2  Definition of homotopy
-- ──────────────────────────────────────────────────────────────────────────

-- We use the library definition from BMV.Homotopy.Base:
-- _∼_ : (f g : A → B) → Type _ := ∀ a → f a ≡ g a

-- Tortoise's sliding finger: for each position a, a path from f(a) to g(a).
-- Achilles: "A proof of a proof: f proves every A gives a B;
--            H : f ∼ g proves that f and g give the same Bs."

-- ──────────────────────────────────────────────────────────────────────────
-- §5.3  Homotopy is an equivalence relation
-- ──────────────────────────────────────────────────────────────────────────

-- Reflexivity: f ∼ f via the constant paths at each f(a)
homotopy-refl : (f : A → B) → f ∼ f
homotopy-refl f = ∼-refl

-- Symmetry: f ∼ g implies g ∼ f, by inverting each path
homotopy-sym : f ∼ g → g ∼ f
homotopy-sym H a = sym (H a)

-- Transitivity: f ∼ g → g ∼ h → f ∼ h, by concatenating each path
homotopy-trans : f ∼ g → g ∼ h → f ∼ h
homotopy-trans H K a = H a ∙ K a

-- ──────────────────────────────────────────────────────────────────────────
-- §5.4  Homotopy and function extensionality
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, homotopy implies equality of functions (funext):
-- this is a theorem (not an axiom) because it follows from the path
-- structure via funExt.

homotopy→funext : {f g : A → B} → f ∼ g → f ≡ g
homotopy→funext H = funExt∼ H

-- Conversely, an equality of functions gives a homotopy (funext⁻):
funext→homotopy : {f g : A → B} → f ≡ g → f ∼ g
funext→homotopy p a = funExt⁻ p a

-- These two operations are inverse to each other
-- (BMV.Functions.FunExtEquiv has the full equivalence):
homotopy-funext-roundtrip : {f g : A → B} (H : f ∼ g) (a : A)
                          → funext→homotopy (homotopy→funext H) a ≡ H a
homotopy-funext-roundtrip H a = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §5.5  2-homotopies: homotopies between homotopies
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "Two homotopies between the same pair of functions —
--            are they equal? Only if there is a homotopy between them."
-- A 2-homotopy is a homotopy in the type f ∼ g.

-- The type f ∼ g is itself a type, so it has its own identity types.
-- A 2-homotopy H ≡ K (in the type f ∼ g) is a path in that type.
Homotopy2 : {A B : Type ℓ} {f g : A → B} (H K : f ∼ g) → Type ℓ
Homotopy2 H K = H ≡ K

-- The 2-homotopy type also has path space structure, by the same theorem
-- applied one floor higher.

-- ──────────────────────────────────────────────────────────────────────────
-- §5.6  Naturality of homotopies
-- ──────────────────────────────────────────────────────────────────────────

-- A fundamental property: homotopies are "natural" with respect to
-- function application. Given H : f ∼ g and a path p : a ≡ a',
-- the square commutes: H(a) ∙ cong g p ≡ cong f p ∙ H(a').
-- This is the naturality of H as a natural transformation.
open import BMV.Foundations.Function
  using (homotopyNatural)

homotopy-natural : {f g : A → B} (H : f ∼ g) {a a' : A} (p : a ≡ a')
                 → H a ∙ cong g p ≡ cong f p ∙ H a'
homotopy-natural H p = homotopyNatural H p

{-
  What Cubical Agda demands here:
  - The homotopy type f ∼ g := ∀ a → f a ≡ g a is definable without
    any new primitive: it is a Π-type into the identity type.
    No interval HIT is needed — the path types ARE the intervals.
  - funext is a theorem (proved by funExt from BMV.Foundations.Prelude),
    not an axiom. In Cubical Agda: funExt H = λ i a → H a i, which
    constructs the path directly from the homotopy H.
  - The funext/homotopy roundtrip is definitional: funExt⁻ (funExt H) a ≡ H a
    holds by computation (both sides are H a).
  - 2-homotopies (paths in f ∼ g) are immediate: f ∼ g is a Type and has
    its own path space structure.
  - Contrast with Coq: funext is an axiom (functional_extensionality);
    the computational roundtrip does not hold definitionally; homotopies
    are defined the same way but funext has no canonical proof.
  - Contrast with Lean 4: funext is available in Mathlib; but Eq is in Prop,
    so homotopies all reduce to proof-irrelevant equalities; the structure
    of the space of homotopies collapses (all homotopies between the same
    pair of functions are propositionally equal).
-}
