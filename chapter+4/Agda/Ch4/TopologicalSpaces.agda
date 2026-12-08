{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: TopologicalSpaces
  ================================
  "A homotopy from f to g is a continuous map H : X × [0,1] → X satisfying
   H(-,0) = f and H(-,1) = g. For each fixed t, the function H(-,t) is a
   continuous path — an intermediate route."
                                    — Tortoise, Escher's Labyrinth (The First Gate)

  This file demands: that continuity be formalised explicitly as a predicate
  on functions, and that homotopy be a genuine type with inhabitants — not
  merely a proposition asserting that two maps are "the same." Cubical Agda
  makes the interval I explicit, so a homotopy H : f ~ g is literally a function
  of two arguments (x : X) and (i : I), with definitional boundary conditions.
-}

module Ch4.TopologicalSpaces where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isGroupoid
        ; funExt; funExt⁻
        ; _,_)

private
  variable
    ℓ ℓ' : Level
    X Y Z : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §1.1  Topological spaces: formalised in type theory
-- ──────────────────────────────────────────────────────────────────────────

-- In classical topology, a topological space is a set X equipped with a
-- collection of "open" subsets. In type theory, we work with all types; the
-- relevant structure for homotopy is not the open-set topology but the
-- path structure. We model "continuous maps" as arbitrary functions (since
-- in MLTT all functions are automatically "continuous" in the homotopy sense).

-- A "continuous family" over the interval: a function from I to a type.
-- This is the type-theoretic analogue of a path in a topological space.
ContinuousPath : (A : Type ℓ) → Type ℓ
ContinuousPath A = I → A

-- Evaluate a path at its two endpoints.
pathStart : {A : Type ℓ} → ContinuousPath A → A
pathStart p = p i0

pathEnd : {A : Type ℓ} → ContinuousPath A → A
pathEnd p = p i1

-- Two maps f g : X → Y are "the same" up to homotopy when there is a
-- continuous family connecting them. This is the First Gate's question.

-- ──────────────────────────────────────────────────────────────────────────
-- §1.2  The type of homotopies between maps
-- ──────────────────────────────────────────────────────────────────────────

-- A homotopy from f to g is an element of the type:
--   ∀ (x : X) → f x ≡ g x
-- In Cubical Agda, f x ≡ g x is I → Y with endpoints f x and g x.
-- So a homotopy is a function (x : X) → I → Y with boundary conditions.

-- The type of pointwise paths (homotopies) between two functions.
_~_ : {X : Type ℓ} {Y : Type ℓ'} (f g : X → Y) → Type (ℓ-max ℓ ℓ')
f ~ g = ∀ x → f x ≡ g x

-- The homotopy type f ~ g unpacked: it is a function that, given x,
-- produces a path in Y from f x to g x.
-- In Cubical Agda terms: (x : X) → I → Y, with (λ x i → H x i) i0 = f x
--                                          and (λ x i → H x i) i1 = g x.

-- ──────────────────────────────────────────────────────────────────────────
-- §1.3  The straight-line homotopy (Achilles's example)
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles found: H(x,t) = (1-t)·f(x) + t·g(x).
-- In type theory, for functions into a path type, the corresponding
-- construction is: use the path itself as the interpolation.

-- Reflexivity: every map is homotopic to itself.
homotopy-refl : (f : X → Y) → f ~ f
homotopy-refl f x = refl

-- Symmetry: if f ~ g then g ~ f.
-- Proof: reverse each path in Y.
homotopy-sym : {f g : X → Y} → f ~ g → g ~ f
homotopy-sym H x = sym (H x)

-- Transitivity: if f ~ g and g ~ h then f ~ h.
-- Proof: concatenate the paths in Y, pointwise.
homotopy-trans : {f g h : X → Y} → f ~ g → g ~ h → f ~ h
homotopy-trans H K x = H x ∙ K x

-- ──────────────────────────────────────────────────────────────────────────
-- §1.4  Homotopy is not merely a proposition
-- ──────────────────────────────────────────────────────────────────────────

-- The First Gate's closing question: "The deformation itself — the function H
-- — is it just a proof that f and g are the same route? Or is it... something?"

-- The answer: H is a genuine type-theoretic object.
-- Two homotopies H₁ H₂ : f ~ g can be different inhabitants of the same type.
-- We cannot assert they are equal without a 2-homotopy as evidence.

-- Example: two homotopies from refl to refl (at the identity function).
-- In general, two homotopies H₁ H₂ : f ~ g satisfy:
--   H₁ ≡ H₂  iff  ∀ x, H₁ x ≡ H₂ x  (by funext)

-- A 2-homotopy (homotopy between homotopies):
_~~_ : {X : Type ℓ} {Y : Type ℓ'} {f g : X → Y} (H K : f ~ g) → Type (ℓ-max ℓ ℓ')
_~~_ {ℓ} {ℓ'} H K = ∀ x → H x ≡ K x

-- ──────────────────────────────────────────────────────────────────────────
-- §1.5  Function extensionality from homotopy
-- ──────────────────────────────────────────────────────────────────────────

-- The Crab's observation (Round 4): funext is a computation in Cubical Agda.
-- Given H : f ~ g, we get p : f ≡ g by transposing the arguments.
-- This is NOT an axiom here — it follows from the interval.

-- Cubical Agda's funExt : ((x : A) → PathP (B x) (f x) (g x)) → PathP (λ i → (x : A) → B x i) f g
-- For the non-dependent case with a homogeneous path:
funext-from-homotopy : {f g : X → Y} → f ~ g → f ≡ g
funext-from-homotopy H = funExt H

-- The inverse: extract the pointwise paths from a path between functions.
homotopy-from-funext : {f g : X → Y} → f ≡ g → f ~ g
homotopy-from-funext p = funExt⁻ p

-- ──────────────────────────────────────────────────────────────────────────
-- §1.6  The type of maps and the deformation as a 2-dimensional term
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, a homotopy H : f ~ g is literally a term of type
--   (x : X) → I → Y
-- with H x i0 = f x and H x i1 = g x (definitionally).
-- This is a 2-dimensional term: one dimension from X, one from I.

-- Explicit witness: the homotopy as a 2d term.
module ExplicitHomotopy
    {X : Type ℓ} {Y : Type ℓ'}
    (f g : X → Y)
    (H : f ~ g) where

  -- The underlying 2d function:
  asTwoD : X → I → Y
  asTwoD x i = H x i

  -- Boundary conditions hold definitionally:
  left-boundary : (x : X) → asTwoD x i0 ≡ f x
  left-boundary x = refl

  right-boundary : (x : X) → asTwoD x i1 ≡ g x
  right-boundary x = refl

  -- The path in function space (funext direction):
  asPath : f ≡ g
  asPath = funExt H

  -- Boundary conditions of the path:
  path-start : asPath i0 ≡ f
  path-start = refl

  path-end : asPath i1 ≡ g
  path-end = refl

{-
  What Cubical Agda demands here:
  - The interval I is a primitive, so a path p : a ≡ b is literally
    a function I → A; homotopies are therefore genuine 2-dimensional
    terms, not opaque proof-irrelevant witnesses.
  - funExt is a theorem proved by argument transposition: given
    H : (x : X) → I → Y, the term λ i x → H x i is a path in X → Y.
    In Coq + HoTT this requires a separate funext axiom.
  - Two homotopies H₁ H₂ : f ~ g are in general distinct inhabitants
    of the same type; their equality requires a 2-homotopy H₁ ~~ H₂.
    In Lean 4, Eq lives in Prop so H₁ and H₂ are automatically equal
    (proof irrelevance collapses the tower).
  - Contrast with Coq: homotopies are terms of type ∀ x, f x = g x,
    which is proof-relevant; but path computation (refl cases) requires
    the full J-rule, not the interval.
  - Contrast with Lean 4: funext holds as a theorem but all proofs of
    (f x = g x) are equal in Prop; the deformation is not tracked.
-}
