{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: FunctionHomotopy
  ================================
  "A homotopy is a dependent function that, for each point x : X, assigns
   a path from f(x) to g(x) in Y. In Cubical Agda, a homotopy H : f ~ g is
   a function (x : X) → I → Y with H x i₀ = f(x) and H x i₁ = g(x)."
                                    — Tortoise & Crab, Escher's Labyrinth (The Fourth Gate)

  This file demands: that the type f ~ g be defined as a Π-type of path
  types (not as a quoted equivalence class), that funExt be proved as a
  theorem by argument transposition (not postulated as an axiom), that the
  groupoid structure of homotopies be established by pointwise lifting of
  the groupoid laws in Y, and that the tower of 2-homotopies / 3-homotopies
  be demonstrated as genuine types. This is the type-theoretic synthesis
  of the four gates: all four approaches give the same type, arrived at
  by four different paths.
-}

module Ch4.FunctionHomotopy where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isGroupoid
        ; funExt; funExt⁻
        ; isProp→isSet
        ; J; JRefl)
open import BMV.Foundations.HLevels
  using (isSetΠ; isGroupoidΠ; isPropΠ; isOfHLevelΠ)
open import BMV.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; lCancel; rCancel)
open import BMV.Functions.FunExtEquiv
  using (funExtEquiv; funExtIso)

open import Ch4.TopologicalSpaces
  using (_~_; _~~_; homotopy-refl; homotopy-sym; homotopy-trans
        ; funext-from-homotopy; homotopy-from-funext)

private
  variable
    ℓ ℓ' : Level
    X Y Z : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §4.1  The type-theoretic definition of homotopy (recap)
-- ──────────────────────────────────────────────────────────────────────────

-- The Fourth Gate's definition:
--   f ~ g  :≡  ∀ (x : X), f x ≡ g x
-- Already defined in Ch4.TopologicalSpaces; imported above.

-- The Crab's key observation: this is the same as a path in X → Y,
-- proved by argument transposition.

-- ──────────────────────────────────────────────────────────────────────────
-- §4.2  Function extensionality: a theorem, not an axiom
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, funExt is proved by transposing arguments.
-- Given H : f ~ g (i.e., (x : X) → I → Y with endpoints f x, g x),
-- define p : f ≡ g by p = λ i x → H x i.

-- The explicit proof:
funext-by-transposition : {f g : X → Y} → f ~ g → f ≡ g
funext-by-transposition H i x = H x i
-- At i = i0: (λ x → H x i0) = (λ x → f x) = f  ✓
-- At i = i1: (λ x → H x i1) = (λ x → g x) = g  ✓

-- This is exactly what Cubical Agda's funExt computes:
funext-agrees : {f g : X → Y} (H : f ~ g)
  → funext-by-transposition H ≡ funext-from-homotopy H
funext-agrees H = refl

-- The inverse: from a path p : f ≡ g, extract the homotopy.
-- p i is a function X → Y for each i; apply to x.
homotopy-by-application : {f g : X → Y} → f ≡ g → f ~ g
homotopy-by-application p x i = p i x

-- They are inverse to each other:
funext-roundtrip1 : {f g : X → Y} (H : f ~ g)
  → homotopy-by-application (funext-by-transposition H) ≡ H
funext-roundtrip1 H = refl

funext-roundtrip2 : {f g : X → Y} (p : f ≡ g)
  → funext-by-transposition (homotopy-by-application p) ≡ p
funext-roundtrip2 p = refl

-- The isomorphism is exact (definitional equality on both sides).
-- This is the Cubical advantage: no coherence proof needed.

-- ──────────────────────────────────────────────────────────────────────────
-- §4.3  The groupoid structure of homotopies
-- ──────────────────────────────────────────────────────────────────────────

-- The Tortoise: "The groupoid laws hold because they hold pointwise in Y,
-- and pointwise equality is homotopy — by function extensionality."

-- Composition of homotopies (already in TopologicalSpaces):
-- (H · K)(x) :≡ H(x) · K(x)   [pointwise path concatenation in Y]

-- Identity: the reflexivity homotopy is itself homotopic to itself.
homotopy-id : (f : X → Y) → homotopy-refl f ~~ homotopy-refl f
homotopy-id f x = refl

-- Inverse homotopy: sym pointwise.
homotopy-inv : {f g : X → Y} → f ~ g → g ~ f
homotopy-inv = homotopy-sym

-- Associativity law for homotopy composition:
-- (H · K) · L ≡ H · (K · L)
-- Proof: apply assoc pointwise, then funExt.
-- assoc p q r : p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r, so sym gives the direction we need.
homotopy-assoc : {f g h k : X → Y}
  → (H : f ~ g) (K : g ~ h) (L : h ~ k)
  → homotopy-trans (homotopy-trans H K) L ≡ homotopy-trans H (homotopy-trans K L)
homotopy-assoc H K L = funExt (λ x → sym (assoc (H x) (K x) (L x)))

-- Left cancellation: sym H · H ≡ refl
homotopy-left-cancel : {f g : X → Y} (H : f ~ g)
  → homotopy-trans (homotopy-sym H) H ≡ homotopy-refl g
homotopy-left-cancel H = funExt (λ x → lCancel (H x))

-- Right cancellation: H · sym H ≡ refl
homotopy-right-cancel : {f g : X → Y} (H : f ~ g)
  → homotopy-trans H (homotopy-sym H) ≡ homotopy-refl f
homotopy-right-cancel H = funExt (λ x → rCancel (H x))

-- ──────────────────────────────────────────────────────────────────────────
-- §4.4  The h-level tower for function spaces
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "This is not a regress. Each step uses something from the
-- previous level."

-- If Y is a groupoid, the function space X → Y is a groupoid:
-- (because isGroupoidΠ : (∀ x → isGroupoid (B x)) → isGroupoid (∀ x → B x))
functionSpace-isGroupoid : isGroupoid Y → isGroupoid (X → Y)
functionSpace-isGroupoid grpY = isGroupoidΠ (λ _ → grpY)

-- If Y is a set, the homotopy type f ~ g is a proposition:
homotopy-isProp-if-set : isSet Y → {f g : X → Y} → isProp (f ~ g)
homotopy-isProp-if-set setY {f} {g} = isPropΠ (λ x → setY (f x) (g x))

-- If Y is a groupoid, the homotopy type f ~ g is a set:
-- This uses isSetΠ (since paths in a groupoid form a set).
homotopy-isSet-if-groupoid : isGroupoid Y → {f g : X → Y} → isSet (f ~ g)
homotopy-isSet-if-groupoid grpY {f} {g} = isSetΠ (λ x → grpY (f x) (g x))

-- ──────────────────────────────────────────────────────────────────────────
-- §4.5  2-homotopies: the tower continues
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "Two homotopies H₁ and H₂ from f to g can themselves be related
-- by a homotopy — a homotopy between homotopies. A 2-homotopy."

-- _~~_ is already defined in TopologicalSpaces.
-- A 2-homotopy α : H ~~ K assigns to each x a path H x ≡ K x.

-- 2-homotopies form a groupoid (if Y is one level higher):

-- Reflexivity:
2homotopy-refl : {f g : X → Y} (H : f ~ g) → H ~~ H
2homotopy-refl H x = refl

-- Symmetry:
2homotopy-sym : {f g : X → Y} {H K : f ~ g} → H ~~ K → K ~~ H
2homotopy-sym α x = sym (α x)

-- Transitivity:
2homotopy-trans : {f g : X → Y} {H K L : f ~ g} → H ~~ K → K ~~ L → H ~~ L
2homotopy-trans α β x = α x ∙ β x

-- The 2-homotopy type converts to/from paths between homotopies:
2homotopy-to-path : {f g : X → Y} {H K : f ~ g} → H ~~ K → H ≡ K
2homotopy-to-path α = funExt α

2homotopy-from-path : {f g : X → Y} {H K : f ~ g} → H ≡ K → H ~~ K
2homotopy-from-path p = funExt⁻ p

-- ──────────────────────────────────────────────────────────────────────────
-- §4.6  The Crab's synthesis: four approaches, one type
-- ──────────────────────────────────────────────────────────────────────────

-- The Crab holds up four fingers and announces the structure.

-- Approach 1 (point-set): A homotopy H : [0,1] → (X → Y) is a
--   continuous 2-parameter family. In type theory: H : I → (X → Y).
-- Approach 2 (algebraic): The homotopy class [H] lives in π₀ of the
--   path space. In type theory: ∥ f ~ g ∥₀.
-- Approach 3 (categorical): η : F ⇒ G in [X, Y] (functor category).
--   In type theory: a natural transformation = an element of f ~ g.
-- Approach 4 (type-theoretic): f ~ g :≡ ∀ x, f x ≡ g x.

-- All four describe the same type. Their agreement is the theorem:
--   (f ~ g) ≃ (f ≡ g)     [by funExt, proved by transposition]

-- The equivalence (Cubical Agda: a theorem, not an axiom):
open import BMV.Foundations.Isomorphism using (isoToEquiv)
open import BMV.Foundations.Equiv using (_≃_)

funext-equiv : {f g : X → Y} → (f ~ g) ≃ (f ≡ g)
funext-equiv {f = f} {g = g} = isoToEquiv (funExtIso {f = f} {g = g})

-- Univalence is a theorem in Cubical Agda (not an axiom):
-- Here funExtEquiv demonstrates this at the level of function spaces.
-- The path f ≡ g (in X → Y) is literally the same as f ~ g,
-- witnessed by argument transposition.

-- ──────────────────────────────────────────────────────────────────────────
-- §4.7  The tower: forward reference to π₁(S¹)
-- ──────────────────────────────────────────────────────────────────────────

-- The Crab: "π₁(S¹) ≅ ℤ. Walking around the circle is the same as counting."
-- This will be proved in Chapter 5 using the universal property of S¹ and
-- the path structure of types — exactly the machinery built here.

-- Preview: the fundamental group is defined as paths in a pointed type.
module FundamentalGroupPreview where
  open import BMV.Foundations.Pointed.Base using (Pointed; pt)
  open import BMV.HITs.S1.Base using (S¹; base; loop)

  -- The loop space at the basepoint of S¹:
  Ω-S¹ : Type ℓ-zero
  Ω-S¹ = base ≡ base

  -- The generator: loop : base ≡ base in S¹.
  generator : Ω-S¹
  generator = loop

  -- π₁(S¹) ≅ ℤ will be proved by showing the winding number map
  -- S¹ → ℤ is an equivalence. The proof uses only the universal
  -- property of S¹ and the groupoid structure of paths.

{-
  What Cubical Agda demands here:
  - funExt is a theorem: given H : f ~ g, the path λ i x → H x i is
    well-typed because I is a primitive and paths are functions I → Y.
    The two roundtrip proofs are definitional (refl), not merely
    propositional — this is unavailable in Coq or Lean 4.
  - The groupoid laws for homotopy (assoc, lCancel, rCancel) are proved
    by funExt applied to the corresponding laws in Y. This requires
    funExt to be a theorem so the proof has computational content.
  - The tower of 2-homotopies is genuine: _~~_ is a type, its inhabitants
    are distinct, and their equality requires a 3-path. The tower
    continues by induction, with no truncation unless requested.
  - The equivalence (f ~ g) ≃ (f ≡ g) (the funext equivalence) is proved
    using isoToEquiv — which in Cubical Agda is a theorem, since it uses
    the interval to show both directions are inverse. In Coq, this
    requires the univalence axiom. In Lean 4, f ~ g and f ≡ g are
    equal in Prop, so there is nothing to prove.
  - Contrast with Coq + HoTT: funext is an axiom; the roundtrip equations
    are propositional equalities, not definitional ones. Proof terms have
    the right types but different computational behaviour.
  - Contrast with Lean 4: f ~ g lives in Prop (since = lives in Prop),
    so all homotopies are equal and the tower collapses at the first floor.
    The Mole's position is built in definitionally.
-}
