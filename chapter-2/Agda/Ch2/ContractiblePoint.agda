{-# OPTIONS --cubical --safe #-}

{-
  Challenge: Contractibility of the Unit Type
  ============================================
  "A contractible space is one where every point can be connected to
   the center — and the connection is unique. Not unique in the sense
   of 'there happens to be only one path I have found,' but unique in
   the deep sense: any two paths between the same pair of points are
   themselves connected..."
                                          — Path, The Unique Point

  This file demands: an explicit pair (center, path-family) as a
  computational term. The path c ≡ x is a genuine function I → A
  from the cubical interval — not merely asserted to exist.
  Cubical Agda makes contractibility computable, not axiomatic.
-}

module Ch2.ContractiblePoint where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_)

open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_
        ; isContr; isProp; isSet
        ; isContr→isProp; isPropIsContr
        ; isContrSingl
        ; singl
        ; _,_; Σ; fst; snd)

open import BMV.Data.Unit.Base
  using (Unit; tt)

open import BMV.Data.Unit.Properties
  using (isContrUnit)
  -- isContrUnit : isContr Unit
  -- Library proof: the center is tt, and for every x : Unit,
  -- since Unit has only one constructor, refl witnesses tt ≡ x.

-- ──────────────────────────────────────────────────────────────────
-- §1  Unpacking contractibility
-- ──────────────────────────────────────────────────────────────────

-- isContr A = Σ[ c ∈ A ] ((x : A) → c ≡ x)
-- This is a Σ-type, not a propositional assertion.
-- The center c : A is a first-class term.
-- The path family p : (x : A) → c ≡ x assigns to every element x
-- an explicit path c ≡ x in the cubical sense: a function I → A.

-- Expose the center and path family of a contractible type:
contr-center : {ℓ : Level} {A : Type ℓ} → isContr A → A
contr-center (c , _) = c

contr-paths : {ℓ : Level} {A : Type ℓ} → (h : isContr A) → (x : A) → fst h ≡ x
contr-paths (_ , p) x = p x

-- ──────────────────────────────────────────────────────────────────
-- §2  The canonical example: Unit is contractible
-- ──────────────────────────────────────────────────────────────────

-- We re-export and demonstrate the library proof:
--   isContrUnit : isContr Unit
-- Center: tt
-- Path family: for any x : Unit, since x must be tt, refl suffices.

-- Manual proof for pedagogical clarity (with a different name):
isContrUnit-explicit : isContr Unit
isContrUnit-explicit = tt , (λ _ → refl)
-- In Cubical Agda, λ _ → refl is a function of type Unit → (tt ≡ _).
-- The wildcard _ binds a term of Unit; since the only element of Unit
-- is tt, the path tt ≡ tt = refl is the unique witness.
-- This is a genuine computation: no case analysis required.

-- ──────────────────────────────────────────────────────────────────
-- §3  Contractibility implies every element equals every other
-- ──────────────────────────────────────────────────────────────────

-- Path describes: "any two paths between the same pair of points
-- are themselves connected." In a contractible type, any two elements
-- are connected — via the center.
contr-all-equal : {ℓ : Level} {A : Type ℓ} → isContr A → (x y : A) → x ≡ y
contr-all-equal (c , p) x y = sym (p x) ∙ p y
-- Proof strategy: go from x to c via sym (p x), then from c to y
-- via p y. The composition sym (p x) ∙ p y is a valid cubical path
-- because ∙ is definitionally associative in the cubical model.

-- ──────────────────────────────────────────────────────────────────
-- §4  Contractibility implies isProp
-- ──────────────────────────────────────────────────────────────────

-- A contractible type sits below the h-level of a mere proposition:
-- isContr A → isProp A (h-level -2 lifts to h-level -1).
-- This is already proved in the library as isContr→isProp.
-- We note it explicitly here:
contrIsProp : {ℓ : Level} {A : Type ℓ} → isContr A → isProp A
contrIsProp = isContr→isProp

-- ──────────────────────────────────────────────────────────────────
-- §5  The singl type: a contractible type built from a point
-- ──────────────────────────────────────────────────────────────────

-- Type describes: "every element is connected to the center by a
-- proof of identity — and that proof is unique."
-- The singl type captures this: singl a = Σ[ x ∈ A ] (a ≡ x)
-- It is contractible: the center is (a, refl), and every (x, p)
-- is connected to it by the path p.
-- This is Contractibility of Singletons (a fundamental fact in HoTT).

-- The library provides: isContrSingl : (a : A) → isContr (singl a)
-- We record it here as the type-theoretic form of Type's speech:
singl-is-contr : {ℓ : Level} {A : Type ℓ} (a : A) → isContr (singl a)
singl-is-contr = isContrSingl
-- singl a = Σ[ x ∈ A ] (a ≡ x) is contractible with center (a, refl).
-- Every element (x, p) is connected to (a, refl) by the path p,
-- which is itself a path in A — a cubical function I → A.

-- ──────────────────────────────────────────────────────────────────
-- §6  Contractibility of isContr itself
-- ──────────────────────────────────────────────────────────────────

-- The concept of contractibility has no room for two genuinely
-- different proofs: isPropIsContr : isProp (isContr A).
-- If A is contractible, any two proofs of isContr A are equal.
-- This is the Tower's collapse at h-level -2:
-- the notion of "contractible" is itself at h-level -1.

isContr-is-prop : {ℓ : Level} {A : Type ℓ} → isProp (isContr A)
isContr-is-prop = isPropIsContr

{-
  What Cubical Agda demands here:
  - isContr A = Σ[ c ∈ A ] ((x : A) → c ≡ x) is a genuine Σ-type;
    the center and the path family are first-class computational terms.
  - The path c ≡ x is a function I → A from the cubical interval;
    refl is λ i → a, and sym p is λ i → p (~ i) — definitions, not axioms.
  - contr-all-equal uses path concatenation (∙) which is definitionally
    correct in the cubical model; no coherence obligation arises.
  - Univalence is a theorem here (not an axiom); it is not needed for
    contractibility itself, but the cubical model that makes paths
    computational is the same model that proves univalence.
  - Contrast with Coq/HoTT: Contr is also proof-relevant, but paths
    are inductive terms; the proof that any two contractions are equal
    requires the axiom (or theorem) of function extensionality.
  - Contrast with Lean 4: IsContr lives in Prop; the path h.1 = x is
    proof-irrelevant; the tower collapses at level 1. The contractibility
    of singletons is trivially true but carries no computational content.
-}
