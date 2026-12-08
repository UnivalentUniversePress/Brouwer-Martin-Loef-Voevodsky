{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: TermPoint
  ======================
  "The pin marks a position in both simultaneously. Not by coincidence.
   Because the map is life-size and correctly oriented. The pin is the
   term a : A — a specific inhabitant of the type."
                                        — Tortoise, The Map and the Territory

  This file demands: explicit proof-relevant transport — given a path
  p : a ≡ b and a term u : P(a), we must construct a specific term of
  P(b). In Cubical Agda this is computational (transp), not merely
  assertable. The reflexivity witness is literally the constant function
  on the interval, not an opaque constructor.
-}

module Ch7.TermPoint where

open import Ch7.TypeSpace

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong
        ; transport; subst; substRefl
        ; J; JRefl
        ; funExt)
open import BMV.Foundations.Transport
  using (substComposite)

private
  variable
    ℓ ℓ' : Level
    A B   : Type ℓ
    a b c : A

-- ──────────────────────────────────────────────────────────────────────────
-- §2.1  The second correspondence: term ↔ point
-- ──────────────────────────────────────────────────────────────────────────

-- The second entry in the dictionary:
--
--   a : A  — a term      |   a point x ∈ X
--
-- A term is an inhabitant of a type. Under the bilateral correspondence,
-- it is a vertex (0-simplex) of the Kan complex corresponding to A.

-- The reflexivity witness refl_a is the constant path at a.
-- In Cubical Agda: refl = λ i → a — the function that ignores the interval.
-- Topological reading: the constant path γ : [0,1] → X, γ(t) = a for all t.

refl-is-constant-path : (a : A) → a ≡ a
refl-is-constant-path a = λ i → a

-- This is definitionally equal to the library refl:
refl-agrees : (a : A) → refl-is-constant-path a ≡ refl
refl-agrees a = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §2.2  Transport: parallel transport along a path
-- ──────────────────────────────────────────────────────────────────────────

-- Given a type family P : A → 𝒰 and a path p : a ≡ b in A,
-- transport^P(p) : P(a) → P(b) moves terms along the path.
--
-- Topological reading: P is a fibration over the space A.
-- The path p lifts to an action on fibres: parallel transport.

-- Transport along refl is the identity (up to a path):
transport-refl : {ℓ' : Level} {P : A → Type ℓ'} {x : A} (u : P x) → subst P refl u ≡ u
transport-refl {P = P} u = substRefl {B = P} u

-- Transport composes: transporting along p then q equals transporting
-- along the concatenated path p ∙ q.
transport-compose : {ℓ' : Level} {P : A → Type ℓ'} (p : a ≡ b) (q : b ≡ c) (u : P a)
                  → subst P (p ∙ q) u ≡ subst P q (subst P p u)
transport-compose p q u = substComposite _ p q u

-- ──────────────────────────────────────────────────────────────────────────
-- §2.3  The pin: a term marking a point in both worlds simultaneously
-- ──────────────────────────────────────────────────────────────────────────

-- Tortoise's pin: it marks a position on the floor-map and in the city
-- simultaneously. In type theory, a term a : A marks a point in the
-- "space" A. Moving a along a path p : a ≡ b is parallel transport.

-- We illustrate with a concrete dependent type: the type of paths from a
-- fixed basepoint. Moving along p : a ≡ b transports paths from the
-- basepoint-a fibre to the basepoint-b fibre.

-- The type family of paths from a fixed point x:
PathsFrom : {A : Type ℓ} (x : A) → A → Type ℓ
PathsFrom x y = x ≡ y

-- Transporting a path along itself: subst (PathsFrom x) p refl ≡ p
-- This says: the identity path at x, transported along p, lands at p.
-- (Proved by J: suffices to check when p = refl, where both sides are refl.)
transport-own-path : {A : Type ℓ} {x y : A} (p : x ≡ y)
                   → subst (PathsFrom x) p refl ≡ p
transport-own-path {x = x} p = J (λ y p → subst (PathsFrom x) p refl ≡ p)
                         (substRefl {B = PathsFrom x} refl)
                         p

-- ──────────────────────────────────────────────────────────────────────────
-- §2.4  Two routes, two transports
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles's realisation from the dialogue: two different paths p and q
-- from a to b give potentially different transport functions.
-- This is the first hint that paths are not trivial.

-- We state this as a type: given two paths, their transports are equal
-- only if the paths are related by a 2-path.
transport-depends-on-path : (P : A → Type ℓ')
                           → (p q : a ≡ b)
                           → p ≡ q  -- a 2-path
                           → (u : P a)
                           → subst P p u ≡ subst P q u
transport-depends-on-path P p q H u = cong (λ r → subst P r u) H

-- The converse (that equal transports imply equal paths) is false in general:
-- different paths can have the same transport for a specific P.
-- The independence of transport from path requires the full homotopy structure.

{-
  What Cubical Agda demands here:
  - Transport (subst) has computational content: subst P p u computes
    by running transp on the path p, giving an actual value in P b,
    not merely a proof of existence.
  - substRefl : subst P refl u ≡ u holds by computation (transp on
    a constant path is the identity), not by a separate axiom.
  - The J-rule is available as a theorem (not a primitive) in Cubical Agda,
    derived from the interval: J P d p = transport (P _ p) d, which
    reduces to d when p = refl.
  - Contrast with Coq: transport is a defined function via path_ind;
    substRefl requires explicit proof; the computational reduction is
    an axiom (or requires --universe-polymorphism tricks).
  - Contrast with Lean 4: subst exists but Eq is in Prop; all transports
    along paths are proof-irrelevant; transport-depends-on-path trivialises
    because all paths are equal in Lean 4's propositional equality.
-}
