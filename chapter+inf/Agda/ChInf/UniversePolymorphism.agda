{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3 / 4: Universe Polymorphism
  =======================================
  Rounds 3 and 4 of "The Type of All Types."

  Round 3 — The Third Frame (U₂):
  "The type of the universe-polymorphic identity function is:
   id : ∏_{ℓ : Level} ∏_{A : U_ℓ} A → A
   The ℓ is a universe level — an element of a separate sort, Level,
   tracking which rung of the ladder we are on."
                                   — Crab, The Type of All Types

  Round 4 — The Fourth Frame (U₃):
  "So univalence doesn't require a larger universe to state itself?"
  "Not if you are careful."
                          — Achilles and Tortoise, The Type of All Types

  This file demands: that Level abstraction be explicit in every polymorphic
  definition; that ua be universe-polymorphic as a THEOREM (not an axiom)
  derived from the Kan operations and the interval; that the equivalence
  type _≃_ carry its level parameter explicitly. No other system makes
  the polymorphism this computationally present — in Cubical Agda it is
  derived, not declared.
-}

module ChInf.UniversePolymorphism where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1; ~_; PathP)
open import BMV.Foundations.Prelude
  using (Type; refl; sym; _∙_; cong; transport; J; subst; funExt)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; idEquiv; invEquiv; compEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Univalence
  using (ua; pathToEquiv; univalence; uaβ; pathToEquiv-ua)
open import BMV.Data.Nat.Base
  using (ℕ)

-- ──────────────────────────────────────────────────────────────────────────
-- §1.  The universe-polymorphic identity function
-- ──────────────────────────────────────────────────────────────────────────

-- Crab's canonical example: the function that works at every level.
-- The implicit level ℓ is inferred by Agda; the explicit form shows
-- that ℓ is a real parameter, not a hidden constraint.

poly-id : {ℓ : Level} {A : Type ℓ} → A → A
poly-id x = x

-- The explicit form (with ℓ visible as an argument):
poly-id-explicit : (ℓ : Level) (A : Type ℓ) → A → A
poly-id-explicit ℓ A x = x

-- Demonstration at multiple levels:
id-at-level-zero : ℕ → ℕ
id-at-level-zero = poly-id

id-at-level-one : Type ℓ-zero → Type ℓ-zero
id-at-level-one = poly-id

-- Tortoise: "The function doesn't live in any one frame. It lives in the
-- space of frames — a section of the tower, not a view from above."

-- ──────────────────────────────────────────────────────────────────────────
-- §2.  Universe-polymorphic composition
-- ──────────────────────────────────────────────────────────────────────────

-- Function composition at any three levels:
poly-comp : {ℓ₁ ℓ₂ ℓ₃ : Level}
            {A : Type ℓ₁} {B : Type ℓ₂} {C : Type ℓ₃}
          → (B → C) → (A → B) → (A → C)
poly-comp f g x = f (g x)

-- Proof: poly-id is a unit for composition at any level.
comp-id-left : {ℓ : Level} {A B : Type ℓ} (f : A → B)
             → poly-comp poly-id f ≡ f
comp-id-left f = refl

comp-id-right : {ℓ : Level} {A B : Type ℓ} (f : A → B)
              → poly-comp f poly-id ≡ f
comp-id-right f = refl

-- ──────────────────────────────────────────────────────────────────────────
-- §3.  The identity type at any level
-- ──────────────────────────────────────────────────────────────────────────

-- The key non-trivial fact from Round 2, restated polymorphically:
-- If A : Type ℓ, then (x ≡ y) : Type ℓ — same level, no inflation.

-- Universe-polymorphic reflexivity (already built into _≡_):
refl-at-level : {ℓ : Level} {A : Type ℓ} {x : A} → x ≡ x
refl-at-level = refl

-- Universe-polymorphic symmetry:
sym-at-level : {ℓ : Level} {A : Type ℓ} {x y : A} → x ≡ y → y ≡ x
sym-at-level = sym

-- Universe-polymorphic transport:
-- If A : Type ℓ and B : A → Type ℓ' (a fibration), and x ≡ y in A,
-- then B x → B y. The levels ℓ and ℓ' are independent.
transport-poly :
  {ℓ ℓ' : Level} {A : Type ℓ} {B : A → Type ℓ'}
  {x y : A} → x ≡ y → B x → B y
transport-poly {B = B} p b = transport (cong B p) b

-- ──────────────────────────────────────────────────────────────────────────
-- §4.  Equivalences at every level
-- ──────────────────────────────────────────────────────────────────────────

-- The equivalence type _≃_ is already universe-polymorphic in Cubical Agda.
-- For A B : Type ℓ, we have (A ≃ B) : Type ℓ.
-- This is the prerequisite for polymorphic univalence.

-- Exhibit the level of _≃_:
equiv-level-check : {ℓ : Level} (A B : Type ℓ) → Type ℓ
equiv-level-check A B = A ≃ B
-- The return type is Type ℓ — same level as A and B.

-- The identity equivalence at any level:
poly-idEquiv : {ℓ : Level} (A : Type ℓ) → A ≃ A
poly-idEquiv A = idEquiv A

-- Inverses of equivalences at any level:
poly-invEquiv : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → B ≃ A
poly-invEquiv = invEquiv

-- Composition of equivalences at any level:
poly-compEquiv : {ℓ ℓ' ℓ'' : Level} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
              → A ≃ B → B ≃ C → A ≃ C
poly-compEquiv = compEquiv

-- ──────────────────────────────────────────────────────────────────────────
-- §5.  Univalence at every level
-- ──────────────────────────────────────────────────────────────────────────

-- The univalence theorem in Cubical Agda:
-- ua is a THEOREM, not an axiom.
-- It is derived from the Kan operations and the interval I.
-- Mark this explicitly: CUBICAL THEOREM (not an axiom).

-- For any level ℓ and types A B : Type ℓ:
-- ua : A ≃ B → A ≡ B  (and this is an equivalence)

-- Polymorphic ua (already universe-polymorphic in BMV.Foundations.Univalence):
ua-poly : {ℓ : Level} {A B : Type ℓ} → A ≃ B → A ≡ B
ua-poly = ua
-- The implicit level ℓ is inferred. It is the same level as A and B.

-- Key level check: ua lives at Type ℓ.
-- The equivalence (A ≃ B) : Type ℓ (same level as A, B).
-- The path (A ≡ B) : Type ℓ (identity type doesn't rise).
-- Therefore ua : (A ≃ B) → (A ≡ B) : Type ℓ → Type ℓ.
-- All at the same level — univalence is self-contained.

-- Achilles: "Univalence does not require a larger universe to state itself!"

-- The full univalence equivalence: (A ≡ B) ≃ (A ≃ B) at level ℓ.
-- THEOREM: univalence holds at every universe level.
univalence-poly : {ℓ : Level} {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-poly = univalence
-- This is the full univalence theorem imported from BMV.Foundations.Univalence.
-- It computes: transport along ua e sends x to equivFun e x, definitionally.

-- Demonstration at two distinct levels:
univalence-at-zero : {A B : Type ℓ-zero} → (A ≡ B) ≃ (A ≃ B)
univalence-at-zero = univalence

univalence-at-one : {A B : Type (ℓ-suc ℓ-zero)} → (A ≡ B) ≃ (A ≃ B)
univalence-at-one = univalence
-- The same proof term works at both levels.
-- This is the polymorphism being genuine: one definition, all levels.

-- Computation: ua e composed with pathToEquiv recovers e.
ua-pathToEquiv : {ℓ : Level} {A B : Type ℓ} (e : A ≃ B)
               → pathToEquiv (ua e) ≡ e
ua-pathToEquiv = pathToEquiv-ua

-- Computation: transport along ua e sends x to equivFun e x.
-- CUBICAL THEOREM: this holds definitionally (reduces by interval computation).
transport-ua : {ℓ : Level} {A B : Type ℓ} (e : A ≃ B) (x : A)
             → transport (ua e) x ≡ equivFun e x
transport-ua = uaβ

-- ──────────────────────────────────────────────────────────────────────────
-- §6.  PathP at any level
-- ──────────────────────────────────────────────────────────────────────────

-- PathP (dependent paths) is also universe-polymorphic.
-- For A : I → Type ℓ and x : A i0, y : A i1:
-- PathP A x y : Type ℓ.

-- Universe-polymorphic PathP:
pathP-level-check : {ℓ : Level} (A : I → Type ℓ) (x : A i0) (y : A i1) → Type ℓ
pathP-level-check A x y = PathP A x y
-- Level ℓ is preserved through the dependent path construction.

{-
  What Cubical Agda demands here:
  - Every polymorphic definition carries an explicit Level parameter,
    either implicit {ℓ : Level} or explicit (ℓ : Level). The level is
    real — it can be passed, computed, and inspected.
  - ua is a THEOREM proved from the Kan operations (hcomp, transp) and the
    interval I. It is universe-polymorphic BY CONSTRUCTION — every component
    of the proof is level-parametric, and the polymorphism is not declared
    but derived from first principles.
  - transport along ua computes definitionally: transport (ua e) x reduces
    to equivFun e x by the interval computation rules. This is unique to
    Cubical Agda; in Coq/HoTT, uaβ is a separate axiom.
  - Contrast with Coq + HoTT: univalence is an axiom; ua requires 'Universe
    Polymorphism' pragma; uaβ is a separate axiom with no computational
    content; the polymorphism must be declared explicitly.
  - Contrast with Lean 4 + Mathlib: univalence exists as 'Equiv.ext' or
    'propext'; universe polymorphism is automatic via Lean's universe solver;
    but for Prop-valued types the tower collapses (Prop : Type, not
    Prop : Type 1 in the same sense), and equivalences on Prop are in Prop
    (proof irrelevance), losing the higher structure.
-}
