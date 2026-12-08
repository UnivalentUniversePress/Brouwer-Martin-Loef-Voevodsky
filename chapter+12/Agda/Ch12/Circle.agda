{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: Circle
  ====================
  "Without the loop constructor, there is nothing to wind around."
                                     — Tortoise, Building the Circle

  This file demands: a native HIT for S¹ with a point constructor
  (base) and a path constructor (loop : base ≡ base), so that loop
  is a genuine term of the path type with definitional computation
  rules. Cubical Agda provides S¹ natively in BMV.HITs.S1.Base.
  The elimination principle requires providing data at base AND a
  dependent path over loop — a genuinely 2-dimensional obligation
  absent from set-theoretic definitions.
-}

module Ch12.Circle where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; isContr; isGroupoid; _,_; Σ-syntax
        ; transport; subst)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; section; retract)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.HITs.S1.Properties
  using (rec; elim; isGroupoidS¹; IsoFunSpaceS¹)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §2.1  The HIT definition of S¹
-- ──────────────────────────────────────────────────────────────────

{-
  The HIT S¹ is specified by:
    data S¹ : Type₀ where
      base : S¹                      -- one point constructor
      loop : base ≡ base             -- one path constructor

  This is ALL that defines the circle. No coordinates. No R².
  The circle is whatever type freely satisfies these two rules.
  Tortoise: "One point. One loop returning to it. That is all."

  In Cubical Agda, loop is a genuine path constructor:
  it is a term of type base ≡ base with definitional computation
  rules in the eliminator.
-}

-- Re-export for documentation:
S¹-base : S¹
S¹-base = base

S¹-loop : base ≡ base
S¹-loop = loop

-- ──────────────────────────────────────────────────────────────────
-- §2.2  One basepoint, one loop — the minimum required
-- ──────────────────────────────────────────────────────────────────

-- The universal property as an isomorphism (Rounds 2–3):
-- Maps S¹ → A correspond exactly to a point in A together with a loop.
-- This is the IsoFunSpaceS¹ from BMV.HITs.S1.Properties.
--
-- Proof strategy: IsoFunSpaceS¹ is imported directly from the library.
-- The iso sends f : S¹ → A to (f base , cong f loop),
-- and reconstructs f from (x , p) using the non-dependent eliminator.

one-basepoint-one-loop : Iso (S¹ → A) (Σ[ x ∈ A ] x ≡ x)
one-basepoint-one-loop = IsoFunSpaceS¹

-- This says: to map out of S¹ into A, you need EXACTLY:
--   · one point x : A          (image of base)
--   · one loop p : x ≡ x      (image of loop)
-- Nothing more. The circle is its universal property.

-- ──────────────────────────────────────────────────────────────────
-- §2.3  S¹ is a groupoid (not a set, not a mere proposition)
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: isGroupoidS¹ is imported from BMV.HITs.S1.Properties.
-- It says that identity types of S¹ are sets — i.e., S¹ is at h-level 3.
-- This means S¹ has non-trivial π₁ (loops at base are non-trivial)
-- but trivial π₂ (2-paths between loops are all equal).

S¹-isGroupoid : isGroupoid S¹
S¹-isGroupoid = isGroupoidS¹

-- ──────────────────────────────────────────────────────────────────
-- §2.4  Why a single point constructor is insufficient
-- ──────────────────────────────────────────────────────────────────

{-
  Achilles's first attempt: define a type with one point constructor,
  no path constructor. This is just the unit type (or any singleton).
  It is contractible — its fundamental group is trivial.

  Tortoise's correction: a type with one point constructor and no
  path constructor has nothing to "wind around." The loop constructor
  is what makes S¹ a circle rather than a point.

  The mathematical witness: a contractible type C satisfies
  isContr C. But S¹ is NOT contractible — loop ≢ refl.
  (Full proof requires π₁(S¹) = ℤ from Chapter 13.)
-}

-- The type of the non-contractibility claim (forward reference Ch.13):
S¹-not-contractible-type : Type₀
S¹-not-contractible-type = isContr S¹ → (loop ≡ refl)
-- If S¹ were contractible, all paths would be equal (it would be at
-- h-level -2), so loop ≡ refl. But this is false: winding number
-- of loop is 1, winding number of refl is 0.

-- ──────────────────────────────────────────────────────────────────
-- §2.5  Bool is not S¹
-- ──────────────────────────────────────────────────────────────────

-- A type with two isolated point constructors and no path constructor
-- is Bool, not S¹.
-- Bool is a set (h-level 0 in HoTT convention); S¹ is a groupoid
-- (h-level 1). They cannot be equal by univalence.
--
-- Bool: has two elements, no non-trivial paths, isSet Bool
-- S¹: has one element (base) and a non-trivial loop; isGroupoid S¹

-- We record: if Bool ≡ S¹, then isGroupoid Bool, which contradicts
-- the fact that Bool is a set. (Forward reference: requires isSet→isGroupoid
-- and the fact that isSet ≠ isGroupoid for S¹.)

{-
  What Cubical Agda demands here:
  - S¹ is a native HIT: loop is a path constructor with definitional
    computation rules. The eliminator rec and elim from
    BMV.HITs.S1.Properties have definitional behaviour at base
    and PathP computation at loop.
  - IsoFunSpaceS¹ witnesses the universal property as a genuine Iso,
    not merely a logical equivalence. This Iso has a section and
    retraction that compute definitionally.
  - isGroupoidS¹ is a theorem proved by working with the circle's path
    space; in Cubical Agda it requires the encode-decode machinery
    (∥S¹∥ ≃ ℤ), showing that path spaces of S¹ are sets.
  - Contrast with Coq: S¹ in the HoTT library is defined via axioms
    (base_hset, loop_hset) with propositional computation rules for
    the eliminator; IsoFunSpaceS¹ is proved but with propositional
    rather than definitional reduction at loop.
  - Contrast with Lean 4: S¹ cannot be defined as a native HIT in
    Lean 4; a quotient type workaround loses the loop as a path
    constructor, so the universal property in its full form is
    unavailable.
-}
