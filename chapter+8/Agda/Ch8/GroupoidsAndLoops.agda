{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: GroupoidsAndLoops
  ================================
  "A groupoid — or h-groupoid, or type at h-level one — is a type A where
   for all x, y : A, the type x = y is a set."
                                    — Tortoise, The Spectrum of Sameness

  This file demands: that the loop space Ω(A, a) := (a ≡ a) be treated as a
  genuine type with group structure provable from path induction alone, and
  that the circle S¹ be recognised as a groupoid via isGroupoidS¹ — a proved
  theorem, not a postulate. The interval I gives all group laws computational
  content.
-}

module Ch8.GroupoidsAndLoops where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; isProp; isSet; isGroupoid; is2Groupoid
        ; cong)
open import BMV.Foundations.GroupoidLaws
  using ( lUnit; rUnit; assoc
        ; lCancel; rCancel)
open import BMV.Foundations.HLevels
  using ( isSet→isGroupoid
        ; isGroupoid→is2Groupoid
        ; isPropIsGroupoid)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.HITs.S1.Properties
  using (isGroupoidS¹)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §3.1  Groupoids: h-level 1
-- ──────────────────────────────────────────────────────────────────

-- isGroupoid A := ∀ x y : A, isSet (x ≡ y)
-- The identity types are sets: parallel paths may differ,
-- but paths between paths are all equal.

isGroupoid-spelled-out : Type ℓ → Type ℓ
isGroupoid-spelled-out A = (x y : A) → isSet (x ≡ y)

-- Every set is a groupoid (its identity types are propositions, hence sets):
set-is-groupoid : isSet A → isGroupoid A
set-is-groupoid = isSet→isGroupoid

-- Every groupoid is a 2-groupoid:
groupoid-is-2groupoid : isGroupoid A → is2Groupoid A
groupoid-is-2groupoid = isGroupoid→is2Groupoid

-- ──────────────────────────────────────────────────────────────────
-- §3.2  The loop space Ω(A, a) := (a ≡ a)
-- ──────────────────────────────────────────────────────────────────

-- The loop space at a basepoint: all loops from a to itself.
ΩType : (A : Type ℓ) → A → Type ℓ
ΩType A a = a ≡ a

-- Group structure on the loop space:

-- Identity: refl is the constant loop
loop-identity : (a : A) → ΩType A a
loop-identity a = refl

-- Multiplication: path concatenation
loop-mult : (a : A) → ΩType A a → ΩType A a → ΩType A a
loop-mult a p q = p ∙ q

-- Inverse: path reversal
loop-inv : (a : A) → ΩType A a → ΩType A a
loop-inv a p = sym p

-- Group laws: these are 2-paths (elements of the identity type of the loop space).
-- In Cubical Agda, lUnit and rUnit are definitional (from interval computation),
-- but the type theory exposes them as paths via the GroupoidLaws module.

-- Left unit: refl ∙ p ≡ p
loop-lUnit : {a : A} (p : ΩType A a) → refl ∙ p ≡ p
loop-lUnit p = sym (lUnit p)

-- Right unit: p ∙ refl ≡ p
loop-rUnit : {a : A} (p : ΩType A a) → p ∙ refl ≡ p
loop-rUnit p = sym (rUnit p)

-- Associativity: (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
-- Note: assoc in GroupoidLaws goes the other direction: p ∙ q ∙ r ≡ (p ∙ q) ∙ r
loop-assoc : {a : A} (p q r : ΩType A a) → p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
loop-assoc p q r = assoc p q r

-- Left inverse: sym p ∙ p ≡ refl
loop-lCancel : {a : A} (p : ΩType A a) → sym p ∙ p ≡ refl
loop-lCancel p = lCancel p

-- Right inverse: p ∙ sym p ≡ refl
loop-rCancel : {a : A} (p : ΩType A a) → p ∙ sym p ≡ refl
loop-rCancel p = rCancel p

-- ──────────────────────────────────────────────────────────────────
-- §3.3  The circle S¹ as a groupoid
-- ──────────────────────────────────────────────────────────────────

-- S¹ is a groupoid (h-level 1): its identity types are sets.
-- This is a PROVED theorem in Cubical Agda, not a postulate.
-- The proof uses encode-decode: π₁(S¹) = ℤ, so the path spaces are
-- either ℤ (at base ≡ base) or ⊥ (for distinct base points), both sets.

s¹-is-groupoid : isGroupoid S¹
s¹-is-groupoid = isGroupoidS¹

-- S¹ is NOT a set: the loop space at base has multiple elements.
-- (The winding number distinguishes loop, loop², loop³, ..., refl, ...)

-- The loop at base is a non-trivial element of the loop space:
the-loop : base ≡ base
the-loop = loop

-- ──────────────────────────────────────────────────────────────────
-- §3.4  The loop space of S¹ is a set (= ℤ)
-- ──────────────────────────────────────────────────────────────────

-- Since S¹ is a groupoid, its identity type at any pair of points is a set.
-- In particular, base ≡ base is a set (isomorphic to ℤ):
loop-space-is-set : isSet (base ≡ base)
loop-space-is-set = isGroupoidS¹ base base

-- ──────────────────────────────────────────────────────────────────
-- §3.5  The groupoid predicate is itself a proposition
-- ──────────────────────────────────────────────────────────────────

-- isProp (isGroupoid A): there is at most one proof that A is a groupoid.
groupoid-pred-is-prop : (A : Type ℓ) → isProp (isGroupoid A)
groupoid-pred-is-prop A = isPropIsGroupoid

{-
  What Cubical Agda demands here:
  - The loop space ΩType A a := (a ≡ a) is a genuine type; the group laws
    lUnit, rUnit, assoc, lCancel, rCancel are paths (2-paths in the groupoid)
    and must be proved, not assumed.
  - lUnit and rUnit are exported from BMV.Foundations.GroupoidLaws with
    the signatures: lUnit p : p ≡ refl ∙ p and rUnit p : p ≡ p ∙ refl.
    We use sym to get the more natural direction.
  - isGroupoidS¹ is a PROVED theorem (not a postulate): the encode-decode
    argument for π₁(S¹) = ℤ yields the h-level of all identity types of S¹.
  - is2Groupoid is in BMV.Foundations.Prelude (not HLevels).
  - Contrast with Coq: group laws follow from path_ind; isGroupoidS¹ is
    proved in the HoTT library; structurally the same. ✓
  - Contrast with Lean 4: the loop space lives in Prop; loop ≡ refl by
    proof irrelevance; the group structure on Ω(S¹, base) is trivial;
    the integer winding number cannot be constructed. ✗
-}
