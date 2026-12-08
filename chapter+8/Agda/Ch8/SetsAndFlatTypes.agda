{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: SetsAndFlatTypes
  ==============================
  "A set — an h-set, a type at h-level zero — is a type where all parallel
   paths between any two points are themselves equal."
                                    — Tortoise, The Spectrum of Sameness

  This file demands: that isSet be defined as a genuine Π-type asserting
  that all path spaces are propositions; that the Uniqueness of Identity
  Proofs (UIP) be stated but NOT assumed globally (Cubical Agda does not
  prove UIP — it requires an explicit hypothesis); and that the Mole's world
  be characterised as a module parameter, not a global axiom.
-}

module Ch8.SetsAndFlatTypes where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; isProp; isSet
        ; isProp→isSet; isPropIsProp; isPropIsContr
        ; isContr→isProp)
open import BMV.Foundations.HLevels
  using ( isPropIsSet; isSet→isGroupoid
        ; isOfHLevelSuc)
open import BMV.Data.Bool.Base
  using (Bool; true; false)
open import BMV.Data.Bool.Properties
  using (isSetBool)
open import BMV.Data.Nat.Base
  using (ℕ)
open import BMV.Data.Nat.Properties
  using (isSetℕ)
open import BMV.Axiom.UniquenessOfIdentity
  using (UIP; UIP→isSet; isSet→UIP)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §2.1  Sets (h-level 0): flat, discrete types
-- ──────────────────────────────────────────────────────────────────

-- isSet A := ∀ x y : A, isProp (x ≡ y)
-- All parallel paths are equal; proofs of equality carry no information.

isSet-spelled-out : Type ℓ → Type ℓ
isSet-spelled-out A = (x y : A) → (p q : x ≡ y) → p ≡ q

-- Bool is a set: any two proofs of (true ≡ true) are equal, etc.
bool-is-set : isSet Bool
bool-is-set = isSetBool

-- ℕ is a set: equality of natural numbers is decidable, so proof-irrelevant.
nat-is-set : isSet ℕ
nat-is-set = isSetℕ

-- ──────────────────────────────────────────────────────────────────
-- §2.2  UIP: the Mole's Principle
-- ──────────────────────────────────────────────────────────────────

-- UIP A asserts that all identity proofs are equal:
-- UIP A := ∀ x y : A, ∀ p q : x ≡ y, p ≡ q
-- This is equivalent to isSet A.

-- UIP implies isSet (trivially from the definition):
UIP-implies-isSet : UIP A → isSet A
UIP-implies-isSet = UIP→isSet

-- isSet implies UIP:
isSet-implies-UIP : isSet A → UIP A
isSet-implies-UIP = isSet→UIP

-- ──────────────────────────────────────────────────────────────────
-- §2.3  The Mole's World: universal UIP
-- ──────────────────────────────────────────────────────────────────

-- Under the assumption that ALL types satisfy UIP, the tower above
-- level 0 collapses: every identity type becomes a proposition.
-- This is NOT assumed globally in Cubical Agda — it is a module parameter.

module MolesWorld (UIPUniversal : (B : Type ℓ) → UIP B) where

  -- Under universal UIP, every type is a set:
  every-type-is-set : (B : Type ℓ) → isSet B
  every-type-is-set B = UIP-implies-isSet (UIPUniversal B)

  -- Under universal UIP, every identity type is a proposition:
  identity-type-is-prop : {B : Type ℓ} (x y : B) → isProp (x ≡ y)
  identity-type-is-prop x y = every-type-is-set _ x y

  -- The "second floor" (homotopies between paths) is trivially trivial:
  -- any H K : p ≡ q must be equal, because p ≡ q is a proposition.
  second-floor-trivial : {B : Type ℓ} {x y : B} {p q : x ≡ y}
                       → (H K : p ≡ q) → H ≡ K
  second-floor-trivial {p = p} {q = q} H K =
    identity-type-is-prop p q H K

-- ──────────────────────────────────────────────────────────────────
-- §2.4  The cost of flatness: loops disappear under UIP
-- ──────────────────────────────────────────────────────────────────

-- Under universal UIP, the circle S¹ would be a set.
-- Its loop space at base would be a proposition: every loop equals refl.
-- We CANNOT prove this globally in Cubical Agda (it would contradict S¹).
-- We merely state what MolesWorld implies for S¹:

module MolesS¹ where
  open import BMV.HITs.S1.Base using (S¹; base; loop)

  -- Under universal UIP (at ℓ-zero), S¹ is a set:
  S¹-is-set-under-UIP : (UIPUniversal : (B : Type ℓ-zero) → UIP B) → isSet S¹
  S¹-is-set-under-UIP UIPUniversal =
    MolesWorld.every-type-is-set {ℓ = ℓ-zero} UIPUniversal S¹

  -- Under universal UIP, the loop space at base is a proposition.
  loop-space-is-prop : (UIPUniversal : (B : Type ℓ-zero) → UIP B)
                     → isProp (base ≡ base)
  loop-space-is-prop UIPUniversal = S¹-is-set-under-UIP UIPUniversal base base

  -- In particular, loop ≡ refl under universal UIP.
  loop-equals-refl : (UIPUniversal : (B : Type ℓ-zero) → UIP B) → loop ≡ refl
  loop-equals-refl UIPUniversal = loop-space-is-prop UIPUniversal loop refl

-- ──────────────────────────────────────────────────────────────────
-- §2.5  isProp (isSet A): the flatness predicate is itself flat
-- ──────────────────────────────────────────────────────────────────

-- There is at most one proof that A is a set.
set-pred-is-prop : (A : Type ℓ) → isProp (isSet A)
set-pred-is-prop A = isPropIsSet

{-
  What Cubical Agda demands here:
  - isSet is defined as a nested Π-type over identity types; the type
    checker enforces that we actually provide proofs of isProp (x ≡ y)
    for all x, y — not just assert their existence.
  - UIP is NOT a theorem in Cubical Agda: the module MolesWorld must take
    it as a hypothesis; the type checker refuses to construct a global proof.
    Under MolesWorld, the consequences are derivable, but the hypothesis is
    essential — it is not available globally.
  - MolesS¹ shows the consequence explicitly: loop ≡ refl under universal
    UIP. This is consistent in an extension but contradicts the HIT S¹
    (which has a non-trivial π₁). The type-checker accepts MolesS¹ because
    it is a module with a hypothesis, not a global claim.
  - Contrast with Coq: UIP is not provable either; the situation is
    structurally identical; isSet and isGroupoid are defined the same way. ✓
  - Contrast with Lean 4: UIP holds for Eq in Prop by definition; the Mole's
    world is the default world; the type-checker does not require the
    UIPUniversal hypothesis — it holds automatically. ✗
-}
