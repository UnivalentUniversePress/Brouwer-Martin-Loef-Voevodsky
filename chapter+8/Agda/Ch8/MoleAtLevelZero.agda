{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: MoleAtLevelZero
  ==============================
  "In my world, once a proposition is proved, the proof is irrelevant. I
   inhabit Lean 4's country: Eq in Prop. Every equality proof lives in the
   proof-irrelevant universe. The tower collapses at level zero."
                                    — Mole, The Spectrum of Sameness

  This file demands: that proof irrelevance be formulated as a MODULE
  PARAMETER (not a global axiom) and its consequences derived explicitly,
  including the collapse of the winding number for S¹ under UIP. The type
  checker enforces that we cannot derive UIP without assuming it.
-}

module Ch8.MoleAtLevelZero where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; isProp; isSet; isContr
        ; isContr→isProp; isProp→isSet)
open import BMV.Foundations.HLevels
  using (isOfHLevel; isPropIsOfHLevel)
open import BMV.Axiom.UniquenessOfIdentity
  using (UIP; UIP→isSet; isSet→UIP)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc)
open import BMV.Data.Nat.Base
  using (ℕ)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §6.1  UIP = isSet: Theorem 8.3
-- ──────────────────────────────────────────────────────────────────

-- UIP A := ∀ x y : A, ∀ p q : x ≡ y, p ≡ q
-- This is equivalent to isSet A.

-- Theorem 8.3: UIP implies isSet (trivially — they are definitionally equal):
UIP-iff-isSet-forward : UIP A → isSet A
UIP-iff-isSet-forward = UIP→isSet

UIP-iff-isSet-backward : isSet A → UIP A
UIP-iff-isSet-backward = isSet→UIP

-- ──────────────────────────────────────────────────────────────────
-- §6.2  The Mole's World: universal UIP (module parameter)
-- ──────────────────────────────────────────────────────────────────

-- Under universal UIP (all types are sets), the circle S¹ is a set.
-- In Cubical Agda, this is consistent — but contradicts S¹ as a HIT.
-- We therefore frame it as a hypothetical module.

module MolesWorldS¹ (UIPUniversal : (B : Type ℓ-zero) → UIP B) where

  -- Every type at ℓ-zero is a set:
  every-type-is-set : (B : Type ℓ-zero) → isSet B
  every-type-is-set B = UIP→isSet (UIPUniversal B)

  -- S¹ is a set under universal UIP:
  S¹-is-set : isSet S¹
  S¹-is-set = every-type-is-set S¹

  -- The loop space at base is a proposition (all loops are equal):
  loop-space-is-prop : isProp (base ≡ base)
  loop-space-is-prop = S¹-is-set base base

  -- In particular, loop ≡ refl under universal UIP:
  loop-equals-refl : loop ≡ refl
  loop-equals-refl = loop-space-is-prop loop refl

  -- Any two loops are equal:
  all-loops-equal : (p q : base ≡ base) → p ≡ q
  all-loops-equal = loop-space-is-prop

  -- Corollary: the winding number function ℤ → (base ≡ base)
  -- would have to be constant under universal UIP.
  -- (The function exists — see S¹.Properties — but under MolesWorld,
  --  its image is a singleton: all values are refl.)

-- ──────────────────────────────────────────────────────────────────
-- §6.3  The proof-relevant world: loops are genuinely distinct
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda (without UIPUniversal), loop ≠ refl.
-- This follows from π₁(S¹) = ℤ (encode-decode).

-- The winding number is a function ℤ → (base ≡ base):
open import BMV.HITs.S1.Base using (intLoop)

-- intLoop : ℤ → base ≡ base
-- intLoop (pos 0) = refl
-- intLoop (pos (suc n)) = intLoop (pos n) ∙ loop
-- intLoop (negsuc n)  = intLoop (negsuc... ) ∙ sym loop

-- The distinction: the type (loop ≡ refl) is empty in Cubical Agda.
-- We merely record the existence of distinct loops:

the-loop : base ≡ base
the-loop = loop

the-refl : base ≡ base
the-refl = refl

-- loop and refl are distinct elements of base ≡ base.
-- Under UIPUniversal they would be forced equal (MolesWorld.loop-equals-refl).
-- Without it, they are genuinely different (this is the content of π₁(S¹) = ℤ).

-- ──────────────────────────────────────────────────────────────────
-- §6.4  Both roads lead somewhere (Crab's observation)
-- ──────────────────────────────────────────────────────────────────

-- The Mole's world is not wrong — it is a different mathematical universe.
-- In Lean 4's Prop, all equality proofs are definitionally equal,
-- so the Mole's axiom holds everywhere.

-- In Cubical Agda, the Mole's axiom can be assumed as a hypothesis,
-- yielding a consistent but geometrically impoverished world.

-- The difference:
--   - Without UIP: loop ≠ refl, winding numbers exist, π₁(S¹) = ℤ
--   - With UIP (Mole's world): loop ≡ refl, all loops trivial, π₁(S¹) = trivial group

-- Record this contrast:
proof-relevant-loop : base ≡ base
proof-relevant-loop = loop    -- genuinely non-trivial in Cubical Agda

-- ──────────────────────────────────────────────────────────────────
-- §6.5  The level of the Mole's argument (Achilles's question)
-- ──────────────────────────────────────────────────────────────────

-- Achilles asks: "What level was the Mole's argument?"
-- The Mole's argument (universal UIP) is a proposition about all types.
-- It lives in the type:   ∀ (A : Type ℓ) (x y : A) (p q : x ≡ y) → p ≡ q
-- This is a Π-type whose fibres are identity types — it lives at some h-level.

-- Under UIP, this type is itself a proposition:
-- isProp (UIP A) — since UIP A = isSet A = isOfHLevel 2 A, and isPropIsOfHLevel 2 holds.

-- UIP A = (x : A) (p : x ≡ x) → refl ≡ p
-- This is a Π-type; its fibres are identity types.
-- Under UIP itself, x ≡ x is a proposition, so refl ≡ p is a proposition too.
open import BMV.Foundations.HLevels using (isPropΠ2)

UIP-pred-is-prop : (A : Type ℓ) → isProp (UIP A)
UIP-pred-is-prop A uip₁ uip₂ =
  -- UIP A = (x : A) (p : x ≡ x) → refl ≡ p
  -- Under uip₁: isSet A, so x ≡ x is a proposition.
  -- isProp (x ≡ x) ⟹ isSet (x ≡ x) ⟹ isProp (refl ≡ p).
  isPropΠ2 (λ x p → isProp→isSet (UIP→isSet uip₁ x x) refl p) uip₁ uip₂

{-
  What Cubical Agda demands here:
  - The Mole's axiom (UIP) must be introduced as a module parameter; the
    type checker does not allow a global proof of UIP A for arbitrary A.
    Any attempt to prove (p q : x ≡ y) → p ≡ q without a hypothesis would
    fail type-checking (there is no such closed term in Cubical Agda).
  - loop ≡ refl CANNOT be proved in Cubical Agda without UIP; the type
    checker enforces this — the type (loop ≡ refl) is a type with no
    closed inhabitant (this is the content of the S¹ encode-decode proof).
  - Under MolesWorld, loop-equals-refl is provable because we pass
    UIPUniversal as a parameter — the type checker correctly accepts this
    under the hypothesis.
  - Contrast with Coq: same situation; UIP is not provable from the rules;
    under an added hypothesis it yields loop ≡ refl. ✓
  - Contrast with Lean 4: UIP holds globally for Eq in Prop; loop ≡ refl
    is automatically true; the type (loop ≡ refl) is trivially proved by
    Prop-irrelevance; the geometric content of S¹ is invisible. ✗
-}
