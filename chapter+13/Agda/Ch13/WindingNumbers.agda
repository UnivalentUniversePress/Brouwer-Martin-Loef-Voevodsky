{-# OPTIONS --cubical --safe #-}

{-
  Challenge 12: The Winding Numbers Are the Integers
  ====================================================
  "Every loop is exactly some integer."
  "Every integer is exactly some loop."
  "The winding number is not measured — it is the path."
                   — Achilles and Tortoise, Around and Around, Round 12

  This file demands: the synthesis — every loop is intLoop n for a unique n,
  every integer arises from a loop, the loop space is a set (isSet ΩS¹),
  and the scoreboard's integer IS the loop type itself.
-}

module Ch13.WindingNumbers where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_
        ; funExt; isProp; isSet; Σ; _,_)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeEncode; windingℤLoop; isSetΩS¹; ΩS¹≡ℤ)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ)
open import BMV.Data.Int.Properties
  using (isSetℤ)
open import Ch13.LoopSpaceIsInt
  using (ΩS¹≡ℤ')

-- ──────────────────────────────────────────────────────────────────
-- §12.1  The winding number function
-- ──────────────────────────────────────────────────────────────────

-- The winding function = encode base
winding-def : ΩS¹ → ℤ
winding-def = winding

-- The decode direction: given an integer, produce the loop
windingIntLoop : ℤ → ΩS¹
windingIntLoop = intLoop

-- ──────────────────────────────────────────────────────────────────
-- §12.2  Every loop is an integer
-- ──────────────────────────────────────────────────────────────────

-- Every loop p is equal to intLoop (winding p):
-- The velodrome scoreboard: every circuit is exactly n laps for some n.
every-loop-is-an-integer : (p : ΩS¹) → Σ ℤ (λ n → p ≡ intLoop n)
every-loop-is-an-integer p = (winding p , sym (decodeEncode base p))
  -- winding p : ℤ  (the integer the loop encodes)
  -- sym (decodeEncode base p) : p ≡ intLoop (winding p)

-- ──────────────────────────────────────────────────────────────────
-- §12.3  Every integer is a loop
-- ──────────────────────────────────────────────────────────────────

-- Every integer n arises as the winding number of intLoop n:
every-integer-is-a-loop : (n : ℤ) → Σ ΩS¹ (λ p → winding p ≡ n)
every-integer-is-a-loop n = (intLoop n , windingℤLoop n)
  -- intLoop n : ΩS¹ (the loop with winding number n)
  -- windingℤLoop n : winding (intLoop n) ≡ n

-- ──────────────────────────────────────────────────────────────────
-- §12.4  The loop space is a set (h-level 0)
-- ──────────────────────────────────────────────────────────────────

-- The loop space ΩS¹ is a set: any two paths between the same loops
-- are themselves equal. This means the winding number is the COMPLETE
-- invariant — there is no higher path structure at h-level 2 in ΩS¹.

-- Proof strategy: transport isSet along the equality ΩS¹ ≡ ℤ.
-- isSetℤ : isSet ℤ  (ℤ is a set, proved in Int.Properties)
-- ΩS¹≡ℤ' : ΩS¹ ≡ ℤ  (from Ch13.LoopSpaceIsInt)
-- subst isSet (sym ΩS¹≡ℤ') isSetℤ : isSet ΩS¹

isSet-ΩS¹ : isSet ΩS¹
isSet-ΩS¹ = subst isSet (sym ΩS¹≡ℤ') isSetℤ
  -- Transport the isSet predicate from ℤ back to ΩS¹ along the equality.
  -- This uses universe-level transport (Glue types in Cubical Agda).

-- Verify: this agrees with the library's isSetΩS¹
isSet-ΩS¹-library : isSet ΩS¹
isSet-ΩS¹-library = isSetΩS¹

-- ──────────────────────────────────────────────────────────────────
-- §12.5  The velodrome scoreboard theorem
-- ──────────────────────────────────────────────────────────────────

-- The scoreboard (winding function) is a BIJECTION between ΩS¹ and ℤ:
-- (1) Injective: equal winding numbers imply equal loops
winding-injective : {p q : ΩS¹} → winding p ≡ winding q → p ≡ q
winding-injective {p} {q} h =
  sym (decodeEncode base p)
  ∙ cong (decode base) h
  ∙ decodeEncode base q

-- (2) Surjective: every integer is a winding number
winding-surjective : (n : ℤ) → Σ ΩS¹ (λ p → winding p ≡ n)
winding-surjective = every-integer-is-a-loop

-- The winding number is not computed from the loop:
-- it IS the loop, transported to ℤ by the equivalence ΩS¹ ≃ ℤ.
winding-is-the-loop : ΩS¹ ≡ ℤ
winding-is-the-loop = ΩS¹≡ℤ'

{-
  What Cubical Agda demands here:
  - subst isSet (sym ΩS¹≡ℤ') isSetℤ: transporting the isSet predicate
    along a universe equality. This uses Glue types in Cubical Agda:
    the path ΩS¹ ≡ ℤ is a genuine path in the universe, and transport
    along it is a well-defined operation. This works because ua produces
    a path (not just an isomorphism) and transport can be applied at any type.
  - every-loop-is-an-integer: sym (decodeEncode base p) gives p ≡ intLoop (winding p),
    which says every element of the type ΩS¹ is EQUAL to (not merely mapped to)
    an intLoop. This is a statement about equality of paths in S¹.
  - The h-level result isSet ΩS¹ is a consequence of isSet ℤ and ua.
    It means the loop space has NO higher path structure — winding number
    is the complete invariant.
  - Contrast with Coq/HoTT: isSetΩS¹ requires invoking the isomorphism
    explicitly; universe transport works but requires rewriting steps.
  - Contrast with Lean 4: ΩS¹ is in Prop so isSet is automatic (trivially);
    but this is because all information is collapsed, not because of the theorem. ✗
-}
