{-# OPTIONS --cubical --safe #-}

{-
  Challenge 9: The Group Structure
  ==================================
  "encode(p · q) = encode(p) + encode(q)." —
   "And decode respects this?" —
   "decode(n + m) = decode(n) · decode(m)."
                   — Achilles and Tortoise, Around and Around, Round 9

  This file demands: winding-hom (encode is a group homomorphism) proved
  via substComposite (transport along path concatenation factors) and the
  fiber-at-n structure from CoverFiber. The group structure on ΩS¹ is
  path concatenation; on ℤ it is integer addition. Encode preserves both.
-}

module Ch13.GroupStructure where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; Type; _≡_; funExt)
open import BMV.Foundations.Transport
  using (substComposite)
open import BMV.Foundations.GroupoidLaws
  using (lCancel)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; decode; ΩS¹; winding
        ; intLoop; decodeEncode; windingℤLoop; intLoop-hom; winding-hom)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ; _+_; -_)
open import BMV.Data.Int.Properties
  using (isSetℤ; +Comm; inj-z+; inj-+z; -Cancel; -Cancel')
open import Ch13.Cover
  using (transport-helix-loop)

-- ──────────────────────────────────────────────────────────────────
-- §9.1  The group homomorphism property
-- ──────────────────────────────────────────────────────────────────

-- winding-hom : (a b : ΩS¹) → winding (a ∙ b) ≡ winding a + winding b
-- This is already proved in the library; we re-derive winding-hom-loop.

-- Key step: one more loop after p increments winding by 1
winding-hom-loop : (p : ΩS¹) →
  winding (p ∙ loop) ≡ sucℤ (winding p)
winding-hom-loop p =
  substComposite helix p loop (pos 0)
  ∙ transport-helix-loop (winding p)

-- The library's winding-hom (encode is a group homomorphism):
winding-hom' : (p q : ΩS¹) → winding (p ∙ q) ≡ winding p + winding q
winding-hom' = winding-hom

-- ──────────────────────────────────────────────────────────────────
-- §9.2  Group homomorphism preserves identity
-- ──────────────────────────────────────────────────────────────────

-- Identity: encode refl = pos 0 (additive identity of ℤ)
winding-refl : winding refl ≡ pos 0
winding-refl = refl

-- ──────────────────────────────────────────────────────────────────
-- §9.3  Group homomorphism preserves inverse
-- ──────────────────────────────────────────────────────────────────

-- Inverse: encode (sym p) = - (encode p)
-- Proof: winding (sym p) + winding p
--      = winding (sym p ∙ p)   by winding-hom (backwards)
--      = winding refl           by lCancel
--      = pos 0
-- So winding (sym p) = - winding p (the ℤ-inverse).

-- Winding of sym-path = negation in ℤ.
-- Proof: winding (sym p) + winding p = 0 = (- winding p) + winding p,
-- so by inj-+z (cancellation on the right), winding (sym p) = - winding p.
winding-sym : (p : ΩS¹) → winding (sym p) ≡ - (winding p)
winding-sym p = inj-+z {z = winding p} eq
  where
    lhs≡0 : winding (sym p) + winding p ≡ pos 0
    lhs≡0 = sym (winding-hom (sym p) p)
            ∙ cong winding (lCancel p)
    rhs≡0 : - winding p + winding p ≡ pos 0
    rhs≡0 = -Cancel' (winding p)
    eq : winding (sym p) + winding p ≡ - winding p + winding p
    eq = lhs≡0 ∙ sym rhs≡0

-- ──────────────────────────────────────────────────────────────────
-- §9.4  The intLoop homomorphism (inverse direction)
-- ──────────────────────────────────────────────────────────────────

-- intLoop-hom : (a b : ℤ) → (intLoop a) ∙ (intLoop b) ≡ intLoop (a + b)
-- Decode is also a group homomorphism (from (ℤ,+) to (ΩS¹, ∙)).

intLoop-hom' : (a b : ℤ) → intLoop a ∙ intLoop b ≡ intLoop (a + b)
intLoop-hom' = intLoop-hom

-- Together, winding-hom and intLoop-hom witness that encode and intLoop
-- form a GROUP ISOMORPHISM between (ΩS¹, ∙, refl, sym) and (ℤ, +, 0, -).

{-
  What Cubical Agda demands here:
  - substComposite from BMV.Foundations.Transport: transport along
    path concatenation factors as composition — the key lemma for the
    homomorphism step.
  - transport-helix-loop: the cover's computation rule, definitional via Glue.
  - lCancel from BMV.Foundations.GroupoidLaws: sym p ∙ p ≡ refl.
    This is the path-theoretic group inverse law.
  - The group structure on ΩS¹ (path concatenation, refl, sym) corresponds
    exactly to integer addition, 0, and negation via encode/decode.
  - Contrast with Coq/HoTT: transport_pp replaces substComposite;
    the computation is propositional; intLoop-hom requires separate path algebra.
  - Contrast with Lean 4: the group structure on ΩS¹ collapses in Prop;
    the full homomorphism theorem cannot be stated. ✗
-}
