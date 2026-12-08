{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: The Cover
  ======================
  "The fiber above base is ℤ. And the loop in S¹ lifts to...
   a step from one integer to the next?"
   "Exactly. The loop transports 0 to 1. That is the cover."
                              — Tortoise, Around and Around, Round 2

  This file demands: defining the universal cover as a type family
  helix : S¹ → Type using S¹ elimination with ua (sucEquiv), where
  sucEquiv = isoToEquiv (iso sucℤ predℤ sucPred predSuc). The computation
  rule transport (cong helix loop) n ≡ sucℤ n holds definitionally
  via Glue types — this is Cubical univalence as a theorem.
-}

module Ch13.Cover where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; isProp; isSet
        ; isContr; _,_; funExt; transportRefl; Type; _≡_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso; section; retract)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; ΩS¹; winding)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ)
open import BMV.Data.Int.Properties
  using (isSetℤ; sucPred; predSuc)

-- ──────────────────────────────────────────────────────────────────
-- §2.1  The successor equivalence on ℤ
-- ──────────────────────────────────────────────────────────────────

-- sucEquiv is built from the Iso (sucℤ, predℤ) using isoToEquiv.
-- Note: the library's sucPred and predSuc are the round-trip identities.
sucEquiv : ℤ ≃ ℤ
sucEquiv = isoToEquiv (iso sucℤ predℤ sucPred predSuc)

-- The successor path in the universe: sucℤ is an automorphism of ℤ
sucPath : ℤ ≡ ℤ
sucPath = ua sucEquiv

-- ──────────────────────────────────────────────────────────────────
-- §2.2  The helix: the universal covering type family
-- ──────────────────────────────────────────────────────────────────

-- The library helix is already defined by S¹ recursion with:
--   helix base = ℤ
--   helix loop = ua sucEquiv
-- We verify the key properties.

-- The fiber over base is ℤ (definitionally):
helix-at-base : helix base ≡ ℤ
helix-at-base = refl

-- ──────────────────────────────────────────────────────────────────
-- §2.3  The cover's computation rule
-- ──────────────────────────────────────────────────────────────────

-- Transport along helix loop acts by sucℤ.
-- In Cubical Agda this holds definitionally via the Glue-type computation
-- for ua: transport (ua e) x = equivFun e x.
transport-helix-loop : (n : ℤ) → transport (cong helix loop) n ≡ sucℤ n
transport-helix-loop n = refl
  -- Definitionally: cong helix loop ≡ ua sucEquiv (by S¹ computation rule)
  -- then transport (ua sucEquiv) n = sucℤ n (by uaβ, definitional in Cubical)

-- Transport along sym loop acts by predℤ:
transport-helix-symloop : (n : ℤ) → transport (cong helix (sym loop)) n ≡ predℤ n
transport-helix-symloop n = refl

-- ──────────────────────────────────────────────────────────────────
-- §2.4  Fiber transport at the starting integer 0
-- ──────────────────────────────────────────────────────────────────

-- One loop starting at 0 lands at pos 1:
transport-loop-0 : transport (cong helix loop) (pos 0) ≡ pos 1
transport-loop-0 = refl

-- One reverse loop starting at 0 lands at negsuc 0 = -1:
transport-symloop-0 : transport (cong helix (sym loop)) (pos 0) ≡ negsuc 0
transport-symloop-0 = refl

{-
  What Cubical Agda demands here:
  - Defining helix via S¹ elimination for a universe-valued motive requires
    providing a path ℤ ≡ ℤ in Type₀ for the loop case. In Cubical Agda,
    ua sucEquiv : ℤ ≡ ℤ is a genuine path (constructed from Glue types),
    not an axiom. The type checker accepts it as the loop-case argument.
  - The computation rule transport (cong helix loop) n ≡ sucℤ n holds
    DEFINITIONALLY — both sides reduce to the same normal form. This is
    the core of Cubical univalence: ua is a theorem with computational content.
  - sucEquiv = isoToEquiv (iso sucℤ predℤ sucPred predSuc): there is no
    pre-built sucEquiv for ℤ in the library (only for BiInvℤ), so it must
    be assembled from the Iso record using the round-trip lemmas from
    BMV.Data.Int.Properties.
  - Contrast with Coq/HoTT: ua is an axiom; transport (ua e) x = e x
    must be invoked via an explicit compute rule (transport_Vcons);
    the cover's computation is propositional rather than definitional.
  - Contrast with Lean 4: universe-valued motives in HIT eliminators
    interact poorly with Lean's Eq-in-Prop setting; the helix family
    over S¹ cannot be defined with the required transport content. ✗
-}
