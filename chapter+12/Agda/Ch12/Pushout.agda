{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: Pushout
  ====================
  "Your loops have no material. But they hold."
                                     — Mole, Building the Circle

  This file demands: the pushout HIT with path constructor push, which
  forces the commutativity witness to be proof-relevant. To eliminate
  from a pushout into a type family P, one must provide a PathP over
  push for each element of the span — a genuinely 2-dimensional
  obligation that cannot be reduced to a set-level equation. This is
  what the Mole cannot see: in his set-theoretic world, commutativity
  witnesses are proof-irrelevant; in HoTT they are paths.
-}

module Ch12.Pushout where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-max; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; _,_; Σ-syntax; transport; subst)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso; section; retract)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun)
open import BMV.HITs.Pushout.Base
  using (Pushout; inl; inr; push; symPushout)

private
  variable
    ℓ ℓ' ℓ'' ℓ''' : Level
    A : Type ℓ
    B : Type ℓ'
    C : Type ℓ''

-- ──────────────────────────────────────────────────────────────────
-- §5.1  The pushout HIT
-- ──────────────────────────────────────────────────────────────────

{-
  The pushout of a span f : A → B, g : A → C is specified by:
    data Pushout (f : A → B) (g : A → C) : Type _ where
      inl  : B → Pushout f g           -- include from the left
      inr  : C → Pushout f g           -- include from the right
      push : (a : A) → inl (f a) ≡ inr (g a)   -- gluing path

  For each a : A, push a is a PATH from inl (f a) to inr (g a).
  This is the GLUING: the pushout identifies f a with g a via a
  canonical path for each a in the span.

  The Mole's set-theoretic pushout: defines B ⊔_A C as a quotient,
  where f a and g a are IDENTIFIED. In classical set theory this is
  done by declaring an equivalence relation; commutativity witnesses
  are proof-irrelevant.

  In HoTT, push a is a PATH — a proof-relevant witness. Different
  paths can be transported to give different elements of a type family
  over the pushout. The commutativity witness IS the path constructor.
-}

-- ──────────────────────────────────────────────────────────────────
-- §5.2  The recursion principle
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: to map Pushout f g → D, give maps from B and C
-- and a homotopy (family of paths) making the square commute.
Pushout-rec : {f : A → B} {g : A → C}
            → {D : Type ℓ'''}
            → (hB : B → D)
            → (hC : C → D)
            → ((a : A) → hB (f a) ≡ hC (g a))
            → Pushout f g → D
Pushout-rec hB hC hA (inl b)    = hB b
Pushout-rec hB hC hA (inr c)    = hC c
Pushout-rec hB hC hA (push a i) = hA a i

-- ──────────────────────────────────────────────────────────────────
-- §5.3  The symmetry equivalence
-- ──────────────────────────────────────────────────────────────────

-- The pushout is symmetric: Pushout f g ≃ Pushout g f.
Pushout-sym : {f : A → B} {g : A → C}
            → Pushout f g ≃ Pushout g f
Pushout-sym {f = f} {g = g} = symPushout f g

-- ──────────────────────────────────────────────────────────────────
-- §5.4  The dependent eliminator
-- ──────────────────────────────────────────────────────────────────

-- To eliminate into a type family P over Pushout f g, one must
-- provide PathP over push a for each a — a 2-dimensional obligation.
Pushout-elim : {f : A → B} {g : A → C}
             → (P : Pushout f g → Type ℓ''')
             → (hB : (b : B) → P (inl b))
             → (hC : (c : C) → P (inr c))
             → ((a : A) → PathP (λ i → P (push a i)) (hB (f a)) (hC (g a)))
             → (x : Pushout f g) → P x
Pushout-elim P hB hC hA (inl b)    = hB b
Pushout-elim P hB hC hA (inr c)    = hC c
Pushout-elim P hB hC hA (push a i) = hA a i

-- ──────────────────────────────────────────────────────────────────
-- §5.5  push is structural: proof-relevance of the witness
-- ──────────────────────────────────────────────────────────────────

{-
  The commutativity witness h : (a : A) → hB (f a) ≡ hC (g a)
  required by Pushout-rec is a type-theoretic path, not a set-level
  equation. Two different witnesses h, h' can give different functions
  from Pushout f g when the target has non-trivial path structure.

  Concrete illustration: if D = S¹ (which has a non-trivial loop at base),
  then the witness h a = loop gives a different function from
  h a = refl — even if hB (f a) = hC (g a) = base. The paths loop
  and refl are distinct elements of base ≡ base.

  In the set-theoretic setting (Mole's view), any two proofs that
  f a = g a are identified by proof-irrelevance. The pushout collapses
  the witnesses. In HoTT, the witnesses are NOT collapsed — they are
  genuinely different paths, and transporting along them gives different
  results in type families over the pushout.

  This is why the pushout's universal property in proof-relevant
  foundations genuinely differs from the set-theoretic amalgamated sum.
-}

-- Exhibit two distinct witnesses for the same pushout:
module ProofRelevanceExample where
  open import BMV.HITs.S1.Base using (S¹; base; loop)

  -- The trivial span: A = Bool, B = Unit, C = Unit
  -- (Just one element of A, one choice of f a and g a)
  open import BMV.Data.Bool.Base using (Bool; true)
  open import BMV.Data.Unit.Base using (Unit; tt)

  -- Two witnesses for inl tt ≡ inr tt in Pushout _ _:
  -- Both say that push true goes from inl tt to inr tt,
  -- but they are different paths in the circle.

  -- Witness 1: send push true to loop in S¹
  map-via-loop : Pushout (λ (_ : Bool) → tt) (λ (_ : Bool) → tt) → S¹
  map-via-loop = Pushout-rec (λ _ → base) (λ _ → base) (λ _ → loop)

  -- Witness 2: send push true to refl in S¹
  map-via-refl : Pushout (λ (_ : Bool) → tt) (λ (_ : Bool) → tt) → S¹
  map-via-refl = Pushout-rec (λ _ → base) (λ _ → base) (λ _ → refl)

  -- These two functions agree on inl and inr but differ at push true:
  -- map-via-loop (push true) = loop  (winding number 1)
  -- map-via-refl (push true) = refl  (winding number 0)
  -- In a set-theoretic pushout there is only one map from the quotient
  -- — the witnesses are irrelevant. In HoTT, they produce distinct maps.

{-
  What Cubical Agda demands here:
  - The path constructor push means that eliminating into a type family
    P over Pushout f g requires a PathP over push — a dependent path
    that connects hB (f a) and hC (g a) in the fibre P (push a i).
    This is genuinely 2-dimensional and requires PathP natively.
  - The computation rules for Pushout-rec and Pushout-elim are
    definitional at inl, inr, and push a i — no propositional
    computation lemmas needed.
  - The proof-relevance of the witness h : (a : A) → hB (f a) ≡ hC (g a)
    is visible to the type checker: different witnesses give different
    functions, and transport along push a depends on which witness is
    chosen.
  - Contrast with Coq: Coq's HoTT library provides Pushout with
    propositional computation at push; different witnesses can still
    give different maps but the computation requires explicit rewrites.
  - Contrast with Lean 4: Lean 4 uses a quotient type approach for
    pushouts that collapses proof-relevance of the gluing; the universal
    property in full generality (with PathP over push) is unavailable.
-}
