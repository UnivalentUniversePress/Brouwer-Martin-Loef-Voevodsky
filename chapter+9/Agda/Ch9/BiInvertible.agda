{-
  Challenge 5: Bi-Invertibility
  ==============================
  "Two different covering notes pass simultaneously — one for the left inverse,
   one for the right. Both are correct. Mole reads both and says they are the
   same note."
  — Round 5, The Translator's Paradox

  This file demands: the definition of biinv(f) — separate left and right
  inverses — and the proof that biinv(f) is a mere proposition. The key is
  that left and right inverses each form a contractible space (when f is an
  equivalence), so the product is contractible (hence propositional).
  This is the Mole's exit: he cannot see why having two separate proofs
  matters, because in his world all proofs are equal. He is correct that
  biinv(f) is a proposition — but for proof-relevant reasons he cannot see.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.BiInvertible where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr
        ; isContr→isProp)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; section; retract)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; equivProof; idEquiv; isEquiv)
open import BMV.Foundations.Equiv.HalfAdjoint
  using (isHAEquiv; HAEquiv; iso→HAEquiv)
open import BMV.Foundations.Equiv.Properties
  using ( isPropIsHAEquiv
        ; hasSection; hasRetract
        ; isEquiv→isContrHasSection; isEquiv→isContrHasRetract)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isProp×; isPropΠ2)

-- Import from earlier challenges
open import Ch9.QuasiInverse
  using (qinv)
open import Ch9.HomotopyEquiv
  using (_~_; qinv→Iso)
open import Ch9.HalfAdjoint
  using (qinv→HAEquiv; ishae-is-prop)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Bi-invertibility: separate left and right inverses
-- ─────────────────────────────────────────────────────────────────────────────

-- biinv(f) = (hasSection f) × (hasRetract f)
-- where:
--   hasSection f = Σ (g : B → A) (ε : f ∘ g ~ id_B)   [right inverse]
--   hasRetract f = Σ (h : B → A) (η : h ∘ f ~ id_A)   [left inverse]
--
-- Note: the left inverse h and right inverse g may be DIFFERENT functions.
-- This distinguishes biinv from qinv (which uses the same g for both).

biinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → Type (ℓ-max ℓ ℓ')
biinv {A = A} {B = B} f =
  Σ (hasSection f) λ _ →    -- right inverse: g with f ∘ g ~ id_B
  hasRetract f               -- left  inverse: h with h ∘ f ~ id_A

-- Note: hasSection and hasRetract are:
-- hasSection f = Σ[ g ∈ (B → A) ] section f g  (where section f g = ∀ b, f(g b) ≡ b)
-- hasRetract f = Σ[ h ∈ (B → A) ] retract f h  (where retract f h = ∀ a, h(f a) ≡ a)

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  Converting between biinv and qinv
-- ─────────────────────────────────────────────────────────────────────────────

-- A quasi-inverse gives a bi-invertible map (using the same g for both).
qinv→biinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → qinv f → biinv f
qinv→biinv f (g , η , ε) =
  ((g , ε) ,  -- section: g is right inverse with ε
   (g , η))   -- retract: g is left inverse with η

-- A bi-invertible map gives a quasi-inverse (by "combining" left and right).
-- Strategy: use the right inverse g and the left inverse h;
-- the linv for g comes from: h(f(g b)) ≡ h b (by rinv) and h(f a) ≡ a (by linv-h).
biinv→qinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → biinv f → qinv f
biinv→qinv f ((g , ε) , (h , η)) =
  g ,
  (λ a → sym (η (g (f a))) ∙ cong h (ε (f a)) ∙ η a) ,  -- g∘f ~ id_A
  ε                                                        -- f∘g ~ id_B

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Bi-invertibility is a mere proposition
-- ─────────────────────────────────────────────────────────────────────────────

-- THE KEY THEOREM: biinv(f) is a mere proposition.
-- Proof strategy:
-- 1. biinv(f) = hasSection(f) × hasRetract(f)
-- 2. If f has biinv structure, it is an equivalence (via HAEquiv).
-- 3. For an equivalence, hasSection is contractible (isEquiv→isContrHasSection).
-- 4. For an equivalence, hasRetract is contractible (isEquiv→isContrHasRetract).
-- 5. A product of contractible types is contractible, hence propositional.

-- First, get an equivalence from biinv.
biinv→isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → biinv f → isEquiv f
biinv→isEquiv f bi = (isoToEquiv (qinv→Iso f (biinv→qinv f bi))) .snd

-- Now prove isProp biinv(f) using contractibility of sections and retracts.
isPropBiinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → isProp (biinv f)
isPropBiinv f bi1 bi2 =
  let e = biinv→isEquiv f bi1
      contrSec = isEquiv→isContrHasSection e
      contrRet = isEquiv→isContrHasRetract e
  in isPropΣ (isContr→isProp contrSec) (λ _ → isContr→isProp contrRet) bi1 bi2

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The Mole's observation (and its limits)
-- ─────────────────────────────────────────────────────────────────────────────

-- The Mole says: "Two independent verifications of the same fact are still
-- just one fact. If biinv(f) is a proposition, then it's a truth value —
-- a function is bi-invertible or it isn't. I don't see the difference
-- between this and saying a bijection exists."

-- The Mole is CORRECT that biinv(f) is a proposition.
-- He is INCORRECT that this makes it the same as classical bijection:
-- - The witnesses (g, ε, h, η) are still required explicitly.
-- - The proof that biinv is a prop uses the contractibility of the spaces
--   of sections and retracts — which is a proof-relevant argument.
-- - The reason biinv is prop (unlike qinv) is precisely the geometric fact
--   that once f is an equivalence, the space of right inverses is contractible.
-- - In the Mole's world (proof-irrelevant mathematics), this distinction
--   is invisible: all proofs of "f has an inverse" are equal anyway.

-- The Mole's exit: "If the inverse is unique up to equality, that is all I need.
-- Your extra coherence is bookkeeping." He descends through the floorboards.

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  The identity function has canonical bi-invertible structure
-- ─────────────────────────────────────────────────────────────────────────────

idBiinv : ∀ {ℓ} {A : Type ℓ} → biinv (idfun A)
idBiinv =
  ((idfun _ , λ _ → refl) ,   -- section: idfun is its own right inverse
   (idfun _ , λ _ → refl))    -- retract: idfun is its own left inverse

{-
  What Cubical Agda demands here:
  - The biinv type separates left and right inverses explicitly; both are
    Σ-types over functions, and both must be provided as terms.
  - The isProp proof uses contractibility: isEquiv→isContrHasSection and
    isEquiv→isContrHasRetract (BMV.Foundations.Equiv.Properties) give
    isContr structures, and isContr→isProp converts these to isProp.
  - The product of two contractible types is contractible (hence prop),
    proved using isProp× (BMV.Foundations.HLevels).
  - The proof that biinv → isEquiv goes through the chain:
    biinv → qinv → Iso → isoToEquiv → isEquiv.
  - Contrast with Coq: structurally similar; isPropBiinv exists in the
    HoTT library via the same contractibility argument.
  - Contrast with Lean 4: biinv lives in Prop; the section and retract
    are proof-irrelevant; isPropBiinv is trivial (Subsingleton.intro).
    The Mole's claim that "it doesn't matter" is automatically true in Lean 4.
-}
