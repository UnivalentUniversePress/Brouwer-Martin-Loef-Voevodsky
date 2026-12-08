{-
  Challenge 1: The Naive Definition
  ==================================
  "So a quasi-inverse is just a two-sided inverse — that's fine, right?"
  — Achilles, The First Challenge

  This file demands: the definition of qinv(f) and a proof that it is NOT
  a proposition for f = id_{S¹}. The proof uses the Circle HIT (native in
  Cubical Agda) and winding numbers (proved via encode/decode internally).
  The argument: two PathP components of a hypothetical path qinvId₁ ≡ qinvId₂
  give contradictory transport equations, witnessed by winding numbers.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.QuasiInverse where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt
        ; isPropIsContr; isPropIsProp; isProp→isSet; transport
        ; fromPathP; Σ; _,_; fst; snd)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.HLevels
  using (isPropΠ; isPropΣ; isProp×)
open import BMV.Foundations.GroupoidLaws
  using (lCancel; rUnit; lUnit; _⁻¹; doubleCompPath-elim)
open import BMV.Foundations.Path
  using (PathP≡doubleCompPathˡ)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; winding; windingℤLoop; intLoop; isSetΩS¹)
open import BMV.HITs.S1.Properties
  using (elim)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc)
open import BMV.Data.Empty.Base
  using (⊥; rec)
open import BMV.Data.Unit.Base
  using (Unit; tt)

-- Local negation
¬_ : ∀ {ℓ} → Type ℓ → Type ℓ
¬ A = A → ⊥

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  The type of quasi-inverses
-- ─────────────────────────────────────────────────────────────────────────────

-- qinv f = Σ g (linv × rinv):
--   g    : B → A            (quasi-inverse function)
--   linv : g ∘ f ~ id_A     (left homotopy; the "retraction")
--   rinv : f ∘ g ~ id_B     (right homotopy; the "section")

qinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → Type (ℓ-max ℓ ℓ')
qinv {A = A} {B = B} f =
  Σ (B → A) λ g →
  Σ ((a : A) → g (f a) ≡ a) λ _ →
  ((b : B) → f (g b) ≡ b)

-- Trivial quasi-inverse of the identity.
idQinv : ∀ {ℓ} {A : Type ℓ} → qinv (idfun A)
idQinv = idfun _ , (λ _ → refl) , (λ _ → refl)

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The loopAt construction
-- ─────────────────────────────────────────────────────────────────────────────

-- Build loopAt : (s : S¹) → s ≡ s  with  loopAt base = loop.
-- The coherence square PathP (λ i → loop i ≡ loop i) loop loop
-- is proved via PathP≡doubleCompPathˡ + lCancel + lUnit.

private
  loop-coherence : PathP (λ i → loop i ≡ loop i) loop loop
  loop-coherence = transport (sym (PathP≡doubleCompPathˡ loop loop loop loop))
    (doubleCompPath-elim (loop ⁻¹) loop loop
     ∙ cong (_∙ loop) (lCancel loop)
     ∙ sym (lUnit loop))

loopAt : (s : S¹) → s ≡ s
loopAt = elim (λ s → s ≡ s) loop loop-coherence

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Two distinct quasi-inverses of id_{S¹}
-- ─────────────────────────────────────────────────────────────────────────────

qinvId₁ : qinv (idfun S¹)
qinvId₁ = idfun S¹ , (λ _ → refl) , (λ _ → refl)

-- qinvId₂ uses loopAt as the retraction (linv base = loop ≠ refl = linv₁ base).
qinvId₂ : qinv (idfun S¹)
qinvId₂ = idfun S¹ , loopAt , (λ _ → refl)

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  Winding number facts
-- ─────────────────────────────────────────────────────────────────────────────

-- winding : ΩS¹ → ℤ computed via encode/decode on the Circle HIT (no axioms).
-- winding refl = pos 0,  winding loop = pos 1.

winding-refl : winding (refl {x = base}) ≡ pos 0
winding-refl = windingℤLoop (pos 0)

winding-loop : winding loop ≡ pos 1
winding-loop = windingℤLoop (pos 1)

-- The two loops are distinct.
refl≢loop : ¬ (refl {x = base} ≡ loop)
refl≢loop p = subst distinguish (cong winding p) tt
  where
    distinguish : ℤ → Type₀
    distinguish (pos 0) = Unit   -- winding refl = pos 0
    distinguish _       = ⊥     -- winding loop = pos 1

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  qinv(id_{S¹}) is not a proposition
-- ─────────────────────────────────────────────────────────────────────────────

-- Key lemma: fromPathP converts a PathP to a transport equation.
-- fromPathP : PathP (λ i → B i) x y → transport (λ i → B i) x ≡ y

-- PROOF of qinv-id-not-prop:
-- Assume p : qinvId₁ ≡ qinvId₂.
-- Let g-base-loop = cong (λ q → fst q base) p : base ≡ base (a loop from the g-path).
-- Let F = λ i → g-base-loop i ≡ base  (a path of types base≡base → base≡base).
--
-- From the LINV component of p, specialised at base:
-- linv-base : PathP F refl loop.
-- fromPathP linv-base : transport F refl ≡ loop.
--
-- From the RINV component of p, specialised at base:
-- rinv-base : PathP F refl refl.
-- fromPathP rinv-base : transport F refl ≡ refl.
--
-- Therefore: loop ≡ transport F refl ≡ refl.
-- But refl ≢ loop. Contradiction!

qinv-id-not-prop : ¬ isProp (qinv (idfun S¹))
qinv-id-not-prop isPropQinv = refl≢loop loop≡refl
  where
    p : qinvId₁ ≡ qinvId₂
    p = isPropQinv qinvId₁ qinvId₂

    -- The path of g-components: cong fst p : idfun S¹ ≡ idfun S¹.
    g-path : idfun S¹ ≡ idfun S¹
    g-path = cong fst p

    -- The loop traced by g at base:
    g-base-loop : base ≡ base
    g-base-loop = cong (λ g → g base) g-path

    -- The linv component path, specialised at base.
    linv-pathP : PathP (λ i → (a : S¹) → g-path i a ≡ a) (λ _ → refl) loopAt
    linv-pathP = cong (λ q → fst (snd q)) p

    linv-base : PathP (λ i → g-base-loop i ≡ base) refl loop
    linv-base i = linv-pathP i base

    -- The rinv component path, specialised at base.
    rinv-pathP : PathP (λ i → (b : S¹) → g-path i b ≡ b) (λ _ → refl) (λ _ → refl)
    rinv-pathP = cong (λ q → snd (snd q)) p

    rinv-base : PathP (λ i → g-base-loop i ≡ base) refl refl
    rinv-base i = rinv-pathP i base

    -- Convert PathP to transport equations via fromPathP:
    -- transport (λ i → g-base-loop i ≡ base) refl ≡ loop  (from linv)
    -- transport (λ i → g-base-loop i ≡ base) refl ≡ refl  (from rinv)
    -- Therefore loop ≡ refl.
    loop≡refl : refl {x = base} ≡ loop
    loop≡refl = sym (sym (fromPathP linv-base) ∙ fromPathP rinv-base)

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Corollary: ΩS¹ is not a proposition
-- ─────────────────────────────────────────────────────────────────────────────

ΩS¹-not-prop : ¬ isProp (base ≡ base)
ΩS¹-not-prop h = refl≢loop (h refl loop)

{-
  What Cubical Agda demands here:
  - S¹ is a native HIT with base : S¹ and loop : base ≡ base.
  - S¹-elim (BMV.HITs.S1.Properties.elim) requires a PathP coherence square
    PathP (λ i → loop i ≡ loop i) loop loop, proved via algebraic identities.
  - Non-propositionality uses fromPathP (BMV.Foundations.Prelude) to extract
    transport equations from PathP components, and then composes them to derive
    loop ≡ refl (contradicted by winding numbers).
  - The winding number ΩS¹ → ℤ is proved internally via encode/decode.
  - Contrast with Coq: the Circle is an axiomatic HIT; fromPathP has no analogue
    (there are no interval types); the proof would use the encode/decode machinery
    via UIP-free J but in a different form.
  - Contrast with Lean 4: Eq in Prop; qinv(f) is a subsingleton automatically;
    this theorem is vacuously false in Lean 4's type theory.
-}
