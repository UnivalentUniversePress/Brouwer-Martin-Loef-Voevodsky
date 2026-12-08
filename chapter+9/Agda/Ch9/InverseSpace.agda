{-
  Challenge 2: The Space of Inverses
  ===================================
  "Two different translations of the same document are passed back.
   They are both correct translations. They are not the same document."
  — Round 2, The Translator's Paradox

  This file demands: proof that the space qinv(id_{S¹}) is not contractible,
  via two explicit distinct inhabitants (qinvId₁ and qinvId₂) with no path
  between them. The separation is witnessed by winding numbers: any alleged
  path would force refl ≡ loop, contradicting winding 0 ≠ 1.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.InverseSpace where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; isPropIsContr; transport; fromPathP; Σ; _,_; fst; snd
        ; isContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; winding; windingℤLoop)
open import BMV.Data.Empty.Base
  using (⊥)
open import BMV.Data.Unit.Base
  using (Unit; tt)

-- Import qinv and related constructions from Challenge 1
open import Ch9.QuasiInverse
  using ( qinv; qinvId₁; qinvId₂; loopAt; refl≢loop; ΩS¹-not-prop)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Local abbreviation
-- ─────────────────────────────────────────────────────────────────────────────

¬_ : ∀ {ℓ} → Type ℓ → Type ℓ
¬ A = A → ⊥

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The winding number argument: qinvId₁ ≠ qinvId₂
-- ─────────────────────────────────────────────────────────────────────────────

-- A path p : qinvId₁ ≡ qinvId₂ decomposes into component paths.
-- From the linv component at base: transport gives refl → loop.
-- From the rinv component at base: transport gives refl → refl.
-- Composing: loop ≡ refl. But winding distinguishes these (0 ≠ 1). Contradiction.

qinvId₁≢qinvId₂ : ¬ (qinvId₁ ≡ qinvId₂)
qinvId₁≢qinvId₂ p = refl≢loop loop≡refl
  where
    g-path : idfun S¹ ≡ idfun S¹
    g-path = cong fst p
    g-base-loop : base ≡ base
    g-base-loop = cong (λ g → g base) g-path
    linv-pathP : PathP (λ i → (a : S¹) → g-path i a ≡ a) (λ _ → refl) loopAt
    linv-pathP = cong (λ q → fst (snd q)) p
    rinv-pathP : PathP (λ i → (b : S¹) → g-path i b ≡ b) (λ _ → refl) (λ _ → refl)
    rinv-pathP = cong (λ q → snd (snd q)) p
    linv-base : PathP (λ i → g-base-loop i ≡ base) refl loop
    linv-base i = linv-pathP i base
    rinv-base : PathP (λ i → g-base-loop i ≡ base) refl refl
    rinv-base i = rinv-pathP i base
    loop≡refl : refl {x = base} ≡ loop
    loop≡refl = sym (sym (fromPathP linv-base) ∙ fromPathP rinv-base)

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Contractibility and propositionality
-- ─────────────────────────────────────────────────────────────────────────────

-- Contractibility implies propositionality: any two elements are connected.
isContr→isProp : ∀ {ℓ} {A : Type ℓ} → isContr A → isProp A
isContr→isProp (c , h) x y = sym (h x) ∙ h y

-- The space of quasi-inverses of id_{S¹} is NOT contractible.
-- Proof: if it were, all elements would be equal (by isContr→isProp),
-- but qinvId₁ ≢ qinvId₂.
qinv-id-not-contr : ¬ isContr (qinv (idfun S¹))
qinv-id-not-contr hContr =
  qinvId₁≢qinvId₂ (isContr→isProp hContr qinvId₁ qinvId₂)

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The space is disconnected at two explicit points
-- ─────────────────────────────────────────────────────────────────────────────

-- Explicitly: two elements, no path between them.
-- The space qinv(idfun S¹) is not path-connected at these two points.

qinv-space-disconnected : Σ (qinv (idfun S¹)) (λ q1 →
                           Σ (qinv (idfun S¹)) (λ q2 →
                           ¬ (q1 ≡ q2)))
qinv-space-disconnected = qinvId₁ , qinvId₂ , qinvId₁≢qinvId₂

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Remark: the non-triviality is due to ΩS¹ ≃ ℤ
-- ─────────────────────────────────────────────────────────────────────────────

-- The root cause of the non-contractibility is that ΩS¹ ≅ ℤ.
-- The linv component of a qinv(id_{S¹}) element specifies, for each s : S¹,
-- a path s ≡ s. At s = base, this is an element of ΩS¹ ≅ ℤ.
-- Two quasi-inverses that differ at the linv base-component by loop vs refl
-- are separated by the winding number invariant.

-- The space of quasi-inverses fibers over ΩS¹ at the linv-base component;
-- since ΩS¹ ≃ ℤ is not contractible (has more than one element), neither is
-- the total space.

-- Formal statement: winding distinguishes the two linv base values.
linv-base-distinguished :
  winding (fst (snd qinvId₁) base) ≡ winding (refl {x = base})
linv-base-distinguished = refl

linv-base-distinguished₂ :
  winding (fst (snd qinvId₂) base) ≡ winding loop
linv-base-distinguished₂ = refl

-- winding refl = pos 0, winding loop = pos 1 — these differ, so the
-- linv base components differ, so qinvId₁ ≠ qinvId₂.

{-
  What Cubical Agda demands here:
  - The separation of qinvId₁ and qinvId₂ requires PathP decomposition over
    the (abstract) g-path, then fromPathP to convert PathP to transport
    equations, then winding number arithmetic to derive a contradiction.
  - The Σ-type structure of qinv(f) forces explicit component tracking:
    cong fst extracts the g-path; cong (fst ∘ snd) extracts linv-pathP;
    cong (snd ∘ snd) extracts rinv-pathP. Each is a PathP over g-path.
  - Cubical Agda's fromPathP is crucial: it converts PathP A x y to a
    transport equation transport A x ≡ y, allowing composition of two
    such equations to derive refl ≡ loop.
  - Contrast with Coq: a structurally similar argument works via J-based
    transport; the PathP-to-transport conversion is `transportf_pathp`.
  - Contrast with Lean 4: in Prop/decidable equality, qinv(f) is
    automatically a subsingleton; all quasi-inverses are equal; neither
    the non-contractibility nor the separation theorem is statable.
-}
