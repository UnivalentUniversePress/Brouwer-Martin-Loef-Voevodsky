{-
  Challenge 4: The Half-Adjoint
  ==============================
  "One translation is passed with a covering note: 'correction applied
   with triangle.' The document passes cleanly."
  — Round 4, The Translator's Paradox

  This file demands: the definition of ishae(f) — a quasi-inverse with one
  coherence triangle — and the proof that ishae(f) is a mere proposition.
  The coherence condition `com : ∀ a → cong f (linv a) ≡ rinv (f a)` is the
  key: it triangulates the composition of linv and rinv, ensuring the two
  homotopies are compatible. The isProp proof uses `isPropIsHAEquiv` from
  BMV.Foundations.Equiv.Properties.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.HalfAdjoint where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; equivProof; idEquiv)
open import BMV.Foundations.Equiv.HalfAdjoint
  using (isHAEquiv; HAEquiv; iso→HAEquiv; equiv→HAEquiv)
open import BMV.Foundations.Equiv.Properties
  using (isPropIsHAEquiv)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isProp×; isPropΠ2)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)

-- Import from earlier challenges
open import Ch9.QuasiInverse
  using (qinv; qinvId₁; qinvId₂; loopAt; refl≢loop)
open import Ch9.HomotopyEquiv
  using (_~_; qinv→Iso)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  The half-adjoint equivalence type
-- ─────────────────────────────────────────────────────────────────────────────

-- ishae(f) = Σ (g : B → A) × (η : g∘f ~ id_A) × (ε : f∘g ~ id_B)
--              × (τ : ∀ a, cong f (η a) ≡ ε (f a))
--
-- The coherence condition τ (the "triangle") says:
-- the two ways to go from f(g(f a)) to f a are equal.
-- This is the half-adjoint condition: one of the two possible triangles.

-- In the foundation, isHAEquiv is defined in BMV.Foundations.Equiv.HalfAdjoint:
-- record isHAEquiv (f : A → B) : Type _ where
--   field
--     g   : B → A
--     linv : ∀ a → g (f a) ≡ a
--     rinv : ∀ b → f (g b) ≡ b
--     com  : ∀ a → cong f (linv a) ≡ rinv (f a)

-- We use the library definition directly.

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The coherence triangle: why it suffices
-- ─────────────────────────────────────────────────────────────────────────────

-- The qinv type has both linv and rinv but no coherence between them.
-- The half-adjoint adds com : ∀ a → cong f (linv a) ≡ rinv (f a).
-- This "triangle" makes the two homotopies compatible:
-- it identifies the path (f applied to linv) with the rinv at (f a).

-- A quasi-inverse can be upgraded to a half-adjoint equivalence.
-- The key insight: from qinv, we can modify the linv to satisfy the triangle.
-- The foundation provides iso→HAEquiv for this.

qinv→HAEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → qinv f → HAEquiv A B
qinv→HAEquiv f q = iso→HAEquiv (qinv→Iso f q)

-- Extract isHAEquiv from HAEquiv.
HAEquiv→isHAEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
                  → HAEquiv A B → Σ (A → B) isHAEquiv
HAEquiv→isHAEquiv hae = fst hae , snd hae

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  ishae(f) is a mere proposition
-- ─────────────────────────────────────────────────────────────────────────────

-- THE KEY THEOREM: isHAEquiv f is a proposition.
-- This is the first definition of equivalence that is provably propositional.
-- Proof uses isPropIsHAEquiv from BMV.Foundations.Equiv.Properties.

-- This is proved in the library via:
-- 1. Fix the g component: g is uniquely determined up to homotopy once f is given.
-- 2. The (linv, rinv, com) triple is then a proposition by contractibility
--    of the homotopy spaces when f is an equivalence.

ishae-is-prop : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isProp (isHAEquiv f)
ishae-is-prop f = isPropIsHAEquiv

-- Contrast with qinv: qinv(f) is NOT a proposition (shown in Challenge 1).
-- ishae(f) adds the coherence triangle and this additional data kills the ambiguity.

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The identity function has a canonical half-adjoint structure
-- ─────────────────────────────────────────────────────────────────────────────

idHAE : ∀ {ℓ} {A : Type ℓ} → isHAEquiv (idfun A)
idHAE = record
  { g    = idfun _
  ; linv = λ _ → refl
  ; rinv = λ _ → refl
  ; com  = λ _ → refl  -- cong id refl ≡ refl, definitionally
  }

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  The coherence triangle in action
-- ─────────────────────────────────────────────────────────────────────────────

-- The com field requires: cong f (linv a) ≡ rinv (f a)
-- Written out: the path f(g(f a)) →[cong f (linv a)]→ f a
--                 equals the path f(g(f a)) →[rinv (f a)]→ f a.
-- This is the commutativity of the triangle:
--
--       g(f a) ——linv——> a
--          |               |
--     cong f             id (f applied)
--          |               |
--       f(g(f a)) ——rinv(fa)——> f a

-- For the identity function, this triangle collapses to refl ≡ refl (trivial).
-- For a non-trivial function, the triangle encodes a genuine coherence.

-- The Crab (Round 4): "One coherence triangle is exactly what is needed —
-- neither more nor less — to make the type of equivalences propositional."

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Converting ishae to an equivalence (≃)
-- ─────────────────────────────────────────────────────────────────────────────

-- A half-adjoint equivalence gives a full ≃.
isHAEquiv→Equiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
                → isHAEquiv f → A ≃ B
isHAEquiv→Equiv f hae = isoToEquiv (record
  { fun     = f
  ; inv     = isHAEquiv.g hae
  ; rightInv = isHAEquiv.rinv hae
  ; leftInv  = isHAEquiv.linv hae
  })

{-
  What Cubical Agda demands here:
  - The com field of isHAEquiv is a genuine path cong f (linv a) ≡ rinv (f a);
    in Cubical Agda, this is a function I → I → B (a square), not a proof term.
  - isPropIsHAEquiv is proved in BMV.Foundations.Equiv.Properties using
    the contractibility of homotopy spaces: when f has an isHAEquiv structure,
    the fibers of the comparison map are contractible, so the total type is prop.
  - The proof that qinv → ishae works by taking the Iso (via iso→HAEquiv) and
    adjusting the linv to satisfy the com condition. This adjustment is the key
    step that removes the freedom in the inverse choice.
  - The cong f (linv a) ≡ rinv (f a) condition has a computational interpretation:
    applying transport along (cong f (linv a)) to a term gives the same result
    as applying transport along (rinv (f a)).
  - Contrast with Coq: the same proof works structurally; isPropIsHAEquiv is also
    available in the HoTT library. The triangle coherence has no computational
    interpretation (transport has no reduction on axiom paths).
  - Contrast with Lean 4: isHAEquiv lives in Prop; the com field is erased; all
    half-adjoint structures are equal by proof-irrelevance. The isProp proof is
    trivial but the propositional content is lost.
-}
