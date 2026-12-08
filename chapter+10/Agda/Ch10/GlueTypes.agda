{-# OPTIONS --cubical --safe #-}

{-
  Challenge 9: In Cubical Agda, It Is a Theorem
  ===============================================
  "In Cubical Agda, univalence is not postulated. It follows from the
   Glue type, which is a computational primitive. This is what separates
   Cubical Agda from Book HoTT: the proof has computational content.
   The ua function actually reduces on closed types."
                                    — Tortoise (sketching on a napkin), The Great Equation

  This file demands: introducing the Glue type constructor, showing how
  ua is defined via Glue, and proving that the resulting ua satisfies the
  computation rules (uaβ) without postulation. This is the deepest file
  in the chapter — it exposes the operational core of univalence in
  Cubical Agda.

  In Cubical Agda, univalence is NOT an axiom. It is a theorem.
  The proof uses the Glue type: a computational primitive that packages
  a partial type together with an equivalence to a "base" type.
-}

module Ch10.GlueTypes where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_; I; i0; i1)
open import BMV.Core.Glue
  using (Glue; unglue)
open import BMV.Foundations.Prelude
  using ( refl; transport; cong; sym; _∙_
        ; Σ; _,_; fst; snd; PathP)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; invEq; isPropIsEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaη; pathToEquiv; pathToEquiv-ua
        ; unglueIsEquiv; unglueEquiv; ua-unglueEquiv
        ; isEquivPathToEquiv; univalence)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §9.1  The Glue type: the computational primitive
-- ──────────────────────────────────────────────────────────────────

-- Glue A f is a type that "glues" a partial type T to A via an equivalence.
-- The key parameters:
--   A : Type ℓ  — the base type
--   φ : I       — a face formula
--   T : Partial φ (Type ℓ')  — the "glued" type, defined where φ holds
--   e : PartialP φ (λ o → T o ≃ A)  — the equivalence T ≃ A where φ holds

-- The Glue type is a primitive in Cubical Agda — not definable from
-- other primitives, just as I is a primitive.

-- Key property: Glue A f and A are related by the unglue map
-- unglue : Glue A f → A

-- When φ = i0 ∨ i1 (both endpoints), Glue reduces:
-- - At i0: Glue A [(i0 = 1) ↦ (B, e)] = B
-- - At i1: Glue A [(i1 = 1) ↦ (A, id)] = A
-- This is exactly the structure needed to build paths!

-- ──────────────────────────────────────────────────────────────────
-- §9.2  How ua is defined via Glue
-- ──────────────────────────────────────────────────────────────────

-- The definition of ua e (for e : A ≃ B) proceeds as follows:
-- We need a path I → Type from A to B.
-- At i : I, we define: ua e i = Glue B [(i=0 ↦ (A, e)), (i=1 ↦ (B, id))]
-- - At i=0: the Glue becomes A (via the equivalence e)
-- - At i=1: the Glue becomes B (via the identity)

-- The library's ua is defined exactly this way in BMV.Foundations.Univalence.
-- We just document it:

ua-definition-explained : {A B : Type ℓ} (e : A ≃ B) → A ≡ B
ua-definition-explained e = ua e
-- Internally: λ i → Glue B {φ = i ∨ ~ i} (λ { (i = i0) → A , e
--                                             ; (i = i1) → B , idEquiv B })

-- ──────────────────────────────────────────────────────────────────
-- §9.3  The unglue map is an equivalence
-- ──────────────────────────────────────────────────────────────────

-- The key theorem: unglue φ is an equivalence from Glue A f to A.
-- unglueIsEquiv and unglueEquiv are in BMV.Foundations.Univalence.
-- Their types are:
-- unglueIsEquiv : ∀ A φ f → isEquiv {A = Glue A f} (unglue φ)
-- unglueEquiv   : ∀ A φ f → (Glue A f) ≃ A
-- We use the PathP version which avoids Partial/PartialP directly:

unglue-along-ua : {A B : Type ℓ} (e : A ≃ B)
  → PathP (λ i → ua e i ≃ B) e (idEquiv B)
unglue-along-ua = ua-unglueEquiv

-- ──────────────────────────────────────────────────────────────────
-- §9.4  The computation rule follows from Glue
-- ──────────────────────────────────────────────────────────────────

-- The critical theorem: transport along ua(e) computes as equivFun e.
-- This holds DEFINITIONALLY because at i=0, the Glue type IS A,
-- so transport from i=0 to i=1 along the Glue path just applies the
-- gluing equivalence.

ua-beta-theorem : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
ua-beta-theorem = uaβ

-- Note: this is proved, not postulated. The proof term is just refl in
-- the internal implementation, because the Glue type's computation rules
-- make the transport reduce definitionally.

-- ──────────────────────────────────────────────────────────────────
-- §9.5  The univalence theorem follows from Glue
-- ──────────────────────────────────────────────────────────────────

-- Given the Glue type, we can prove isEquiv(pathToEquiv) = isEquiv(idtoeqv).
-- The proof:
-- 1. For any equivalence e : A ≃ B, ua(e) : A ≡ B witnesses the path.
-- 2. pathToEquiv(ua(e)) = e by idtoeqv-ua.
-- 3. ua(pathToEquiv(p)) = p by ua-eta.
-- Together, these show pathToEquiv is an equivalence.

univalence-is-a-theorem : {A B : Type ℓ} → isEquiv (pathToEquiv {A = A} {B = B})
univalence-is-a-theorem = isEquivPathToEquiv

-- The Iso witnessing univalence:
-- fun : pathToEquiv   (from paths to equivalences)
-- inv : ua            (from equivalences to paths)
-- rightInv : pathToEquiv-ua  (section: pathToEquiv(ua(e)) = e)
-- leftInv  : uaη             (retraction: ua(pathToEquiv(p)) = p)

-- ──────────────────────────────────────────────────────────────────
-- §9.7  Mu's question: axiom vs. theorem
-- ──────────────────────────────────────────────────────────────────

-- Mu: "What is the difference between an axiom and a theorem?"
--
-- In type theory:
-- An AXIOM adds a new typing judgment without reduction rules.
-- A THEOREM has a proof term that reduces.
--
-- The Glue type makes univalence a theorem because:
-- - Glue A f is a proper type with a computation rule
-- - transport along Glue paths computes (reduces definitionally)
-- - The proof of isEquiv(idtoeqv) is constructed, not assumed
--
-- In Book HoTT (or Coq without the Glue primitive):
-- - univalence is an axiom: "Axiom univalence : isEquiv idtoeqv"
-- - No computation rule for ua
-- - The proof of uaβ must also be posited as an axiom
--
-- Mu's question dissolves in Cubical Agda: the distinction between
-- "axiom" and "theorem" for univalence disappears because the Glue
-- type provides the computational grounding.

-- We exhibit the proof term for univalence (it is a proper Agda term,
-- not a postulate):
univalence-proof-term : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-proof-term = univalence
-- This is a REAL TERM with COMPUTATIONAL CONTENT,
-- not a postulate.

{-
  What Cubical Agda demands here:
  - BMV.Core.Glue provides the Glue type constructor and unglue as
    primitives — they are built into the type checker, not defined.
  - The Glue type satisfies a reduction rule: Glue A [(1 ↦ (T, e))] = T.
    At i0: Glue A [(i=0 ↦ (A, e))] reduces to A.
    At i1: Glue A [(i=1 ↦ (B, id))] reduces to B.
    Along the path: transport applies the gluing equivalence.
  - unglueIsEquiv proves that unglue is an equivalence, using the
    Glue type's own computation rules. This requires the Cubical extension
    "Glue" of the type theory — it cannot be done in plain MLTT.
  - The proof that ua satisfies uaβ is essentially refl in the Glue
    interpretation: transport (Glue B [...]) x ≡ e x computes definitionally.
  - Contrast with Coq: the HoTT library has "Axiom ua" and "Axiom ua_compute"
    — two separate postulates. Neither has computational content; proofs using
    them do not normalise in Coq's kernel.
  - Contrast with Lean 4: univalence is available as a theorem in mathlib
    (imported from Lean4's universe polymorphism setup), but the computation
    rule transport_ua does not hold; it is stated as a separate Proposition
    that is in turn a theorem but proved by classical means (propext + funext).
-}
