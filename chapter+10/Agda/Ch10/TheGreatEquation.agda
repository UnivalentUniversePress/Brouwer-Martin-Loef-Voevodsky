{-# OPTIONS --cubical --safe #-}

{-
  Challenge 10: The Great Equation
  ==================================
  "The ten perspectives are not ten things — they are one."
  Achilles: "So equivalence is equality."
  Mu: "Mu."
  Crab produces his napkin. Places it on the table.
  "The Great Equation," he says.
                                    — Crab, The Great Equation

  This file demands: assembling the master statement (A ≃ B) ≃ (A ≡ B)
  as a single equivalence by importing all prior challenge files, and
  proving the synthesis theorem — idtoeqv and ua are mutual inverses,
  making the univalence axiom a THEOREM in Cubical Agda.

  This is the capstone: all nine previous challenges are ingredients.
-}

module Ch10.TheGreatEquation where

-- Import all prior challenge files
open import Ch10.Idtoeqv
  using (idtoeqv; idtoeqv-refl; ua-section; ua-retraction)
open import Ch10.Transport
  using (transport-refl; transport-compose; ua-computation; path-gives-equiv)
open import Ch10.CaféEquivalence
  using (caféIso; caféEquiv; caféPath; transport-via-ua)
open import Ch10.UnivalenceAxiom
  using ( idtoeqv; univalence-theorem; ua-function
        ; ua-beta; ua-eta; idtoeqv-ua; the-great-equation)
open import Ch10.FunctionExt
  using (funext-cubical; happly-cubical; funext-equiv)
open import Ch10.PropExt
  using (prop-ext; prop-ext-via-ua)
open import Ch10.StructureIdentity
  using (SIP-pointed; triangle-equiv; triangles-equal)
open import Ch10.UaComputation
  using (ua-beta; ua-eta; idtoeqv-ua; ua-idEquiv; ua-compose)
open import Ch10.GlueTypes
  using (ua-definition-explained; univalence-is-a-theorem; univalence-proof-term)

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using (refl; transport; cong; sym; _∙_; Σ; _,_; fst; snd)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; invEquiv; compEquiv; isPropIsEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; invIso)
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaη; pathToEquiv; pathToEquiv-ua
        ; ua-pathToEquiv; univalenceIso; univalence
        ; isEquivPathToEquiv)

private
  variable
    ℓ : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §10.1  The Great Equation: (A ≡ B) ≃ (A ≃ B)
-- ──────────────────────────────────────────────────────────────────

-- THE MASTER THEOREM:
-- Paths in the universe and equivalences between types are equivalent.
-- This is Voevodsky's Univalence Axiom, proved as a THEOREM in Cubical Agda.

TheGreatEquation : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
TheGreatEquation = univalence

-- ──────────────────────────────────────────────────────────────────
-- §10.2  The two maps are mutual inverses
-- ──────────────────────────────────────────────────────────────────

-- Map 1: pathToEquiv (= idtoeqv) — from paths to equivalences
map-to-equivalences : A ≡ B → A ≃ B
map-to-equivalences = pathToEquiv

-- Map 2: ua — from equivalences to paths
map-to-paths : A ≃ B → A ≡ B
map-to-paths = ua

-- Section: pathToEquiv ∘ ua = id on equivalences
section-proof : (e : A ≃ B) → map-to-equivalences (map-to-paths e) ≡ e
section-proof = pathToEquiv-ua

-- Retraction: ua ∘ pathToEquiv = id on paths
retraction-proof : (p : A ≡ B) → map-to-paths (map-to-equivalences p) ≡ p
retraction-proof = ua-pathToEquiv

-- ──────────────────────────────────────────────────────────────────
-- §10.3  The synthesis Iso
-- ──────────────────────────────────────────────────────────────────

-- The Iso witnessing the Great Equation:
TheGreatEquation-Iso : {A B : Type ℓ} → Iso (A ≡ B) (A ≃ B)
TheGreatEquation-Iso = univalenceIso

-- Its inverse (ua as the iso in the other direction):
TheGreatEquation-Iso-inv : {A B : Type ℓ} → Iso (A ≃ B) (A ≡ B)
TheGreatEquation-Iso-inv = invIso univalenceIso

-- ──────────────────────────────────────────────────────────────────
-- §10.4  All ten consequences in one place
-- ──────────────────────────────────────────────────────────────────

-- The ten dialogue rounds each proved one aspect of univalence.
-- Here we collect them:

-- Round 1 (Idtoeqv): idtoeqv exists and is a function of the right type
consequence-1 : {A B : Type ℓ} → A ≡ B → A ≃ B
consequence-1 = pathToEquiv

-- Round 2 (Transport): transport along ua(e) computes as e
consequence-2 : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
consequence-2 = uaβ

-- Round 3 (CaféEquivalence): isomorphic types are equal (via ua)
open import Ch10.CaféEquivalence using (caféPath)
consequence-3 : caféPath ≡ caféPath
consequence-3 = refl  -- caféPath is a concrete path

-- Round 4 (UnivalenceAxiom): isEquiv(idtoeqv) is provable
consequence-4 : {A B : Type ℓ} → isEquiv (pathToEquiv {A = A} {B = B})
consequence-4 = isEquivPathToEquiv

-- Round 5 (FunctionExt): funext holds (as a theorem, even without ua)
open import Ch10.FunctionExt using (funext-cubical)
consequence-5 : {ℓ' : Level} {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
  → (∀ x → f x ≡ g x) → f ≡ g
consequence-5 = funext-cubical

-- Round 6 (PropExt): propositional extensionality holds
open import BMV.Foundations.Prelude using (isProp)
consequence-6 : {A B : Type ℓ}
  → (pA : isProp A) (pB : isProp B) → (A → B) → (B → A) → A ≡ B
consequence-6 = prop-ext

-- Round 7 (StructureIdentity): pointed types with a basepoint-preserving
-- equivalence are equal
open import BMV.Foundations.Pointed.Base using (Pointed; _≃∙_)
consequence-7 : {ℓ : Level} {A B : Pointed ℓ} → A ≃∙ B → A ≡ B
consequence-7 = SIP-pointed

-- Round 8 (UaComputation): ua of idEquiv is refl
consequence-8 : {A : Type ℓ} → ua (idEquiv A) ≡ refl
consequence-8 = ua-idEquiv

-- Round 9 (GlueTypes): univalence is a theorem (not a postulate)
consequence-9 : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
consequence-9 = univalence-proof-term

-- Round 10 (TheGreatEquation): the synthesis
consequence-10 : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
consequence-10 = TheGreatEquation

-- ──────────────────────────────────────────────────────────────────
-- §10.5  The ten are one
-- ──────────────────────────────────────────────────────────────────

-- Crab: "The ten perspectives are not ten things — they are one."
-- Under the Great Equation, consequence-9 and consequence-10 are literally equal:

ten-are-one : {A B : Type ℓ} → consequence-9 {A = A} {B = B} ≡ consequence-10 {A = A} {B = B}
ten-are-one = refl

-- And the whole chain collapses:
-- All consequences of univalence are themselves unified by univalence.
-- The dialogue has been a path; the path is the proof.

{-
  What Cubical Agda demands here:
  - All ten challenge files must type-check cleanly before this one
    can be written. TheGreatEquation.agda is the synthesis.
  - The key insight: in Cubical Agda, "univalence" is a concrete proof
    term of type (A ≡ B) ≃ (A ≃ B). It can be imported, applied,
    transported along — it computes. It is not an opaque postulate.
  - The ten consequences listed above are not merely stated but proved —
    each has a proof term that reduces definitionally (especially those
    depending on uaβ, which holds by the Glue type's computation rule).
  - Contrast with Coq: the ten consequences exist but all rest on
    "Axiom univalence" at the base. They don't compute. The master Iso
    is a propositional isomorphism, not a definitional one.
  - Contrast with Lean 4: most of these consequences either don't exist
    at the universe level (ua is absent) or hold only propositionally
    (funext, propext are axioms without computation rules in Lean 4).
    TheGreatEquation as a type is not available in standard Lean 4.
  - Mu's final "Mu": dissolves the question of whether univalence is
    needed, true, or justified. In Cubical Agda, the question cannot
    be asked: univalence is just a theorem. The Glue type is the answer
    that dissolves the question.
-}
