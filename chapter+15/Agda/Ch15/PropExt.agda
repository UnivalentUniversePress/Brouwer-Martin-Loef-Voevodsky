{-
  Challenge 3 (Round 3): Propositional Extensionality
  ====================================================
  "Propositional extensionality says two propositions that imply each other
   are *equal as types*. The Mole means something different by equal."
   — Tortoise, Round 3

  This file demands: propositional extensionality derived from univalence
  (which in Cubical Agda is a THEOREM, not an axiom). The proof uses
  `isoToEquiv` on the biimplication, then applies `ua`. In Lean 4, `propext`
  is a primitive axiom independent of univalence.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.PropExt where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Univalence using (ua; hPropExt)
open import BMV.Foundations.Isomorphism using (Iso; isoToEquiv; iso)
open import BMV.Data.Sigma using (_×_)
open import BMV.Data.Sigma.Properties using (Σ≡Prop)

-- ─── Propositional extensionality ────────────────────────────────────────────
-- Two propositions that mutually imply each other are EQUAL AS TYPES.
-- This is a theorem in Cubical Agda, derived from the theorem `ua`.

-- The library already provides hPropExt; we re-prove it here to show the route.
propExt : {A B : Type} → isProp A → isProp B → (A → B) → (B → A) → A ≡ B
propExt propA propB f g = ua (isoToEquiv (iso f g (λ b → propB _ b) (λ a → propA _ a)))

-- ─── Propext does not require full univalence ─────────────────────────────────
-- hPropExt from the library is exactly what we want:
propExt-via-library : {A B : Type} → isProp A → isProp B → (A → B) → (B → A) → A ≡ B
propExt-via-library = hPropExt

-- ─── Checkpoint: how much of HoTT is already present before full univalence? ─
-- Propext requires only: (1) bi-implications form an iso, (2) isoToEquiv, (3) ua.
-- These are all available in Cubical Agda.

-- The type of propositions at a given universe level:
HProp : Type₁
HProp = Σ Type isProp

-- Two HProp-s are equal when their underlying types are mutually implicating.
-- This is propext at the structured level.
HProp-ext : {P Q : HProp} → (P .fst → Q .fst) → (Q .fst → P .fst) → P ≡ Q
HProp-ext {P} {Q} f g =
  Σ≡Prop (λ A → isPropIsProp) (propExt (P .snd) (Q .snd) f g)

-- ─── Consequences of propext ──────────────────────────────────────────────────

open import BMV.Data.Empty using (⊥; isProp⊥) renaming (rec to ⊥-rec)

-- Two propositions with the same h-level structure can be compared.
-- Specifically: ⊥ and any empty proposition are equal.
empty-prop-unique : {A : Type} → isProp A → (A → ⊥) → A ≡ ⊥
empty-prop-unique propA f =
  propExt propA isProp⊥ (λ a → ⊥-rec (f a)) ⊥-rec

-- Inhabited propositions are equal to ⊤ (the unit type).
-- Strategy: give the iso between A and Unit, use propExt.
open import BMV.Data.Unit renaming (Unit to ⊤; tt to unit; isPropUnit to isProp⊤)

inhabited-prop-is-unit : {A : Type} → isProp A → A → A ≡ ⊤
inhabited-prop-is-unit propA a =
  propExt propA isProp⊤ (λ _ → unit) (λ _ → a)

-- ─── The Mole's mistake ───────────────────────────────────────────────────────
-- The Mole says: "If two propositions are equivalent, they are equal."
-- He is ACCIDENTALLY RIGHT — but for the wrong reason.
-- What he MEANS is definitional equality; what propExt gives is propositional
-- equality (a term of the identity type).

-- These two propositions are equivalent but not definitionally equal:
-- P = ⊤ and Q = A for some inhabited prop A.
-- Propext says they are propositionally equal (there exists a path P ≡ Q).
-- The Mole cannot see the path; he only sees "both are true."

{-
  What Cubical Agda demands here:
  - `ua` is a THEOREM in Cubical Agda (proved via the Glue type), so propExt
    inherits its status as a theorem — not an axiom.
  - The proof explicitly constructs the path: we build an Iso, convert to an
    Equiv via isoToEquiv, then apply ua to get the path A ≡ B.
  - isProp ensures that the iso's round-trip laws hold: propA gives the
    coherence for the left round-trip, propB for the right.
  - In Coq + HoTT, propExt also follows from univalence — but univalence is an
    axiom there, so propExt is also axiomatic. The logical structure is the same;
    the computational status differs.
  - In Lean 4, `propext` is a primitive axiom (not derived from univalence).
    It has no computation rule; transport along a propext path does not reduce.
    In Cubical Agda, transport along `propExt propA propB f g` reduces to
    applying f (or g), because it is transport along `ua (isoToEquiv ...)`.
-}
