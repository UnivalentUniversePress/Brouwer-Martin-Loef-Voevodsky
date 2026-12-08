{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: The Map That Needs an Inverse
  ===========================================
  "What kind of thing is an equation between an equivalence and an equality?
   The map exists — idtoeqv takes a path and gives you an equivalence. Univalence
   says this map has an inverse. But first: does the map exist?"
                                    — Crab, The Great Equation

  This file demands: that we define the natural map idtoeqv : (A ≡ B) → (A ≃ B)
  using only the structure already present in Cubical Agda — transport along the
  identity function. The interval I makes this map definitionally computable.
  Univalence is the assertion that this map is an equivalence; setting it up
  requires recognising that idtoeqv is already in the library as pathToEquiv.
-}

module Ch10.Idtoeqv where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using (refl; transport; subst; cong; sym; _∙_; J; JRefl)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; invEquiv; compEquiv)
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaη; pathToEquiv; pathToEquivRefl
        ; pathToEquiv-ua; ua-pathToEquiv
        ; univalence; univalenceStatement; isEquivPathToEquiv
        ; eqweqmap; eqweqmapid)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)

private
  variable
    ℓ : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The natural map idtoeqv : (A ≡ B) → (A ≃ B)
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "Given a path p : A ≡ B in the universe, we can transport
-- along p to get a function A → B. And that function is an equivalence
-- because transport along any path is an equivalence."

-- In Cubical Agda, this is pathToEquiv (also called eqweqmap).
-- We define it explicitly to show what it does.

idtoeqv : A ≡ B → A ≃ B
idtoeqv = pathToEquiv

-- The computation: idtoeqv refl is the identity equivalence
-- Proof: by pathToEquivRefl.
idtoeqv-refl : {A : Type ℓ} → idtoeqv (refl {x = A}) ≡ idEquiv A
idtoeqv-refl = pathToEquivRefl

-- The underlying function of idtoeqv p is just transport p
idtoeqv-is-transport : (p : A ≡ B) (x : A) → equivFun (idtoeqv p) x ≡ transport p x
idtoeqv-is-transport p x = refl

-- ──────────────────────────────────────────────────────────────────
-- §1.2  Tortoise's observation: idtoeqv is functorial in paths
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "idtoeqv sends concatenation of paths to composition of equivalences.
--            It respects the groupoid structure of the path space."

-- idtoeqv (refl) = id
idtoeqv-functorial-refl : {A : Type ℓ} → idtoeqv (refl {x = A}) ≡ idEquiv A
idtoeqv-functorial-refl = pathToEquivRefl

-- idtoeqv (sym p) = invEquiv (idtoeqv p)
-- Proof strategy: both sides agree on ua e for any equivalence e,
-- and ua is surjective (by ua-retraction). We use J at refl:
-- idtoeqv (sym refl) = idtoeqv refl = idEquiv A = invEquiv (idEquiv A)
--                    = invEquiv (idtoeqv refl)
-- where the key step uses invEquivIdEquiv.
idtoeqv-functorial-sym : (p : A ≡ B) → idtoeqv (sym p) ≡ invEquiv (idtoeqv p)
idtoeqv-functorial-sym {A = A} p =
  J (λ B p → idtoeqv (sym p) ≡ invEquiv (idtoeqv p))
    (pathToEquivRefl ∙ sym (invEquivIdEquiv A) ∙ cong invEquiv (sym pathToEquivRefl))
    p
  where open import BMV.Foundations.Equiv using (invEquivIdEquiv)

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The question univalence answers
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "So we just need to prove idtoeqv has an inverse. That gives
--            us ua : (A ≃ B) → (A ≡ B). Then the two form an equivalence."

-- The Univalence Axiom stated as: idtoeqv is an equivalence.
-- In Cubical Agda this is a THEOREM (not an axiom) — it follows
-- from the Glue type.

univalence-as-isEquiv-idtoeqv : {A B : Type ℓ} → isEquiv (idtoeqv {A = A} {B = B})
univalence-as-isEquiv-idtoeqv = isEquivPathToEquiv

-- The full univalence theorem: paths and equivalences are equivalent.
-- Both directions are inverses: ua after idtoeqv and idtoeqv after ua.

ua-section : (e : A ≃ B) → idtoeqv (ua e) ≡ e
ua-section = pathToEquiv-ua

ua-retraction : (p : A ≡ B) → ua (idtoeqv p) ≡ p
ua-retraction = ua-pathToEquiv

-- ──────────────────────────────────────────────────────────────────
-- §1.4  The equivalence of paths and equivalences
-- ──────────────────────────────────────────────────────────────────

-- The univalence axiom as a single equivalence type:
-- (A ≡ B) ≃ (A ≃ B)

univalence-equiv : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-equiv = univalence

-- Crab: "The map idtoeqv needs an inverse. The inverse is ua.
--        Together they form an equivalence. That is the Great Equation:
--        (A ≡ B) ≃ (A ≃ B)."

{-
  What Cubical Agda demands here:
  - The interval I and transport make idtoeqv definitionally computable:
    idtoeqv refl reduces to idEquiv on the nose, not just propositionally.
  - pathToEquiv is in BMV.Foundations.Univalence; it uses the Glue
    type constructor internally to make idtoeqv an equivalence (not merely
    a function with an inverse up to propositional equality).
  - univalenceStatement proves isEquiv idtoeqv as a theorem, not a postulate.
    This is Cubical Agda's defining advantage: in Coq+HoTT, this is a postulate;
    in Lean 4+Mathlib, it is imported as an opaque axiom.
  - The names eqweqmap (= pathToEquiv = idtoeqv) reflect the library's
    terminology; Agda has no built-in "idtoeqv" — we define it as pathToEquiv.
  - Contrast with Coq: univalence is declared as Axiom; idtoeqv and ua exist
    as functions but their inverse relationship is posited, not proved.
  - Contrast with Lean 4: Equiv.funext_iff and related lemmas exist, but
    the general (A ≡ B) ≃ (A ≃ B) requires importing Mathlib.Logic.Equiv.Basic
    and relies on propext + funext; ua does not compute.
-}
