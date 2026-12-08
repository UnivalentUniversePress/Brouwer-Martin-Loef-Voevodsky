{-# OPTIONS --cubical --safe #-}

{-
  Challenge 10: HoTT Book Axioms
  ================================
  "The axioms are theorems. Univalence: proved via Glue types. Function
   extensionality: proved via the interval. Propositional extensionality:
   derived from univalence. One assumption does not come along —
   propositional resizing, which the Book uses in a few marked places.
   Cubical Agda does not prove it; its universes stay predicative. But
   nothing in this dream needed it."
                                           — Tortoise, The Mathematician's Dream

  This file formalises the axiom comparison between the HoTT Book and
  Cubical Agda. Every axiom of Book HoTT is either:
  (a) a theorem in Cubical Agda (proved from primitives), or
  (b) not a theorem, but also never needed here (propositional resizing —
      Cubical Agda's universes are predicative).
  This file documents the exact status of each axiom.
-}

module Ch11.HoTTBookAxioms where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1; ~_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt; funExt⁻
        ; isProp; isSet; isContr; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; invEq; idEquiv; isEquiv
        ; propBiimpl→Equiv; equivEq)
open import BMV.Foundations.Univalence
  using (ua; uaβ; ~uaβ; univalence; pathToEquiv; uaη; hPropExt)
open import BMV.Foundations.HLevels
  using (isPropIsSet)
open import BMV.Foundations.Prelude
  using (isPropIsProp)
open import BMV.Functions.FunExtEquiv
  using (funExtEquiv)

private
  variable
    ℓ ℓ' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §10.1  Axiom 1 of Book HoTT: Univalence
-- ──────────────────────────────────────────────────────────────────────────
-- HoTT Book: "Axiom 2.10.3 (Univalence Axiom): idtoeqv is an equivalence."
-- Cubical Agda status: THEOREM (proved via Glue types, no axiom needed).

-- THEOREM (Univalence): The map pathToEquiv : (A ≡ B) → (A ≃ B) is an equivalence.
axiom1-univalence : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
axiom1-univalence = univalence
-- Proof: Cubical Agda's Glue type provides the inverse ua and the computation
-- rules uaβ and uaη. This is a theorem, NOT a postulate.

-- The ua direction:
book-ua : {A B : Type ℓ} → A ≃ B → A ≡ B
book-ua = ua

-- The computation rule (a proved propositional equality — via transportRefl;
-- not definitional, but closed instances evaluate by canonicity):
book-uaβ : {A B : Type ℓ} (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
book-uaβ = uaβ

-- ──────────────────────────────────────────────────────────────────────────
-- §10.2  Axiom 2 of Book HoTT: Function Extensionality
-- ──────────────────────────────────────────────────────────────────────────
-- HoTT Book: funext is stated as Theorem 2.9.3 and treated as an axiom in some
-- formulations. Cubical Agda status: THEOREM (proved via the interval I).

-- The pointwise homotopy type:
_∼_ : {A : Type ℓ} {B : A → Type ℓ'} (f g : (x : A) → B x) → Type (ℓ-max ℓ ℓ')
f ∼ g = ∀ x → f x ≡ g x

-- THEOREM (Function Extensionality): homotopic functions are equal.
axiom2-funext : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
              → f ∼ g → f ≡ g
axiom2-funext h = funExt h
-- Proof: λ i → λ x → h x i. This uses the interval I with endpoints i0, i1.
-- The path is definitionally a function I → (A → B). No axiom needed.

-- The computation rule: happly (funext h) x = h x (by refl):
axiom2-funext-computes : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
                        → (h : f ∼ g) (x : A)
                        → funExt⁻ (funExt h) x ≡ h x
axiom2-funext-computes h x = refl
-- refl works because funExt⁻ (funExt h) x = h x definitionally in Cubical Agda.

-- The full equivalence (funExt is part of an iso):
axiom2-funext-equiv : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
                    → (f ∼ g) ≃ (f ≡ g)
axiom2-funext-equiv = funExtEquiv

-- ──────────────────────────────────────────────────────────────────────────
-- §10.3  Axiom 3 of Book HoTT: Propositional Extensionality
-- ──────────────────────────────────────────────────────────────────────────
-- HoTT Book: Corollary 3.3.4. In Coq, propext may be added as an axiom.
-- Cubical Agda status: THEOREM (derived from univalence).

-- THEOREM (Propositional Extensionality): logically equivalent mere propositions
-- are equal as types.
axiom3-propext : {P Q : Type ℓ}
              → isProp P → isProp Q
              → (P → Q) → (Q → P)
              → P ≡ Q
axiom3-propext hP hQ f g = hPropExt hP hQ f g
-- Proof: hPropExt = ua ∘ propBiimpl→Equiv.
-- propBiimpl→Equiv constructs an equivalence from a biimplication between props.
-- ua then gives the path. This is a theorem.

-- ──────────────────────────────────────────────────────────────────────────
-- §10.4  Axiom 4 of Book HoTT: Propositional Resizing
-- ──────────────────────────────────────────────────────────────────────────
-- HoTT Book: the assertion that every mere proposition is equivalent to one
-- in the lowest universe. This is used to control universe levels.
-- Cubical Agda status: NOT A THEOREM — and simply NOT NEEDED here.
-- Cubical Agda's universes are PREDICATIVE: propositional resizing is an
-- impredicativity principle, and it is neither provable nor built in.
-- Universe polymorphism is NOT a substitute for it: polymorphism lets us
-- state each lemma at every level ℓ, but it does not squeeze a proposition
-- in Type ℓ down into Type ℓ-zero, which is exactly what resizing asserts.
-- Resizing is consistent with univalence and could be postulated (at the
-- cost of --safe and of computational content), but nothing in this
-- development requires it.

-- The resizing statement (for documentation only — we neither prove nor use it):
-- ∀ (P : Type ℓ), isProp P → Σ (Q : Type ℓ-zero) (isProp Q × (P ≃ Q))
-- This says every proposition is equivalent to one in the smallest universe.
-- In this development every proposition is used at its own level, so the
-- question of resizing never arises.

-- We note instead that isProp is itself propositional:
isProp-isProp : {A : Type ℓ} → isProp (isProp A)
isProp-isProp = isPropIsProp

-- And isSet is propositional:
isProp-isSet : {A : Type ℓ} → isProp (isSet A)
isProp-isSet = isPropIsSet

-- ──────────────────────────────────────────────────────────────────────────
-- §10.5  The comparison table
-- ──────────────────────────────────────────────────────────────────────────

{-
  COMPARISON: HoTT Book Axioms vs Cubical Agda

  | Axiom                  | HoTT Book Status     | Cubical Agda Status              |
  |------------------------|----------------------|----------------------------------|
  | Univalence             | AXIOM (2.10.3)       | THEOREM (Glue types)             |
  | Function extensionality| AXIOM/Theorem (2.9.3)| THEOREM (interval I)             |
  | Propositional ext.     | Corollary (3.3.4)    | THEOREM (from univalence)        |
  | Propositional resizing | AXIOM (3.5)          | NOT A THEOREM — unused here (predicative universes) |

  Three of the Book's axioms are theorems in Cubical Agda. The fourth,
  propositional resizing, is NOT provable — Cubical Agda's universes are
  predicative — but this development never needs it.
  This is the content of Tortoise's line: "The axioms are theorems...
  One assumption does not come along — propositional resizing."
-}

-- ──────────────────────────────────────────────────────────────────────────
-- §10.6  Consistency and computability
-- ──────────────────────────────────────────────────────────────────────────

-- Achilles: "So everything we have been doing is consistent?"
-- Tortoise: "Consistent and computable."

-- The three key properties of Cubical Agda that the dialogue establishes:

-- (1) Consistent: there is no proof of False.
-- This follows from the model in simplicial/cubical sets.
-- (We cannot formalise this inside the system, but the --safe flag
-- ensures no inconsistent postulates are added.)

-- (2) Computable: closed terms evaluate to values (canonicity, Huber 2019).
-- The uaβ rule below is a proved propositional equality — not definitional —
-- and its closed instances actually compute.
example-computation : {A B : Type ℓ} (e : A ≃ B) (x : A)
                    → transport (ua e) x ≡ equivFun e x
example-computation e x = uaβ e x   -- proved, not assumed

-- (3) All HoTT Book axioms are derived:
-- axiom1-univalence : univalence ✓ THEOREM
-- axiom2-funext : function extensionality ✓ THEOREM
-- axiom3-propext : propositional extensionality ✓ THEOREM
-- Axiom 4 (propositional resizing) : not a theorem; never needed here ✓

{-
  What Cubical Agda demands here:
  - All four HoTT Book axioms must be provable from first principles or
    declared unnecessary. The --safe flag prevents any new axiom postulates.
  - The interval type I (with i0, i1, ~) is the only new primitive needed
    beyond standard MLTT. From it, funExt follows.
  - The Glue type is the only new type former needed beyond standard MLTT.
    From it, univalence follows, and then propext.
  - Propositional resizing is NOT handled by universe polymorphism —
    polymorphism is not impredicativity. Cubical Agda's universes are
    predicative and resizing is not a theorem. Quantifying over all
    universes lets each lemma be stated at every level, which is why this
    development never needs to resize; but a proposition in Type ℓ is not
    thereby made equivalent to one in Type ℓ-zero.
  - Contrast with Book HoTT: all four axioms must be added separately;
    their mutual consistency is established by the simplicial sets model;
    but computation is not definitional (no reduction rules for transport).
  - Contrast with Lean 4: funext and propext are axioms; univalence is not
    available for Type; the HoTT Book foundation cannot be reproduced in Lean 4.
    Lean 4 is a different foundation (not univalent).
-}
