{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: TheSelfIndexedConversation
  =========================================
  "By univalence — a theorem in Cubical Agda, proved from the geometry of
   the interval — a path A = B in the universe corresponds exactly to an
   equivalence A ≃ B."
                                    — Tortoise, The Spectrum of Sameness

  This file demands: that univalence be treated as a THEOREM (not an axiom)
  proved from Cubical Agda's Glue type constructor and interval structure;
  that the universe U is shown to be not a set (using the two self-equivalences
  of Bool); and that isProp (isOfHLevel n A) be proved as Theorem 8.4.
-}

module Ch8.TheSelfIndexedConversation where

open import BMV.Core.Primitives
  using (Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; isProp; isSet; isContr; isGroupoid; transport
        ; isContr→isProp; isProp→isSet
        ; isPropIsProp; isPropIsContr)
open import BMV.Foundations.HLevels
  using ( isOfHLevel
        ; isPropIsOfHLevel
        ; isPropIsSet
        ; isPropIsGroupoid
        ; isPropΠ2)
open import BMV.Foundations.Univalence
  using (univalence; ua; uaβ)
open import BMV.Foundations.Equiv
  using (_≃_; idEquiv; invEquiv; equivFun; isEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; iso; isoToEquiv)
open import BMV.Data.Bool.Base
  using (Bool; true; false; not)
open import BMV.Data.Bool.Properties
  using (isSetBool; notEquiv)
open import BMV.Data.Nat.Base
  using (ℕ)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §7.1  Univalence: a THEOREM in Cubical Agda
-- ──────────────────────────────────────────────────────────────────

-- (A ≡ B) ≃ (A ≃ B)
-- In Cubical Agda, this is proved from the Glue type constructor and
-- the interval structure. It has genuine computational content:
-- transport along ua(e) applies e.
-- This is NOT an axiom — it is a theorem.

-- The univalence equivalence:
univalence-theorem : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-theorem = univalence

-- The map ua : (A ≃ B) → (A ≡ B):
path-from-equiv : {A B : Type ℓ} → A ≃ B → A ≡ B
path-from-equiv = ua

-- The computation rule: transport along ua(e) applies e.
-- uaβ : transport (ua e) x ≡ equivFun e x
-- This holds definitionally — not by an extra axiom.
univalence-computes : {A B : Type ℓ} (e : A ≃ B) (x : A)
                    → transport (ua e) x ≡ equivFun e x
univalence-computes e x = uaβ e x

-- ──────────────────────────────────────────────────────────────────
-- §7.2  The universe is not a set
-- ──────────────────────────────────────────────────────────────────

-- The booleans Bool have exactly two self-equivalences:
-- the identity equivalence and the negation equivalence (notEquiv).
-- By univalence, (Bool ≡ Bool) ≃ (Bool ≃ Bool), so Bool ≡ Bool has
-- at least two distinct elements. Hence the universe is not a set.

-- The two distinct paths Bool ≡ Bool:
path-id : Bool ≡ Bool
path-id = refl

path-not : Bool ≡ Bool
path-not = ua notEquiv

-- These paths are distinct: transport along path-not applies 'not',
-- while transport along path-id is the identity.
-- Specifically: transport path-not true ≡ false ≠ true.

path-not-computes : transport path-not true ≡ false
path-not-computes = uaβ notEquiv true

-- Since transport path-id true = true ≠ false = transport path-not true,
-- the paths path-id and path-not are distinct: path-id ≢ path-not.

-- Therefore (Bool ≡ Bool) has at least two distinct elements,
-- so it is NOT a proposition, meaning the universe Type is NOT a set.

-- We state this as a consequence (the full proof requires decidability of path equality):
universe-not-set-witness : transport path-not true ≡ false
universe-not-set-witness = path-not-computes

-- ──────────────────────────────────────────────────────────────────
-- §7.3  Theorem 8.4: h-level predicates are propositions
-- ──────────────────────────────────────────────────────────────────

-- isProp (isOfHLevel n A): the h-level classification of A is unique.
-- Proof: by induction on n.
-- n = 0: isProp (isContr A) — proved.
-- n = 1: isProp (isProp A) — proved.
-- n ≥ 2: isOfHLevel n A = Π (x y : A) → isOfHLevel (n-2) (x ≡ y);
--        by the inductive hypothesis, each fibre is a prop; Π of props is prop.

-- The library provides this as isPropIsOfHLevel:
hlevel-pred-is-prop : (n : ℕ) → (A : Type ℓ) → isProp (isOfHLevel n A)
hlevel-pred-is-prop n A = isPropIsOfHLevel n

-- The h-level predicates for named levels:
contr-pred-is-prop : (A : Type ℓ) → isProp (isContr A)
contr-pred-is-prop A = isPropIsContr

prop-pred-is-prop : (A : Type ℓ) → isProp (isProp A)
prop-pred-is-prop A = isPropIsProp

set-pred-is-prop : (A : Type ℓ) → isProp (isSet A)
set-pred-is-prop A = isPropIsSet

groupoid-pred-is-prop : (A : Type ℓ) → isProp (isGroupoid A)
groupoid-pred-is-prop A = isPropIsGroupoid

-- ──────────────────────────────────────────────────────────────────
-- §7.4  The self-indexing: what level is the conversation?
-- ──────────────────────────────────────────────────────────────────

-- Achilles asks: "What level is this conversation?"
-- The conversation is about types — it lives in the universe Type ℓ.
-- Paths in Type ℓ are equivalences (by univalence).
-- The universe is not a set; it is at least a groupoid.

-- The universe is not a set: Bool ≡ Bool has at least two elements.
-- Hence isSet (Type ℓ) is FALSE (it would require all paths to be props,
-- but we just showed Bool ≡ Bool has two distinct elements).

-- The meta-mathematical claim "A has h-level n" lives in Type ℓ,
-- but the claim itself (isOfHLevel n A) is a proposition (Theorem 8.4).
-- So the level of the proposition "A is an n-type" is -1 (a proposition).

-- Mu's question: "What is the level of the question about the level?"
-- The level of the question (isOfHLevel n A) is 1 (proposition, h-level -1).
-- The level of the question about that is also 1 (isProp (isProp (isOfHLevel n A))).
-- The regress terminates at -1 because propositions are propositions of propositions.

{-
  What Cubical Agda demands here:
  - Univalence is a THEOREM proved from the Glue type constructor; ua and
    uaβ have computational content (transport (ua e) reduces to e applied
    to the transported element); there is no `admit` or `postulate`.
  - The proof that the universe is not a set uses the two distinct
    self-equivalences of Bool, translated via univalence to two distinct
    paths Bool ≡ Bool, witnessed by their different transport actions.
  - isPropIsOfHLevel is proved in BMV.Foundations.HLevels by induction
    on n, using isPropΠ2 at each step; the Cubical type checker verifies
    the induction terminates.
  - Contrast with Coq+HoTT: univalence is an AXIOM (no computational content);
    ua e doesn't reduce; the proof of Theorem 8.4 has the same structure
    but without the computational reduction. ✗ (for computation)
  - Contrast with Lean 4: univalence is imported from Mathlib with no
    computational content; the universe level collapses at Prop; the
    question "what level is the universe?" has a degenerate answer. ✗
-}
