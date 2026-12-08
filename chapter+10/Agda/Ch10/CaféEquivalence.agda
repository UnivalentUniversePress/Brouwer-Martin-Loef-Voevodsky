{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: The Renovation
  ============================
  "Same address. Same owner. Different chairs, different wallpaper.
   Is it the same café? Achilles insists they are different. Tortoise
   asks: what test would distinguish them?"
                                    — Tortoise, The Great Equation

  This file demands: constructing two record types (OldCafé and NewCafé)
  that are isomorphic as types, applying isoToEquiv to get an equivalence,
  then applying ua to get a path. Then verifying that all properties of
  OldCafé transfer to NewCafé via transport. This is the pedagogically
  central example: ua makes the abstract axiom concrete.
-}

module Ch10.CaféEquivalence where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_)
open import BMV.Foundations.Prelude
  using (refl; transport; subst; cong; sym; _∙_; transportRefl)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; idEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isoToPath)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv)
open import BMV.Data.Nat
  using (ℕ; zero; suc)
open import BMV.Data.Bool
  using (Bool; true; false)

-- ──────────────────────────────────────────────────────────────────
-- §3.1  Two versions of the café
-- ──────────────────────────────────────────────────────────────────

-- The OldCafé: before the renovation.
-- It has a number of seats and whether espresso is available.
record OldCafé : Type ℓ-zero where
  constructor mkOld
  field
    seats   : ℕ
    espresso : Bool

-- The NewCafé: after the renovation.
-- Same data, different name — representing the renovated space.
record NewCafé : Type ℓ-zero where
  constructor mkNew
  field
    tables  : ℕ         -- same as seats, renamed
    menuItem : Bool     -- same as espresso, renamed

-- ──────────────────────────────────────────────────────────────────
-- §3.2  The structural equivalence
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "Two cafés with the same layout are not similar — they are
--            the same space with two descriptions."

-- The isomorphism between OldCafé and NewCafé
caféIso : Iso OldCafé NewCafé
caféIso = record
  { fun     = λ c → mkNew (OldCafé.seats c) (OldCafé.espresso c)
  ; inv     = λ c → mkOld (NewCafé.tables c) (NewCafé.menuItem c)
  ; rightInv = λ c → refl
  ; leftInv  = λ c → refl
  }

-- The equivalence between OldCafé and NewCafé
caféEquiv : OldCafé ≃ NewCafé
caféEquiv = isoToEquiv caféIso

-- ──────────────────────────────────────────────────────────────────
-- §3.3  The univalence step: the equivalence gives a path
-- ──────────────────────────────────────────────────────────────────

-- By ua, the equivalence OldCafé ≃ NewCafé gives us a path OldCafé ≡ NewCafé.
-- This is the Univalence Axiom in action: equivalence IS equality.

caféPath : OldCafé ≡ NewCafé
caféPath = ua caféEquiv

-- ──────────────────────────────────────────────────────────────────
-- §3.4  Transport: all properties transfer across the path
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "But if they're 'equal', then any property of OldCafé
--            must hold for NewCafé — including properties the renovation
--            didn't intend to preserve!"
-- Tortoise: "Yes — *structural* properties. The property 'has 12 seats'
--            becomes 'has 12 tables' by transport."

-- Example property: having a specific number of seats/tables
has-seats : OldCafé → ℕ
has-seats c = OldCafé.seats c

-- The computation rule for ua: transport (ua e) x = equivFun e x
transport-via-ua : (c : OldCafé) → transport caféPath c ≡ equivFun caféEquiv c
transport-via-ua c = uaβ caféEquiv c

-- Explicitly: the transported element is the NewCafé with the same fields
transport-explicit : (c : OldCafé)
  → transport caféPath c
  ≡ mkNew (OldCafé.seats c) (OldCafé.espresso c)
transport-explicit c = uaβ caféEquiv c

-- ──────────────────────────────────────────────────────────────────
-- §3.5  The punchline: distinguishing test fails
-- ──────────────────────────────────────────────────────────────────

-- Any "distinguishing test" for type-theoretic structure must be
-- invariant under equivalence. We illustrate with the seat-count function.

-- If you can write a function f : OldCafé → ℕ, you automatically
-- get a function g : NewCafé → ℕ via the inverse of the equivalence:
transport-function : (f : OldCafé → ℕ) → NewCafé → ℕ
transport-function f n = f (Iso.inv caféIso n)
  where open import BMV.Foundations.Isomorphism using (Iso)

-- Both functions agree on equivalent inputs:
-- The new function applied to (equivFun caféEquiv c) gives f c.
functions-agree : (f : OldCafé → ℕ) (c : OldCafé)
  → transport-function f (equivFun caféEquiv c) ≡ f c
functions-agree f c = refl

{-
  What Cubical Agda demands here:
  - Records with constructors and field projections: isoToEquiv requires
    an Iso, which demands explicit fun, inv, rightInv, leftInv fields.
    In Cubical Agda the proof terms in rightInv and leftInv are direct refl
    when the records have the same field structure — eta-equality for records.
  - ua : A ≃ B → A ≡ B requires the univalence theorem (proved via Glue).
    Without this, one could only obtain an Iso, not a path.
  - uaβ provides the computation rule: transport (ua e) x ≡ equivFun e x.
    This makes the transported element concretely computable.
  - Contrast with Coq: one would need to declare ua as an Axiom and then
    add a separate computation rule (or use the HoTT library). The record
    isomorphism would be expressed as an equivalence via equiv_adjointify
    or similar; the ua application would require the axiom explicitly.
  - Contrast with Lean 4: Lean 4's Equiv handles the isomorphism, but
    ua is not available as a function from Equiv to Eq; the types OldCafé
    and NewCafé would need to be proved equal by funext+propext, and the
    computation rule for transport would be absent.
-}
