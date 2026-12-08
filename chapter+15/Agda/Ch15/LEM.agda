{-
  Challenge 1 (Rounds 1 + 4): The Law of Excluded Middle
  ========================================================
  "There are two rooms. Both are in the same building. Adding LEM as a
   postulate is like opening the left door... You can still see the room
   you came from, through the window."
   — Crab, Round 4

  This file demands: the ability to demonstrate that classical and constructive
  HoTT coexist. We use module PARAMETERS rather than postulates (postulates
  violate --safe) so both worlds appear as parametrized modules in the same
  file. The constructive world needs no parameter. The classical world is
  parametrized by a term of type LEM-Type.

  IMPORTANT — LEM∞ vs LEM₋₁: the type LEM-Type below is the UNTRUNCATED
  form of excluded middle, quantifying over ALL types. Call it LEM∞. Under
  univalence, LEM∞ is REFUTABLE — ¬ LEM∞ is a theorem (HoTT Book, Cor.
  3.2.7: transport a would-be choice function along ua of the flip
  equivalence on the two-element type and derive ⊥). The classical
  principle that is CONSISTENT with univalence is the prop-level form

      LEM₋₁ = (P : Type) → isProp P → P ⊎ (P → ⊥)

  — the version the Mole writes on the board in Round 1. We keep the
  untruncated form here deliberately, as an INERT module parameter: it
  exhibits the naive shape of what the classical room would demand, but
  no closed term of this type can ever be supplied, so ClassicalWorld
  below can never be instantiated in the empty context. See dialog.md,
  Round 1 (Brouwer's ghost: "Write it for all types and the term is
  refutable outright").
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.LEM where

open import BMV.Foundations.Prelude
open import BMV.Data.Empty renaming (rec to ⊥-rec)
open import BMV.Data.Sum using (_⊎_; inl; inr)
open import BMV.Data.Sigma using (_×_)

-- ─── The Law of Excluded Middle as a type ────────────────────────────────────
-- LEM is not a law here — it is a TYPE. Whether that type is inhabited is
-- a question each system answers differently.
--
-- CAUTION: this is LEM∞, the untruncated form over all types. It is
-- refutable under univalence (see the header note); it is used below only
-- as a module parameter that can never actually be discharged. The
-- consistent classical principle is the prop-level LEM₋₁, which restricts
-- P to mere propositions (isProp P).

LEM-Type : Type₁
LEM-Type = ∀ (A : Type) → A ⊎ (A → ⊥)

-- ─── Double Negation Elimination as a type ───────────────────────────────────
-- Likewise the untruncated DNE∞: refutable under univalence (HoTT Book,
-- Thm 3.2.2). The consistent form restricts A to mere propositions.

DNE-Type : Type₁
DNE-Type = ∀ (A : Type) → ((A → ⊥) → ⊥) → A

-- ─── Constructive world: what is provable WITHOUT LEM ────────────────────────

module ConstructiveWorld where

  -- Double negation introduction is ALWAYS available constructively.
  ¬¬-intro : {A : Type} → A → (A → ⊥) → ⊥
  ¬¬-intro a f = f a

  -- Negation of negation of negation collapses to negation — constructively!
  ¬¬¬-to-¬ : {A : Type} → ((((A → ⊥) → ⊥) → ⊥)) → (A → ⊥)
  ¬¬¬-to-¬ h a = h (¬¬-intro a)

  -- The constructive world cannot prove DNE-Type without LEM.
  -- We can state this fact: providing DNE-Type as a module parameter
  -- makes the classical consequences available without polluting
  -- the ambient world.

-- ─── Classical world: parametrized by a term of LEM-Type ─────────────────────
-- Instead of a postulate (disallowed under --safe), we use a module parameter.
-- The classical room requires someone to hand us LEM at the door.
-- (For LEM∞ nobody ever can: the type is refutable under univalence, so this
-- module is purely illustrative — the implications inside it remain valid
-- as functions, but the door can never actually be opened. The honest
-- classical key is LEM₋₁, restricted to mere propositions.)

module ClassicalWorld (lem : LEM-Type) where

  -- LEM immediately gives us Double Negation Elimination.
  -- Proof strategy: case-split on lem A; the inr case uses h to derive ⊥.
  lem→dne : DNE-Type
  lem→dne A h with lem A
  ... | inl a  = a
  ... | inr ¬a = ⊥-rec (h ¬a)

  -- LEM gives us the ability to decide any proposition.
  decide : (A : Type) → A ⊎ (A → ⊥)
  decide = lem

  -- Classical reasoning example: if not (A × B) then (not A) or (not B).
  not-and→or-not : {A B : Type}
    → (A × B → ⊥)
    → (A → ⊥) ⊎ (B → ⊥)
  not-and→or-not {A} {B} h with lem A
  ... | inr ¬a = inl ¬a
  ... | inl a  = inr (λ b → h (a , b))

-- ─── The Optional Axiom (Round 4) ────────────────────────────────────────────
-- LEM is an optional extension. Without it, ConstructiveWorld stands.
-- With it, ClassicalWorld becomes available — but you must supply the term.
-- The KEY insight: the module system makes the choice EXPLICIT.

-- Theorems provable in BOTH worlds (no LEM needed):
stability-of-negation : {A : Type} → (A → ⊥) → ((A → ⊥) → ⊥) → ⊥
stability-of-negation ¬a h = h ¬a

-- Double negation is always monotone:
¬¬-map : {A B : Type} → (A → B) → ((A → ⊥) → ⊥) → (B → ⊥) → ⊥
¬¬-map f h ¬b = h (λ a → ¬b (f a))

-- LEM implies DNE — stated as a pure function, no postulate needed:
lem→dne : LEM-Type → DNE-Type
lem→dne lem A h with lem A
... | inl a  = a
... | inr ¬a = ⊥-rec (h ¬a)

{-
  What Cubical Agda demands here:
  - The distinction LEM∞ vs LEM₋₁. LEM-Type above is LEM∞, the untruncated
    form over all types: under univalence it is REFUTABLE (¬ LEM-Type is a
    theorem — HoTT Book, Cor. 3.2.7), so it is used here strictly as an
    inert module parameter, illustrating the shape of what the classical
    room would demand. The consistent classical axiom is the prop-level
    LEM₋₁ : (P : Type) → isProp P → P ⊎ (P → ⊥), as in Round 1 of the
    dialogue.
  - The module system parametrizes the classical world by a TERM of LEM-Type,
    making the assumption visible and local. This is more honest than a global
    postulate: you must explicitly pass LEM at each use site (and for LEM∞
    no closed term exists to pass).
  - Under --safe, postulates are forbidden. We achieve the same demonstration
    using module parameters — the classical room requires a key to enter.
  - The type LEM-Type lives in Type₁ because it quantifies over all types
    in the base universe — this universe quantification is explicit in
    Cubical Agda.
  - The type checker actively enforces the absence of LEM in ConstructiveWorld:
    there is no proof term for DNE-Type in that module.
  - Contrast with Coq: Classical.classic is a library axiom; you must import it
    but can confine it to a file. The scoping discipline is similar but less
    visually explicit.
  - Contrast with Lean 4: Classical.em is imported wholesale by Mathlib and
    affects every proof in scope. You cannot demonstrate the constructive world
    and classical world in the same file without explicit workarounds.
-}
