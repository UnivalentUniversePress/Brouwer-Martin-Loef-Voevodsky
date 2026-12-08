{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: Homotopies
  =======================
  "In the Mole's system, yes — proof-irrelevance collapses them.
   But in HoTT, where types carry genuine homotopy-theoretic content —
   we need an inhabitant of H =_{p =_{a=b} q} K to assert they are
   equal. A 3-path."
                                    — Achilles, The Keeper's Staircase

  This file demands: that 2-paths (homotopies between paths) be
  genuine type-theoretic objects forming their own groupoid structure,
  with vertical and horizontal composition. The Mole's UIP axiom is
  stated explicitly as a hypothesis — not a theorem — and shown to
  collapse the tower. Cubical Agda does not derive UIP; the type system
  leaves the second floor open, reflecting genuine homotopy-theoretic
  content.
-}

module Ch6.Homotopies where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; cong; cong₂; funExt
        ; J; JRefl)
open import BMV.Foundations.GroupoidLaws
  using ( lUnit; rUnit; assoc; lCancel; rCancel
        ; symInvo; symDistr)

open import Ch6.Paths
  using (Cell₁; Cell₂; Cell₃)

private
  variable
    ℓ : Level
    A : Type ℓ
    a b c d : A

-- ──────────────────────────────────────────────────────────────────
-- §2.1  What a 2-path is, concretely
-- ──────────────────────────────────────────────────────────────────

-- A 2-path H : p ≡ q (where p q : a ≡ b) is a function
--   H : I → I → A
-- with H i0 = p (as a function I → A) and H i1 = q.
-- Tortoise: "Two ways of filling a square: same boundary,
--              different surfaces spanning that boundary."

-- Vertical composition of 2-paths (stacking squares top-to-bottom):
-- Given H : p ≡ q and K : q ≡ r, produce H ∙ K : p ≡ r.
-- This is path composition in the type (a ≡ b).
vertical-comp : {a b : A} {p q r : a ≡ b}
              → p ≡ q → q ≡ r → p ≡ r
vertical-comp H K = H ∙ K

-- Vertical unit: refl at the 2-path level
vertical-refl : {a b : A} (p : a ≡ b) → p ≡ p
vertical-refl p = refl

-- Vertical inverse: sym at the 2-path level
vertical-inv : {a b : A} {p q : a ≡ b} → p ≡ q → q ≡ p
vertical-inv H = sym H

-- ──────────────────────────────────────────────────────────────────
-- §2.2  Horizontal composition of 2-paths (whiskering)
-- ──────────────────────────────────────────────────────────────────

-- Right whiskering: post-compose a 2-path with a 1-path
-- Given H : p ≡ q (paths a → b) and r : b ≡ c, form p∙r ≡ q∙r
_▷_ : {a b c : A} {p q : a ≡ b} → p ≡ q → (r : b ≡ c) → p ∙ r ≡ q ∙ r
α ▷ r = cong (_∙ r) α

-- Left whiskering: pre-compose a 1-path with a 2-path
-- Given l : a ≡ b and H : p ≡ q (paths b → c), form l∙p ≡ l∙q
_◁_ : {a b c : A} (l : a ≡ b) → {p q : b ≡ c} → p ≡ q → l ∙ p ≡ l ∙ q
l ◁ β = cong (l ∙_) β

-- Horizontal composition: combine 2-paths side-by-side
-- Given H : p ≡ p' (over a→b) and K : q ≡ q' (over b→c)
-- produce p∙q ≡ p'∙q'
_⊡_ : {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c}
    → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
H ⊡ K = cong₂ _∙_ H K

-- ──────────────────────────────────────────────────────────────────
-- §2.3  The 2-path groupoid laws — each is a 3-path
-- ──────────────────────────────────────────────────────────────────

-- These laws hold in ANY type — they are consequences of the J-rule
-- applied one level up. Each law is a 3-path: an inhabitant of
-- a type of the form ((p ≡ q) ≡ (p ≡ q)).

-- Left unit for vertical composition:
-- (refl ∙ H) ≡ H   — a 3-path
lUnit-vertical : {a b : A} {p q : a ≡ b} (H : p ≡ q)
               → refl ∙ H ≡ H
lUnit-vertical H = sym (lUnit H)

-- Right unit for vertical composition:
rUnit-vertical : {a b : A} {p q : a ≡ b} (H : p ≡ q)
               → H ∙ refl ≡ H
rUnit-vertical H = sym (rUnit H)

-- Associativity for vertical composition: a 3-path
assoc-vertical : {a b : A} {p q r s : a ≡ b}
               → (H : p ≡ q) (K : q ≡ r) (L : r ≡ s)
               → (H ∙ K) ∙ L ≡ H ∙ (K ∙ L)
assoc-vertical H K L = sym (assoc H K L)

-- Left inverse for vertical composition:
lCancel-vertical : {a b : A} {p q : a ≡ b} (H : p ≡ q)
                 → sym H ∙ H ≡ refl
lCancel-vertical H = lCancel H

-- Right inverse for vertical composition:
rCancel-vertical : {a b : A} {p q : a ≡ b} (H : p ≡ q)
                 → H ∙ sym H ≡ refl
rCancel-vertical H = rCancel H

-- ──────────────────────────────────────────────────────────────────
-- §2.4  The Mole's UIP — stated as hypothesis, not theorem
-- ──────────────────────────────────────────────────────────────────

-- UIP (Uniqueness of Identity Proofs):
-- Any two inhabitants of any identity type are equal.
-- The Mole: "All proofs of equality are equal. The second floor is
--             empty, in consequence. I have checked."
-- In Cubical Agda, UIP is NOT provable — it is not a theorem.
-- It must be added as an axiom, which would break HITs (including S¹).

-- We state it formally to show what the Mole would add:
UIP : Type ℓ → Type ℓ
UIP A = {x y : A} → (p q : x ≡ y) → p ≡ q

-- The universal version: UIP for all types at a given level
UIPUniversal : (ℓ : Level) → Type _
UIPUniversal ℓ = (A : Type ℓ) → UIP A

-- Under this axiom, the tower collapses:
module MolesWorld {ℓ : Level} (uip-all : UIPUniversal ℓ) where

  -- Any two 2-paths between the same 1-paths are equal:
  -- (applying UIP to the path type x ≡ y)
  homotopies-unique : {A : Type ℓ} {x y : A} {p q : x ≡ y}
                    → (H K : p ≡ q) → H ≡ K
  homotopies-unique {x = x} {y = y} H K = uip-all (x ≡ y) H K

  -- The 3-path type (H ≡ K) above is what UIP trivialises.
  -- Crab: "It collapses the tower at the second floor."
  -- Without UIP, this type may be inhabited by distinct 3-paths,
  -- as in the 2-sphere where π₂(S²) = ℤ.

  -- Any two 3-paths are also equal (applying UIP one level higher):
  -- H K live in (p ≡ q), so we apply UIP to the type (p ≡ q).
  tripath-unique : {A : Type ℓ} {x y : A} {p q : x ≡ y} {H K : p ≡ q}
                 → (α β : H ≡ K) → α ≡ β
  tripath-unique {p = p} {q = q} α β = uip-all (p ≡ q) α β

  -- The tower is flat: UIP collapses every floor above floor 0.

-- ──────────────────────────────────────────────────────────────────
-- §2.5  The circle demonstrates non-trivial 2nd floor structure
-- ──────────────────────────────────────────────────────────────────

-- The Crab's challenge to the Mole:
-- "Can you prove, from within your type theory — using only the rules
--  of the theory, with no reference to a model — that π₁(S¹) = ℤ?"

-- In HoTT the answer is yes: the encode/decode argument runs entirely
-- within the type theory. Under UIP it must be imported externally.

open import BMV.HITs.S1.Base
  using (S¹; base; loop)

-- loop : base ≡ base   — the non-trivial 1-path on S¹
-- loop ∙ loop : base ≡ base   — winding twice
-- The type (loop ≡ loop ∙ loop) is EMPTY.
-- Winding number 1 ≠ winding number 2 in π₁(S¹) = ℤ.

-- Under UIP, all paths base ≡ base are equal, so loop = loop ∙ loop,
-- which contradicts the topological structure of S¹.
-- This is why UIP is inconsistent with HITs.

loop-twice : base ≡ base
loop-twice = loop ∙ loop

-- The type (loop ≡ loop-twice) is empty — Cubical Agda tracks this
-- as a genuine non-trivial fact about the second floor.

{-
  What Cubical Agda demands here:
  - 2-paths are genuine terms (functions I → I → A), not proof-
    irrelevant blobs; vertical and horizontal composition are
    definitionally distinct operations with computational content.
  - UIP is NOT derivable from the type rules; Agda will not accept
    a proof of UIP without a postulate; treating it as a hypothesis
    makes this explicit in the module structure.
  - The groupoid laws for 2-paths are themselves 3-paths that must be
    proved; Agda demands the proof term, not just the statement.
  - The Mole's module is parameterised by UIP, making explicit that
    the collapsing only happens when UIP is added as an assumption.
  - Contrast with Coq: UIP is consistent with Coq's kernel (it is
    neither provable nor disprovable by default without HITs); the
    situation is neutral but HoTT libraries avoid UIP.
  - Contrast with Lean 4: all Eq are in Prop; UIP holds automatically
    (by proof-irrelevance of Prop); 2-paths are always equal; the
    second floor is always empty; the tower collapses at floor 1.
-}
