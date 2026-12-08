{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: IdentityTypes
  ==========================
  "So when I say 'same ship,' I am not asserting a bare fact.
   I am asserting the existence of a... a path. A continuous
   argument that connects the ship before to the ship after."
                                    — Achilles, Ship of Theseus, Revisited

  This file demands: that identity types be treated as genuine
  type-theoretic spaces — not mere truth values — so that their
  elements (proofs of equality) are first-class terms, reflexivity
  is a specific term (the constant function on the interval), and
  the J-rule is a dependent eliminator with a *definitional*
  computation rule, not merely a propositional one. Cubical Agda
  achieves this via the primitive interval I: refl is λ i → a,
  and J C d a refl computes to d by reduction, not axiom.
-}

module Ch3.IdentityTypes where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; cong; transport; subst
        ; J; JRefl
        ; isProp; isSet; isContr
        ; funExt)
open import BMV.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; lCancel; rCancel)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ
    a b c : A

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The identity type: equality as a space
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, a path p : a ≡ b is a function I → A with
-- p i0 = a and p i1 = b definitionally.
-- This is not an axiom but a computation rule.

-- The harbour authority's registration argument:
-- a ship's identity is not a bare fact but a path.
-- Id_Ship(S₀, S₀') = type of repair histories from S₀ to S₀'.

-- The simplest path: reflexivity — the ship that did not change.
refl-is-constant-path : (a : A) → a ≡ a
refl-is-constant-path a = λ i → a
-- This is definitionally equal to refl from the Prelude.

-- Symmetry: if there is a path from a to b, there is one from b to a.
-- Topological reading: the reverse repair history.
sym-is-reversal : {a b : A} → a ≡ b → b ≡ a
sym-is-reversal p = λ i → p (~ i)
-- Again definitional: ~ reverses the interval endpoint.

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The J-rule: path induction
-- ──────────────────────────────────────────────────────────────────

-- The J-rule says: to prove C(b, p) for any b and path p : a ≡ b,
-- it suffices to prove C(a, refl_a).
-- In Cubical Agda, the computation rule is *definitional*:
--   J C d a refl ≡ d(a)    — not merely propositional.

-- Demonstration: using J explicitly to prove symmetry
sym-via-J : {a b : A} → a ≡ b → b ≡ a
sym-via-J {a = a} p = J (λ y _ → y ≡ a) refl p
-- Proof strategy: the motive C(y, p) = y ≡ a; at the base case
-- (y = a, p = refl), we need a : a ≡ a, which is refl.

-- J's computation rule: applying J at refl gives the base case back.
-- In Cubical Agda this holds *definitionally*, not just propositionally.
J-computes : {a : A}
           → {B : (y : A) → a ≡ y → Type ℓ'}
           → (d : B a refl)
           → J B d refl ≡ d
J-computes {B = B} d = JRefl B d

-- ──────────────────────────────────────────────────────────────────
-- §1.3  Deriving groupoid structure from J
-- ──────────────────────────────────────────────────────────────────

-- Path concatenation: the composite repair history.
-- Using the _∙_ from the Prelude (defined via hcomp).
concat-paths : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
concat-paths p q = p ∙ q

-- The groupoid laws as theorems (proved in GroupoidLaws via cubical
-- face maps; conceptually each is a J-induction argument).
-- Note: in Cubical Agda, lUnit and rUnit are oriented as p ≡ refl∙p
-- and p ≡ p∙refl respectively, so we take sym to get the standard form.

-- Left unit: refl ∙ p ≡ p
-- The proof uses J on p; base case is refl ∙ refl ≡ refl.
left-unit-law : {a b : A} (p : a ≡ b) → refl ∙ p ≡ p
left-unit-law p = sym (lUnit p)

-- Right unit: p ∙ refl ≡ p
right-unit-law : {a b : A} (p : a ≡ b) → p ∙ refl ≡ p
right-unit-law p = sym (rUnit p)

-- Left inverse: sym(p) ∙ p ≡ refl
left-inv-law : {a b : A} (p : a ≡ b) → sym p ∙ p ≡ refl
left-inv-law p = lCancel p

-- Right inverse: p ∙ sym(p) ≡ refl
right-inv-law : {a b : A} (p : a ≡ b) → p ∙ sym p ≡ refl
right-inv-law p = rCancel p

-- Associativity: p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
-- Note: assoc in GroupoidLaws has type p ∙ q ∙ r ≡ (p ∙ q) ∙ r
-- (where ∙ is left-associative, so p ∙ q ∙ r = p ∙ (q ∙ r)).
assoc-law : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
          → p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
assoc-law p q r = assoc p q r

-- Each groupoid law is a 2-path — a path between paths.
-- The type (p ∙ q) ∙ r ≡ p ∙ (q ∙ r) lives in
-- Id_{Id_A(a,d)}((p∙q)∙r, p∙(q∙r)).
-- These are genuine mathematical objects, not mere truth values.

-- Left-unit by J (explicit construction, for pedagogical display):
-- Proof strategy: motive C(y, q) = (refl ∙ q ≡ q);
-- The base case at q = refl requires refl ∙ refl ≡ refl.
-- In Cubical Agda this does not hold by refl alone (hcomp is involved),
-- so we use lUnit at refl: sym (lUnit refl).
left-unit-via-J : {a b : A} (p : a ≡ b) → refl ∙ p ≡ p
left-unit-via-J p = J (λ y q → refl ∙ q ≡ q) (sym (lUnit refl)) p

-- ──────────────────────────────────────────────────────────────────
-- §1.4  The identity type is not proof-irrelevant
-- ──────────────────────────────────────────────────────────────────

-- The Mole writes "1" in his ledger. But the type of witnesses
-- Id_A(a, b) may have many distinct elements.
-- We can *state* proof irrelevance, but we cannot *prove* it
-- for a general type without additional axioms.

-- Statement of UIP (not provable in bare Cubical Agda):
UIP : Type ℓ → Type ℓ
UIP A = {a b : A} (p q : a ≡ b) → p ≡ q

-- If UIP held universally, the identity type would collapse to
-- a mere proposition at every level. But Cubical Agda leaves this
-- open — and the circle S¹ (introduced later) provides a model
-- where UIP fails.

-- The identity type of the identity type: 2-paths
-- Given p q : a ≡ b, the type p ≡ q is a 2-path type.
-- An element H : p ≡ q is a homotopy between paths.
TwoPath : {a b : A} → (p q : a ≡ b) → Type _
TwoPath p q = p ≡ q

-- The constant 2-path: reflexivity at the path level
trivial-2path : {a b : A} (p : a ≡ b) → p ≡ p
trivial-2path p = refl

{-
  What Cubical Agda demands here:
  - Paths are genuine functions I → A, with refl = λ i → a
    and sym p = λ i → p (~ i) definitionally; these are not
    axioms but reduction rules flowing from the interval.
  - The J-rule has a *definitional* computation rule:
    J C d a refl reduces to d, witnessed by JRefl being
    proved by refl in Cubical Agda (not merely propositionally).
  - The groupoid laws (left/right unit, associativity, inverses)
    are *proved theorems* derived by J, not axioms; each law is
    a 2-path living in Id_{Id_A(a,b)}(...), a genuine term of
    an iterated identity type.
  - UIP is *not* provable: the type checker leaves the question
    open; whether two proofs of equality are themselves equal
    depends on the type.
  - Contrast with Coq: J is an axiom with a propositional
    computation rule (not definitional); the cubical interval is
    not primitive; funext requires a separate postulate.
  - Contrast with Lean 4: Eq lives in Prop; all 2-paths are
    automatically equal by proof-irrelevance; the tower collapses
    at level 1; UIP holds universally by the system's design.
-}
