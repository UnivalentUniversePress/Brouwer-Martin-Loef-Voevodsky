{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: CurryHoward
  ========================
  "The proof-checker you wanted to write already exists. It's the
   type-checker for the type system in which the proofs are written.
   The type-checker verifies a proof by checking whether it has a type.
   The type is the proposition. The term is the proof. They are not two
   separate things connected by a correspondence. They are one thing
   described by two languages that didn't know they were the same
   language."
                           — Tortoise, The Proof That Proves Itself

  This file demands: that the identity type be treated as a genuine type
  constructor whose inhabitants (paths) are first-class terms subject to
  the full J-rule — so that the groupoid laws (inverses, composition,
  associativity, unit laws) emerge as theorems proved by path induction,
  not as axioms. Cubical Agda additionally gives each path p : a ≡ b a
  computational character: it is a function I → A, making refl and sym
  definitional rather than propositional.
-}

module Ch1.CurryHoward where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong
        ; transport; subst
        ; J; JRefl
        ; isProp; isSet; isContr
        ; isProp→isSet
        ; funExt
        ; _,_; Σ)
open import BMV.Data.Sigma.Base
  using (_×_)
open import BMV.Foundations.GroupoidLaws
  using ( lUnit; rUnit
        ; lCancel; rCancel
        ; assoc
        ; _⁻¹)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ
    a b c d : A

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The Curry-Howard dictionary: propositions as types
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "It's checking that the proof follows the rules.
--            That each step is an application of a valid inference rule."
-- Tortoise: "Give me the same rule in the programming language."
-- Achilles: "That's just function application."

-- MODUS PONENS = FUNCTION APPLICATION
-- If P : A → B and a : A, then P a : B.
-- This is not an analogy. It is the same rule.

modus-ponens : (A → B) → A → B
modus-ponens f a = f a

-- The two rules are syntactically identical. The type system is the logic.

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The connectives: conjunction, disjunction, implication
-- ──────────────────────────────────────────────────────────────────

-- Conjunction (AND) = Product type
-- Introduction: to prove A ∧ B, give a proof of A and a proof of B.
-- Elimination: from A ∧ B, extract either component.

and-intro : A → B → A × B
and-intro a b = a , b

and-elim-left : A × B → A
and-elim-left (a , _) = a

and-elim-right : A × B → B
and-elim-right (_ , b) = b

-- Note: A × B is defined as Σ A (λ _ → B) in Cubical Agda.
-- We use it here as the logical AND / computational product.

-- Disjunction (OR) = Sum type (coproduct)
-- Introduction: to prove A ∨ B, give either a proof of A or a proof of B.
-- Elimination: from A ∨ B and cases for each, conclude C.

data _∨_ (A B : Type ℓ) : Type ℓ where
  inl : A → A ∨ B
  inr : B → A ∨ B

or-elim : A ∨ B → (A → C) → (B → C) → C
or-elim (inl a) f _ = f a
or-elim (inr b) _ g = g b

-- Falsehood (⊥) = Empty type.
-- Ex falso quodlibet: from a proof of ⊥, derive anything.

data 𝟘 : Type where

ex-falso : 𝟘 → A
ex-falso ()

-- Truth (⊤) = Unit type. Trivially provable.

data 𝟙 : Type where
  tt : 𝟙

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The identity type: equality as a type
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "Two proofs of the same proposition may differ in their
--            internal structure."
-- Achilles: "Then equality is... a type."

-- The identity type a ≡ b (written _≡_ in Cubical Agda) is the type
-- of paths from a to b. A proof of equality is a path — a term
-- of this type, not merely a certificate.

-- Reflexivity: the only constructor. Every element equals itself.
-- In Cubical Agda, refl : a ≡ a is the constant function λ i → a.

refl-example : (a : A) → a ≡ a
refl-example a = refl

-- Symmetry: if a ≡ b then b ≡ a.
-- Proof: reverse the interval. sym p = λ i → p (~ i).
-- This is definitional in Cubical Agda — not just propositionally true.

sym-example : {a b : A} → a ≡ b → b ≡ a
sym-example p = sym p

-- Congruence: functions respect equality.
-- If a ≡ b then f a ≡ f b, for any f.

cong-example : {a b : A} → (f : A → B) → a ≡ b → f a ≡ f b
cong-example f p = cong f p

-- Transport: equality of types allows moving terms between types.
-- If A ≡ B and we have a : A, we get transport p a : B.

transport-example : {A B : Type ℓ} → A ≡ B → A → B
transport-example p a = transport p a

-- ──────────────────────────────────────────────────────────────────
-- §1.4  The J-rule: path induction
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "The structure of any sufficiently expressive system."

-- The J-rule (path induction): to prove any property P of an arbitrary
-- path p : a ≡ b, it suffices to prove P when p is reflexivity.
-- This single rule generates all of groupoid theory.

-- J in Cubical Agda computes definitionally on refl:
--   J P d a refl ≡ d    by computation, not by a separate axiom.

J-example : {a : A} → {P : (b : A) → a ≡ b → Type ℓ'}
          → P a refl
          → (b : A) (p : a ≡ b) → P b p
J-example {P = P} d b p = J P d p

-- JRefl holds by reduction: J P d refl ≡ d proved by refl.
J-refl-check : {a : A} → {P : (b : A) → a ≡ b → Type ℓ'}
             → (d : P a refl)
             → J P d refl ≡ d
J-refl-check {P = P} d = JRefl P d

-- ──────────────────────────────────────────────────────────────────
-- §1.5  The groupoid laws: theorems from J alone
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "Then equality is a type, and the equality of equalities
--            is another type, and..."
-- Tortoise: "And a proof is a program."

-- Tortoise held up one finger: the groupoid structure is at h-level 1.
-- Objects are elements; morphisms are paths; every morphism is invertible.
-- The three laws follow from J (imported from BMV.Foundations.GroupoidLaws).

-- (a) Left unit law: refl ∙ p ≡ p
--     Proof strategy: apply lUnit to get p ≡ refl ∙ p, then sym.

left-unit : {a b : A} (p : a ≡ b) → refl ∙ p ≡ p
left-unit p = sym (lUnit p)

-- (b) Right unit law: p ∙ refl ≡ p
--     Proof strategy: sym (rUnit p) gives p ∙ refl ≡ p directly.
--     (rUnit : p ≡ p ∙ refl, so we need the reverse.)

right-unit : {a b : A} (p : a ≡ b) → p ∙ refl ≡ p
right-unit p = sym (rUnit p)

-- (c) Left inverse: p ⁻¹ ∙ p ≡ refl
--     This is exactly lCancel from GroupoidLaws.

left-inverse : {a b : A} (p : a ≡ b) → p ⁻¹ ∙ p ≡ refl
left-inverse p = lCancel p

-- (d) Right inverse: p ∙ p ⁻¹ ≡ refl
--     This is exactly rCancel from GroupoidLaws.

right-inverse : {a b : A} (p : a ≡ b) → p ∙ p ⁻¹ ≡ refl
right-inverse p = rCancel p

-- (e) Associativity: (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
--     Note: assoc from GroupoidLaws has the direction p ∙ q ∙ r ≡ (p ∙ q) ∙ r.
--     (Agda parses p ∙ q ∙ r as p ∙ (q ∙ r) by left-to-right, so we flip.)

assoc-law : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
          → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
assoc-law p q r = sym (assoc p q r)

-- ──────────────────────────────────────────────────────────────────
-- §1.6  The loop: a self-verifying program
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "The program I wanted to write — proof that my program is
--            correct — is the program itself."
-- Tortoise: "More precisely: the proof and the program are one object
--             seen from two angles."

-- The Curry-Howard loop as a type:
-- A program f : A → B is simultaneously a proof of A → B.
-- Its correctness condition — "f maps A-inhabitants to B-inhabitants" —
-- is its type, A → B.
-- The type-checker verifies the proof by checking the program's type.
-- The loop: program → type (proposition) → inhabitant (proof) → program.

-- The self-verifying structure can be expressed as the identity:
-- a term t : T is its own proof of T, witnessed by t itself.

self-witness : (T : Type ℓ) (t : T) → T
self-witness T t = t

-- More concretely: a proof p : a ≡ b is both
--   (a) a logical proof that a equals b, and
--   (b) a program: a function I → A with prescribed boundary.
-- The type-checker accepts p iff the program is well-typed iff the
-- equality is established. One act; two descriptions.

-- ──────────────────────────────────────────────────────────────────
-- §1.7  The identity type at h-level 1: the groupoid structure
-- ──────────────────────────────────────────────────────────────────

-- Tortoise held up one finger.
-- A type at h-level 1 (= isGroupoid in Cubical Agda terminology,
-- i.e., isOfHLevel 3) has a non-trivial first floor of paths,
-- but the second floor need not be trivial either.
-- We record the explicit groupoid-structure predicate.

-- isGroupoid : paths form a set (i.e., the path type is a set)
-- This means: for any p q : a ≡ b, the type p ≡ q is a mere proposition.

-- We do NOT prove isGroupoid for an arbitrary type — only special types
-- (like sets, props) have decidable groupoid structure.
-- Instead we record the observation that the identity type of A lives
-- at one level above A in the h-level hierarchy.

-- If A is a set (isSet A), then all path types of A are propositions:
paths-in-set-are-props : isSet A → {a b : A} (p q : a ≡ b) → p ≡ q
paths-in-set-are-props setA p q = setA _ _ p q

-- If A is a mere proposition (isProp A), then A is a set:
-- Proof strategy: isProp→isSet from BMV.Foundations.Prelude builds
-- the proof via the interval. Any two paths p q : a ≡ b agree because
-- the proposition gives a contraction; the square closes by hcomp.
-- We invoke the library lemma rather than reconstructing the hcomp manually.
props-are-sets : isProp A → isSet A
props-are-sets = isProp→isSet

{-
  What Cubical Agda demands here:
  - The J-rule must compute definitionally on refl: J P d refl reduces
    to d by the interval-based path computation. JRefl is proved by refl,
    not by a separate axiom. This gives groupoid proofs genuine
    computational content.
  - The identity type _≡_ is uniformly applicable at every level; it
    applies to path types to produce 2-paths, without any new rule.
    Tortoise's "second floor" is available immediately.
  - The inverse _⁻¹ is definitional: p ⁻¹ = λ i → p (~ i), reversing
    the interval. This is not merely propositionally true.
  - The groupoid laws (lUnit, rUnit, lCancel, rCancel, assoc) are
    theorems proved from J + the interval — imported from
    BMV.Foundations.GroupoidLaws — not axioms. The loop is
    structurally consistent.
  - Contrast with Coq: J has a computation rule for refl but it is
    an axiom eq_refl, not a definitional equality; funext requires
    a separate axiom; the groupoid laws require manual proof by
    pattern matching on the path constructor.
  - Contrast with Lean 4: Eq lives in Prop; all inhabitants of a ≡ b
    are proof-irrelevant; the groupoid structure exists formally but
    paths-in-set-are-props holds vacuously (there is only ever one
    path up to definitional equality); the second floor is always empty.
    The Curry-Howard correspondence holds, but the tower collapses at
    h-level 0.
-}
