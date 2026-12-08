# The Proof That Proves Itself — Cubical Agda Companion

*A literate Agda narrative for Chapter 1: Equal by Construction*

---

*証明は*
*写像となりて*
*輪を描く*

*shōmei wa / shazō to narite / wa wo egaku*

*The proof becomes / a morphism tracing itself / drawing the loop closed*

---

This file is the top-level Cubical Agda companion to the dialogue "The Proof That
Proves Itself." It imports the single challenge file and narrates the mathematical
progression through the one round of the chapter.

Chapter 1 has h-level 1. That means exactly one challenge round — one loop. The
dialogue departs from a point and returns to it, having traveled all the way around.
The form enacts the content: a groupoid has one non-trivial level of path structure,
and this dialogue has one non-trivial level of challenge.

```agda
{-# OPTIONS --cubical --safe #-}

module TheProofThatProvesItself where

open import BMV.Core.Primitives
  using (Level; _≡_)
open import BMV.Foundations.Prelude
  using (Type; refl; _∙_)
open import BMV.Foundations.GroupoidLaws
  using (_⁻¹)

-- Challenge 1: The Curry-Howard correspondence
-- (the single round of this h-level 1 chapter)
open import Ch1.CurryHoward
```

---

## The Loop: A Narrative

### Before the Challenge

The clock-tower maintenance room. Gear-work of various scales. A pendulum
swinging. Achilles at a wooden table with a proof assistant session open.

Escher's *Cycle* hangs on the south wall: a figure descending a staircase,
becoming a rhombus, joining a tessellation, rising again, becoming the staircase.
The loop is closed before the viewer arrives.

Achilles wants to write a universal proof-checker. He has already written it.
He does not yet know this.

---

### The First Challenge — `Ch1.CurryHoward`

**The challenge:** Achilles draws a diagram: PROGRAM → PROOF OF CORRECTNESS →
PROGRAM. He calls it circular. Is it?

The Tortoise asks: when the program verifies the proof, what is the program
doing? Achilles follows the rules. The rules turn out to be function application.

```agda
-- From the challenge file: modus ponens = function application.
-- These are not analogous. They are identical.
_ : (A B : Set) → (A → B) → A → B
_ = λ A B f a → modus-ponens f a
```

The realisation: the two terminal windows — one for the proof, one for the
checker — contain the same file. The proof IS the checker. The type IS the
proposition. The term IS the proof.

**What Cubical Agda requires at this level:** The identity type `_≡_` is a
genuine type constructor, not a proposition collapsed to a truth value. A proof
`p : a ≡ b` is a first-class term — a path, a function `I → A` — with
computational content. The J-rule computes definitionally on `refl`. This means
the groupoid laws (inverses, composition, left/right unit, associativity) are
not axioms but theorems with reduction behaviour.

Tortoise draws the completed diagram: three nodes, three arrows, a triangle.
PROGRAM → TYPE (proposition) → PROOF OF CORRECTNESS → PROGRAM. She says:
"There's your staircase."

```agda
-- The groupoid laws are proved, not assumed.
-- Each is a theorem following from J and the interval.
_ : (A : Set) {a b : A} (p : a ≡ b) → refl ∙ p ≡ p
_ = λ A p → left-unit p

_ : (A : Set) {a b : A} (p : a ≡ b) → p ∙ refl ≡ p
_ = λ A p → right-unit p

_ : (A : Set) {a b : A} (p : a ≡ b) → p ⁻¹ ∙ p ≡ refl
_ = λ A p → left-inverse p
```

**The closing of the loop:** The loop is not a problem to solve. It is the answer.
The program verifying its own proof of correctness is not a vicious circle. It is
the structure of the thing. The staircase returns to its landing. The chapter
could end.

Tortoise, setting down the thermos: "And a proof is a program."

She says it the way you set down a thermos: carefully, with full awareness of its
weight, returning it to exactly the place it had been before.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — CurryHoward | The identity type `_≡_` is a genuine type with first-class inhabitants; `J` computes definitionally on `refl` (JRefl proved by `refl`, not by axiom); groupoid laws (`lUnit`, `rUnit`, `lCancel`, `rCancel`, `assoc`) are theorems proved from J + interval, imported from `BMV.Foundations.GroupoidLaws`; `p ⁻¹ = λ i → p (~ i)` is definitional; `isProp→isSet` holds by an hcomp square, not an axiom | `J` has a reduction rule for `refl` (`eq_refl`) but it is an axiom in the kernel; groupoid laws are provable but not definitionally; `funext` requires a separate axiom; the correspondence holds ✓ | `Eq` lives in `Prop`; all paths are proof-irrelevant; the groupoid structure formally exists but every `p q : a ≡ b` is definitionally equal; `left-unit`, `right-unit`, etc., are true but carry no information; the second floor of path-between-paths is always empty ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote: What the Clock-Tower Reveals

The pendulum has been swinging much longer than Achilles has been in the room.

Cubical Agda's single demand at Chapter 1 — that paths be first-class terms,
that J compute, that the groupoid laws be theorems — is not an additional
technicality. It is what makes the Curry-Howard correspondence mean something.

In Lean 4, the correspondence holds formally: there is a type for every
proposition, a term for every proof. But the identity type collapses. Two proofs
of `a = b` are the same proof, by `propext` and proof-irrelevance. The tower
that Tortoise glimpses — floors of paths-between-paths, 2-paths, 3-paths —
does not exist. The type-checker accepts the term; the term carries no path
structure; the loop closes immediately, at the ground floor.

In Coq + HoTT, the tower exists and J computes. But J's computation is
axiomatic, not definitional: `J P d a refl` is definitionally equal to `d`
by a separate reduction rule added to the kernel. The groupoid laws hold. The
correspondence is faithful. The gap from Cubical Agda is small — a matter of
whether reduction is primitive or postulated.

In Cubical Agda, the gap vanishes. A path `p : a ≡ b` is literally
`λ i → p i`, a function `I → A`. Reflexivity is `λ i → a`. The inverse is
`λ i → p (~ i)`. These are not symbolically equivalent to their definitions;
they *are* their definitions, by computation. The type-checker is not merely
accepting the proof — it is running the program.

This is what the clock-tower mechanism models: in the chain from pendulum to
shaft to hand, nothing changes except that one tooth has moved and one second
has passed. Measurement and computation are the same operation, performed by
the same mechanism. The escapement does not *know* it is measuring time. It
measures time because it is that mechanism.

The J-rule does not *know* it generates all of groupoid theory. It generates all
of groupoid theory because it is that rule.

The staircase that returns to its landing is not a trick or a paradox. It is the
groupoid structure, instantiated in stone, turning always to the right,
thirty-seven steps, consistent.

---

*The gear-work continues its measured revolution. The Escher figure descends the
staircase, becomes the paving, becomes the staircase. The pendulum swings. The
type-checker waits. The loop is closed.*
