# The Foundations in Crisis — Cubical Agda Companion

*A literate Agda narrative for Chapter −1: The Foundations in Crisis*

---

公理の書
矛盾が燃える
灰の問い

*kōri no sho / mujun ga moeru / hai no toi*

*Book of axioms — / contradiction burns — / question in ashes.*

---

This file is the top-level Cubical Agda companion to the dialogue "The Verdict."
It imports the single challenge file, narrates its mathematical content, and
contains the three-system comparison table.

Chapter −1 has exactly one challenge: a binary verdict. The form of the code
enacts the form of the chapter — one file, one proposition, one judgment.

```agda
{-# OPTIONS --cubical --safe #-}

module TheFoundationsInCrisis where

-- Challenge 1: isProp, propositional truncation, and Russell's paradox
-- as a type-level impossibility.
open import Ch-1.Proposition
```

---

## The Single Verdict: A Narrative

### The Intact Reading Table

The ruins of what was once a great archive. Three walls of scorched stone.
One shaft of winter light from a broken ceiling. One intact reading table.

On the table: a blank sheet of paper, a pen, and the argument — not yet written,
but already complete in Achilles's head.

---

### Challenge 1 — Proposition (`Ch-1.Proposition`)

**The challenge:** render the verdict. The unrestricted comprehension axiom —
for any predicate P, the collection {x : P(x)} is a set — is inconsistent.

The proof is two lines. Achilles writes them.

In Cubical Agda, this challenge requires three things to be formalised:

**1. isProp — the type of mere propositions.**

A mere proposition is a type `A` such that any two of its elements are equal:
`isProp A = (x y : A) → x ≡ y`. In Cubical Agda, this is a genuine condition —
it can be proved or refuted, depending on the type. For `⊥` (false), it holds
vacuously. For `Bool`, it fails (the paths `true ≡ true` and `true ≡ false`
have different computational content). The identity type `_≡_` is
interval-based: a path `p : a ≡ b` is a function `I → A`. The condition
`isProp A` is not trivially satisfied by declaration — it must be proved.

**2. Propositional truncation ∥A∥₁ — the Higher Inductive Type.**

Given any type `A`, we can strip away its internal structure and retain only
the binary question "is A inhabited?" The result `∥A∥₁` is a HIT with:
- a point constructor `∣_∣₁ : A → ∥A∥₁`
- a path constructor `squash₁ : ∀ x y → x ≡ y`

This is the Mole's world, formalised. `∥A∥₁` is always a mere proposition.
Its universal property: to map out of `∥A∥₁` into any proposition `P`,
it suffices to give a map `A → P`. The proof that something holds "merely"
(without specifying which witness) is exactly a term of `∥ Σ A P ∥₁`.

**3. The Russell paradox — a type-level proof of ⊥.**

`RussellModel.Paradox` formalises the verdict directly. Given a type `R` with
`into : R → (R → ⊥)` and `outof : (R → ⊥) → R` — the Russell biconditional
— we derive `⊥` in three steps:

1. `self = outof (λ r → into r r)`: build the self-defeating element.
   It belongs to `R` because any element of `R` defeats itself.
2. `into self self`: apply the Russell property to `self`, getting `⊥`.

The two-line proof. The judgment: not consistent.

The universe hierarchy (`Type ℓ : Type (ℓ-suc ℓ)`) makes the Russell type
itself ill-typed at a single level — the type checker refuses the definition
before we even reach the paradox. The `hierarchy-witness` term makes this
explicit: every type inhabits a strictly higher universe than itself.

**The Mole's satisfaction:** `isPropIsProp` — the property of being a
proposition is itself a proposition. Two proofs that `A` is a mere proposition
are the same proof. The verdict is binary and the verdict about the verdict
is also binary. The bookkeeping is complete.

**What the bookkeeping omits:** everything above h-level −1. Whether two paths
`p q : a ≡ b` are the same path — that requires a 2-path `H : p ≡ q`, a term
in the identity type of the identity type. The Mole's lantern does not reach
that floor. Tortoise's question — "What would a rule have to look like, to
survive being pointed at its own output?" — is answered at the next level.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Proposition | `isProp A = (x y : A) → x ≡ y` is a real condition proved using interval-based paths; `∥A∥₁` is a native HIT with `squash₁` as a path constructor accepted without axioms; the Russell paradox is a proved term of type `⊥`; the universe hierarchy `Type ℓ : Type (ℓ-suc ℓ)` blocks self-reference structurally | `isProp` stated the same way; propositional truncation available as `merely` via the `Prop` universe (proof-irrelevant by fiat) or as a HIT axiom; Russell paradox provable; universe levels present but as a meta-theoretic annotation rather than a structural theorem ✓ | `Prop` is proof-irrelevant by definitional rule; `isProp A` holds automatically for every `Prop`-valued type; `∥A∥₁` is just `A` when `A : Prop`; the condition carries no information; the Mole's world is the only world; there is no proof-relevant identity type above floor 0 ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote: What the Verdict Reveals

The archive burned. The reading table survived.

Cubical Agda's demands on this chapter reveal the minimum that a foundation must
carry to be proof-relevant at h-level −1: it must distinguish between *having*
a proof and *being told* that a proof exists. The interval-based identity type
means that a proof of `isProp A` is a genuine construction — a function that,
given any two elements of `A`, returns a path between them. In Lean 4, this
construction is replaced by a decree: everything in `Prop` is proof-irrelevant
by definition. The Mole's world becomes the total world. The floors above simply
do not exist in the type system's reckoning.

The propositional truncation `∥A∥₁` as a HIT is the critical point of
departure. In Cubical Agda, `squash₁` is a path constructor — it produces
actual paths in the type, constructed from the interval primitive `I`.
The type `∥A∥₁` has genuine computational content: transporting along
`squash₁ x y` does something (it ignores the specific element and keeps
only the truncation). In a proof-irrelevant system, there is nothing to
transport, because there is no path to transport along — merely a judgment
that all elements are equal, issued from outside the type theory.

The Russell paradox proof `verdict'` is the book's first proved theorem.
Two lines. The argument terminates. The type checker certifies it. The
archive burned because Frege's rule did not have a type checker. Voevodsky's
insight: Russell would have found the error immediately if Frege's system had
been mechanically verified. The reading table that survived the fire is not
Frege's system — it is the question. And the question now has a type.

**Tortoise's forward reference:** "What would a rule have to look like, to
survive being pointed at its own output?" In Cubical Agda, this question has
a partial answer at the next level: a rule (a type former) survives self-reference
if it operates in a universe strictly higher than its domain. The universe
hierarchy is not a restriction — it is a structural consequence of well-typed
formation rules. The rule that outlasted the fire is: `Type ℓ : Type (ℓ-suc ℓ)`.
Everything above h-level −1 will build on this foundation.

The reading table. The blank sheet. The two lines. The verdict.

---

*Note: This file is the chapter −1 Agda companion. The single challenge file is:
`Ch-1/Proposition.agda`. The module name `TheFoundationsInCrisis` corresponds
to the dialogue title "The Verdict" and the chapter title "The Foundations in Crisis."*
