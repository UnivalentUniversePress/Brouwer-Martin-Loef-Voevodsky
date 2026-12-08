# Ship of Theseus, Revisited (Three Times) — Cubical Agda Companion

*A literate Agda narrative for Chapter 3: All Proofs Are Paths*

---

*冬の灯や*
*板は三艘*
*問いはまだ*

*A winter lantern — one plank, three ships, one question — still asking, not yet*

---

This file is the top-level Cubical Agda companion to the dialogue "Ship of
Theseus, Revisited (Three Times)." It imports all three challenge files,
narrates their mathematical progression, and contains the three-system
comparison table.

The three challenges correspond to the three iterations of the dialogue — the
three times the Ship of Theseus question is asked, each one level higher than
the last. Each file is self-contained and type-checks independently; the imports
below establish the chain of dependency, ascending floor by floor.

```agda
{-# OPTIONS --cubical --safe #-}

module ShipOfTheseus where

-- Challenge 1: The identity type and the J-rule (the first iteration)
open import Ch3.IdentityTypes

-- Challenge 2: Paths between proofs — 2-paths (the second iteration)
open import Ch3.PathsBetweenProofs

-- Challenge 3: The J-rule is uniform at every level; the loop space tower
open import Ch3.JRuleUniqueness
```

---

## The Three Iterations: A Narrative

### Before the Dock Opens

Three ships in a dry-dock. The original, the half-rebuilt, the philosophical
sketch. A print of Escher's *Reptiles* on the wall — lizards lifting from a
flat tessellation, crossing three-dimensional objects, and re-entering the
plane. The loop completes whether or not anyone watches.

Achilles has the harbour authority's ledger. Tortoise runs her hand along the
hull. The question has not been asked yet.

---

### Iteration 1 — The Identity Type (`Ch3.IdentityTypes`)

**The first challenge:** when you say two ships are "the same ship," what have
you produced?

The harbour authority's ledger has one entry for the ship — registration number
$S_0$, home port, carrying capacity. The Mole's ledger has the same entry. They
agree: the rebuilt ship is the same ship.

Tortoise objects: the entry is not the proof. The proof is the *repair history*:
the continuous path through the space of ships from the original configuration
to the current one. That path has a shape. Different repair histories give
different paths. The ledger records the name of the path, not the path itself.

In Cubical Agda, a path `p : a ≡ b` is a function `I → A` from the interval
primitive, with `p i0 = a` and `p i1 = b` definitionally. Reflexivity is
`λ i → a` — the constant path, the ship that did not change. Symmetry is
`λ i → p (~ i)` — the reversed repair history.

The J-rule is the elimination principle: to prove a property of all paths
`p : a ≡ b`, prove it for `p = refl` and J carries it everywhere. The
computation rule `J C d a refl ≡ d` holds *definitionally* in Cubical Agda —
not merely propositionally. The type checker reduces `J C d a refl` to `d`
by computation, making the J-rule genuinely algorithmic.

The groupoid laws (left unit, right unit, associativity, inverses) are proved
as *theorems* by J-induction — not axioms. Each law is a 2-path living in
an iterated identity type: the proof of left unit is a term of type
`refl ∙ p ≡ p`, which inhabits an identity type of an identity type.

Achilles: *"So when I say 'same ship,' I am not asserting a bare fact. I am
asserting the existence of a path. A continuous argument that connects the
ship before to the ship after."*

*...Oh.*

---

### Iteration 2 — Paths Between Proofs (`Ch3.PathsBetweenProofs`)

**The second challenge:** is the repair-path argument the same argument as the
standard Ship of Theseus argument?

The Mole opens his ledger and writes "1" next to the entry for "arguments
about ship identity." One entry. No more entries needed.

Tortoise points at the "1": that act of identification is itself an argument.
It runs from the first proof to the second, establishing that they are equal.
It is a specific reasoning — a specific path — in the space of proofs of ship
identity. The Mole has produced an element of
$\mathrm{Id}_{\mathrm{Id}_\mathrm{Ship}(S_0, S_0')}(p_1, p_2)$.

That is precisely a 2-path. He constructed it. While insisting that such things
do not need to be constructed.

In Cubical Agda, we state UIP (Uniqueness of Identity Proofs) explicitly as a
hypothesis — `UIP A = {a b : A} (p q : a ≡ b) → p ≡ q` — and show formally
that under UIP, 2-paths are trivial (`MolesWorld`). But UIP is not a *theorem*
in Cubical Agda; it is an assumption. The type checker cannot derive it from
the rules alone.

For *sets* (types at h-level 0), 2-paths are trivial: `isSetℕ m n p q : p ≡ q`
says any two proofs of `m ≡ n` (where `m n : ℕ`) are equal. The Mole's ledger
is correct for ℕ. But the question is whether all types are sets. They are not.

The J-rule applies at level 2: to prove a property of 2-paths `H : p ≡ q`,
prove it at `H = refl` and J carries it everywhere. No new rule is ever
introduced; the same J, applied to the type `a ≡ b` with elements `p, q`.

Mole: *"Are you claiming that two entries which both correctly say 'these are
the same argument' could themselves be... different?"*

Achilles: *"That is the claim, yes."*

Mole: *"That seems like a great deal of bookkeeping for no purpose."*

---

### Iteration 3 — The J-Rule and the Loop Tower (`Ch3.JRuleUniqueness`)

**The third challenge:** is this conversation the same conversation?

Tortoise draws on a napkin: three points $A$, $A$, $A$. Morphisms between them
(the repair-path argument). A 2-morphism between those morphisms (the Mole's
identification). And now — the present conversation — a potential 3-morphism.

The Crab arrives from a direction the dock does not have, holds up three
fingers, and names the level: *"You are in the third iteration of a
3-groupoid diagram."*

In Cubical Agda, we define the loop spaces explicitly:

- `ΩType A a = a ≡ a`: the space of loops based at `a`
- `Ω²Type A a = refl ≡ refl`: the space of 2-loops (homotopies of the trivial loop)
- `Ωⁿ n A a`: the n-fold iterated loop space, defined by recursion on `ℕ`

The J-rule applies at every level without modification. `J-level1`, `J-level2`,
`J-level3` are all the *same* J — just with different types in the ambient
role. The type checker verifies this uniformity.

The J-rule's computation rule holds definitionally at every level:
`JRefl C d : J C d refl ≡ d` is proved by `refl` in Cubical Agda.

The open question: is `Ω²A = Id_{Id_A(a,a)}(refl, refl)` trivial?

We can *state* the question as `Ω²-is-trivial A a = isProp (Ω²Type A a)`. For
sets, yes. For general types, the type checker leaves it open. This is where
the chapter's question stands: for which types does the tower become trivial?

Crab: *"Not vicious. Self-replicating. The J-rule is uniform across every
level. The tower's structure is not scaffolding; it is content. The tower is
what you are studying."*

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — IdentityTypes | `refl = λ i → a` definitionally; `J C d a refl` computes to `d` by reduction; groupoid laws are theorems via J-induction, not axioms | `path_ind` as an axiom with propositional (not definitional) computation rule; groupoid laws require explicit J-applications; funext is a separate postulate | `Eq` lives in `Prop`; `rfl` proves `a = a`; no computational J; groupoid laws collapse to trivial (all proofs equal by `Subsingleton.elim`) — ✗ content lost |
| 2 — PathsBetweenProofs | UIP is not provable; 2-paths are genuine terms; `isSetℕ` shows ℕ is a set (2-paths trivial there), but this requires a proof; J applies at level 2 with no new rule | UIP is not provable (Hofmann-Streicher groupoid model); 2-paths exist; the HoTT library explicitly refutes UIP via S¹ — ✓ equivalent | All 2-paths are equal by `proof_irrel` in `Prop`; the Mole's ledger is the system's law; the tower collapses at level 1 — ✗ content lost |
| 3 — JRuleUniqueness | `JRefl` proved by `refl` (definitional computation); `Ωⁿ` defined by ℕ-recursion; the question `Ω²-is-trivial` is genuinely open; J applies at levels 1, 2, 3 with zero new rules | `JRefl` proved propositionally (not by `refl`); loop spaces exist; the question of Ω² triviality is open; the tower exists but lacks cubical computation — ✓ equivalent (structurally) | `Eq` in `Prop` makes all loop spaces collapse; Ω²A is always trivial (at most one element of any Prop); the tower cannot be climbed — ✗ content lost |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote: What Cubical Agda's Demands Reveal

The three challenges of this chapter each ask Cubical Agda to do something that
distinguishes it from classical proof assistants.

**First demand:** treat paths as functions, not opaque certificates. In Cubical
Agda, `refl : a ≡ a` is literally `λ i → a` — a function from the interval
that ignores its argument. This is not a notational convenience; it means that
the type checker can *reduce* `J C d a refl` to `d` by applying the function.
The J-rule is not a logical principle bolted onto the theory; it is a
consequence of what it means for a path to be a function on an interval.

This computational interpretation is what Martin-Löf called "making judgments
with fulfilment": a proof is not just a demonstration that something is true but
a construction that can be *used* in further computations. The J-rule with a
definitional computation rule is a construction; the J-rule with only a
propositional computation rule is a demonstration. Cubical Agda gives you the
former.

**Second demand:** leave the question of UIP open. In Lean 4, the system
answers the question immediately: all proofs of equality are equal, by design.
The Mole's ledger is the system's law. This closes the door on higher-dimensional
structure: once you declare all 2-paths trivial, you cannot see 3-paths, and the
tower collapses at level 1. The mathematics is not *wrong* — it is a different
mathematics, one that can see less of the structure.

Cubical Agda leaves the door open. The type checker does not collapse 2-paths.
The question "is UIP provable?" has the answer "no" — but this "no" is not
imposed from outside; it is the default state of the type theory, the state
before any collapse is imposed. Proof relevance is the default; proof
irrelevance is an addition.

**Third demand:** let the tower be definitionally self-replicating. The J-rule
applies at every level because the rule is parameterised over a type, and any
type — including path types, 2-path types, and n-path types for any n — can
be passed as that parameter. The tower extends not by adding new rules but by
instantiating the one rule over and over at higher and higher types.

This is what the Crab means when he says the regress is *virtuous*, not
vicious. A vicious regress would require a new rule at each level — an infinite
collection of axioms, each one "patching" the previous level. A virtuous regress
requires exactly one rule, applied uniformly: the J-rule, which does not know
what level it is on because it does not need to. The tower is already there,
waiting to be climbed. The J-rule is the staircase.

The three ships in the dock are the same ship, three times: the type, the path
type, the path type of the path type. The plank with the serial number has been
in all three. The serial number is carved at a depth that outlasts the
conversation.

---

*See* `Ch3/IdentityTypes.agda`, `Ch3/PathsBetweenProofs.agda`,
`Ch3/JRuleUniqueness.agda` *for the individual challenge files. Each
type-checks independently under* `{-# OPTIONS --cubical --safe #-}`*.*
