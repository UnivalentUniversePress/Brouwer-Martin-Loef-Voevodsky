# The Intuitionist's Objection — Cubical Agda Companion

*A literate Agda narrative for Chapter 15: Foundations, Constructive — Brouwer's Vindication*

---

*公理の音*
*消えゆく霧の中*
*計算残る*

*The axiom's sound / fades into the morning fog / computation stays*

---

This file is the top-level Cubical Agda companion to the dialogue "The Intuitionist's
Objection (Fifteen Rounds)." It imports all eleven challenge files, narrates the
mathematical progression through fifteen rounds of debate, and contains the
three-system comparison table.

The seminar room has hosted this debate for a hundred years. The blackboard is divided
into two columns by a chalk line drawn so many times it has become a grey ghost.
Mole sits in the front row, lantern lit. Brouwer's ghost occupies the lectern.

This file compiles under `--cubical --safe`. That fact is Brouwer's vindication.

```agda
{-# OPTIONS --cubical --safe #-}

module BrouwersVindication where

-- Challenge 1 (Rounds 1 + 4): LEM as an optional axiom; two worlds coexist
open import Ch15.LEM

-- Challenge 2 (Rounds 2 + 6): Double negation monad; DNE ↔ LEM
open import Ch15.DNE

-- Challenge 3 (Round 3): Propositional extensionality from univalence
open import Ch15.PropExt

-- Challenge 4 (Round 5): Decidable equality; Hedberg's theorem
open import Ch15.DecEq

-- Challenge 5 (Round 8): The Markov principle
-- NOTE: Ch15.Markov uses `postulate` without --safe.
-- It is documented separately as the "grey chalk line":
-- admissible but not constructively provable.
-- open import Ch15.Markov  -- deliberately not opened here

-- Challenge 6 (Rounds 7 + 9): Functional extensionality as a theorem
open import Ch15.FunExt

-- Challenge 7 (Round 10): The cubical interval I; computation machinery
open import Ch15.CubicalInterval

-- Challenge 8 (Rounds 11 + 12): Univalence as a theorem; uaβ computation rule
open import Ch15.UnivalenceTheorem

-- Challenge 9 (Round 13): A HIT demonstrating computational univalence
open import Ch15.ComputationalHIT

-- Challenge 10 (Round 14): Coexistence of classical and constructive worlds
open import Ch15.Coexistence

-- Challenge 11 (Round 15): Brouwer's vindication — the full synthesis
open import Ch15.Brouwer
```

---

## The Fifteen Rounds: A Narrative

### Before the Debate — The Two Columns

The blackboard has been divided for a hundred years. Left column: Hilbert's
notation. Right column: Brouwer's. The grey chalk line between them is the
question neither side has answered to the other's satisfaction.

Mole is already in the front row. He did not arrive through the floor. He has
been in this seminar room since the last time the debate was held, decades ago.
His lantern is lit. His ledger is open.

Brouwer's ghost is at the lectern. He cannot pick up chalk. Achilles must write
what he dictates.

Mu is in the corner furthest from the lectern — which, in a room this size,
is further than the room should permit.

---

### Round 1 — The Objection (`Ch15.LEM`)

Brouwer's ghost objects to the first entry in Mole's ledger: a proof that uses
the law of excluded middle. The proof is valid. The ledger is correct. The
ghost does not deny this.

He asks: what does the proof compute?

In Cubical Agda, `LEM-Type` is a type:

```text
LEM-Type : Type₁
LEM-Type = ∀ (A : Type) → A ⊎ (A → ⊥)
```

Its inhabitedness is a *choice*, not a law. The module `ClassicalWorld` accepts
`LEM-Type` as a parameter — a key the classical room requires at the door.

Mole writes "LEM" in the left column. Brouwer's ghost looks at the right column.
It is still empty.

---

### Round 2 — Double Negation (`Ch15.DNE`)

The double negation monad `¬¬` is fully constructive. `¬¬-intro`, `¬¬-map`,
`¬¬-bind` all type-check without LEM. Triple negation collapses to single
negation — constructively. The monad is a genuine object.

What requires LEM: `¬¬A → A`. The type `DNE-Type` is equivalent to `LEM-Type`
(proved: `dne→lem` and `lem→dne`). They occupy the same country.

Mole translates: "double negation is just the continuation monad. It is a
technical device."

Brouwer's ghost: "It is the only honest way to embed classical mathematics
into constructive mathematics."

The first line appears in the right column.

---

### Round 3 — Propositional Extensionality (`Ch15.PropExt`)

Two propositions that mutually imply each other are equal as types. This is
propositional extensionality.

In Cubical Agda, `propExt` is a *theorem*:

```text
propExt : isProp A → isProp B → (A → B) → (B → A) → A ≡ B
propExt propA propB f g = ua (isoToEquiv (iso f g ...))
```

The path is constructed explicitly. `ua` is used — and `ua` is a theorem.
So `propExt` is a theorem. It has a reduction: transport along `propExt propA propB f g`
reduces to applying `f` (or `g`).

Mole writes "propext" in the left column.
Tortoise writes the same word in the right column, adding a small computation symbol.
The Mole looks at the symbol but does not ask.

---

### Round 4 — The Optional Axiom (`Ch15.LEM`, module `ClassicalWorld`)

Crab arrives. He holds up four fingers.

"Two rooms," he says. "Same building. LEM opens one door. The other door was
never locked."

The module system makes the architecture visible. `ClassicalWorld (lem : LEM-Type)`
and `ConstructiveWorld` coexist in the same file. Neither derives a contradiction
from the other. LEM is optional — not inconsistent, not mandatory.

"Four layers," says Crab. He puts his tea down. He does not explain which four.

---

### Round 5 — Decidable Equality (`Ch15.DecEq`)

Not all types need LEM for classical reasoning about their elements.
`Discrete A = ∀ (a b : A) → Dec (a ≡ b)` gives local classical reasoning.
`ℕ` is discrete. `Bool` is discrete.

Hedberg's theorem: `Discrete A → isSet A`.

Mole realizes he has been using `discreteℕ` in his ledger, not LEM. He writes
"decidability (constructive)" in the right column. He seems untroubled.

Brouwer's ghost: "You see? Some of your work is already constructive."

---

### Round 6 — The Translation (`Ch15.DNE`)

The double negation translation maps every classical theorem to a constructive
analogue. The constructive analogue of `A` is `¬¬A`. The translated proof is
a genuine construction.

But the construction has different computational content. Achilles asks:
"Does the translated proof compute the same thing?"

Brouwer's ghost smiles for the first time. Not yet a full smile — a tightening
at the corners. Because the answer is: *it computes something*.
The original classical proof, blocked on LEM, may not compute at all.

The right column gains two lines.

---

### Round 7 — Same Proof? (`Ch15.FunExt`)

Crab holds up seven fingers: "Are the classical and constructive proofs of
`f ≡ g` the same proof?"

Mole: "Same proposition."
Brouwer's ghost: "Different computational content."

Both are right. This is the h-level distinction. Two proofs of `f ≡ g` are
equal *if* `f ≡ g` is a proposition (which it is when the codomain is a set).
The specific *path* can carry information.

`funExt` and its round-trip laws hold by `refl` in Cubical Agda — definitional
equality, not propositional. This means: the proofs are equal AS PATHS, not just
as propositions.

The Mole writes this in his ledger, slowly, under "Open Questions."

---

### Round 8 — The Markov Principle (`Ch15.Markov`, not imported here)

The Markov principle sits on the grey chalk line. It is constructively admissible
(consistent to add) but not provable from the base rules. In `Ch15.Markov`,
it is `postulate markov : MP-Type`.

That file does not carry `--safe`. It is the only file in this development
that does not.

Brouwer's ghost pauses. He does not speak. The chalk rests on the line.
Mole writes "MP" in his ledger, then crosses out the column header and writes
"Both?" next to it.

---

### Round 9 — Functional Extensionality (`Ch15.FunExt`)

`funExt` is a theorem in Cubical Agda. The proof is `λ i x → p x i`.
This term has a normal form. Transport along `funExt p` *computes*.

Achilles runs the reduction. The term normalizes immediately.

Mole: "I can also prove f ≡ g from pointwise equality."
Achilles: "Does your proof reduce?"
Mole (after a pause): "It is not the kind of proof that reduces."

He writes this exchange in his ledger. He does not cross it out.

---

### Round 10 — The Cubical Interval (`Ch15.CubicalInterval`)

Crab holds up ten fingers. He lays out the interval:

- `I : IUniv` — a primitive kind, not a type
- `i0, i1 : I` — the endpoints
- `_∧_ _∨_ ~_ : I → I` — the lattice operations
- `transp`, `hcomp` — the eliminators that fill cubes

`transp (λ _ → A) i1 a ≡ a` holds by *definition* (the `i1` formula means
"the family is already constant here"). `sym (sym p) ≡ p` holds by `refl`.
These are not theorems proved from J. They are computation rules.

The Mole has never worked with a kind that is not a type. He stares at
`I : IUniv`. He writes "IUniv" in his ledger with a question mark.

---

### Round 11 — Univalence as Theorem (`Ch15.UnivalenceTheorem`)

`ua : A ≃ B → A ≡ B` is a *theorem* in Cubical Agda. Not a postulate.
It is proved via the Glue type:

```text
ua e = λ i → Glue B { (i = i0) ↦ (A, e) ; (i = i1) ↦ (B, idEquiv B) }
```

This definition *has a body*. It has a *reduction*.

`uaβ : transport (ua e) x ≡ equivFun e x` — the key computation rule.
`transport (ua notEquiv) true = false` — not just provable, but *computable*.

Achilles verifies: `uaβ notEquiv true` normalizes to `not true`, which reduces
to `false`. The term moves. The Mole watches.

Tortoise glances at the Verbum print above the chalk line. Birds, fish, frogs —
all emerging from the same central hexagon. Neither birds nor fish chose the word
that produced them. She turns back to the board.

Brouwer's ghost nods once. Sharply.

Achilles: "...Oh."

---

### Round 12 — The Mole's Concession (`Ch15.UnivalenceTheorem`)

The Mole confronts `uaβ`. In the left column: "assume univalence as an axiom."
Transport along the axiom-path: stuck. Does not reduce. The term is a black box.

In the right column: `transport (ua e) x ↦ equivFun e x`. Reduces. Computes.
Two calls: `uaβ-computes-true` and `uaβ-computes-false`.

The Mole closes his ledger. He stands. He walks to the back row.

The amber light in the front row goes out. A softer amber glow appears from the
back. The room changes temperature.

He says: *"Your tunnels lead to a different country. But they are well-made tunnels."*

He does not leave.

---

### Round 13 — The HIT That Proves It (`Ch15.ComputationalHIT`)

Crab holds up thirteen fingers.

Tortoise constructs `TwoPoint`:

```text
data TwoPoint : Type where
  north : TwoPoint
  south : TwoPoint
  bridge : north ≡ south
```

This is native Cubical Agda. No axiom. No encoding. The path constructor
`bridge` is accepted by the kernel directly.

`swap-path : Bool ≡ Bool` is defined as `ua notEquiv` — a path between types.
Transport along it computes. The section `bool-path-true-to-false` is a
`PathP` — a path lying over `swap-path`, with computational content given
by `transp` with a partial formula.

Brouwer's ghost watches without speaking. From the back row, Mole watches too.

---

### Round 14 — Coexistence (`Ch15.Coexistence`)

Both worlds — classical and constructive — are defined in `Ch15.Coexistence`.
They share a `BaseTheory` module that contains: univalence (theorem), funext
(theorem), transport computation (`uaβ`), and all of Martin-Löf type theory.

`ConstructiveWorld` adds nothing to the base. It has no LEM.
`ClassicalWorld (lem : LEM-Type)` adds DNE and classical De Morgan laws.

Both compile. Neither contradicts the other. The grey chalk line is not an
error in the foundations. It is a *choice* encoded in a module parameter.

The right column and left column are equally full now.

---

### Round 15 — Brouwer Smiles (`Ch15.Brouwer`)

Crab holds up fifteen fingers. He counts them in groups of five. He lets his
hand fall.

`Ch15.Brouwer` imports all ten safe challenge files and assembles the
complete programme: constructive coexistence, double negation monad, propext
from univalence, decidable types, funext as computation, the interval machinery,
univalence as a theorem with reduction, a HIT with path constructors, and both
worlds side by side.

This file compiles under `--cubical --safe`.

That fact is Brouwer's vindication. Not a philosophical argument. A type-checked
term.

Achilles reaches for the chalk. Brouwer's ghost shakes his head once.

Achilles puts the chalk down.

The grey line remains. "That line," says Crab, "is not a problem. It is the
question Chapter ∞ will ask." He picks up his tea. The book whose title is
obscured is now visible for one moment: its title begins with "U". Then Crab
closes it.

From the back row: a soft amber glow. The Mole's lantern. He does not speak.
He is watching both columns.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq + HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — LEM | module parameter (LEM-Type as explicit term); --safe forbids global postulate | `Classical.classic` as library axiom; classifying modules not native | `Classical.em` pervasive in Mathlib; classical and constructive can't coexist in one namespace without effort |
| 2 — DNE | ¬¬ defined as function type; dne→lem proved directly; type checker enforces absence of DNE in constructive module | ¬¬ in Prop; proof-irrelevance makes monad structure trivial; DNE from Classical | ¬¬A → A provable from Classical.em; constructive/classical boundary invisible |
| 3 — PropExt | propExt = ua (isoToEquiv ...) — a defined term; transport along it computes (applies f) | propExt from univalence axiom; no computation rule; transport blocked | propext is a primitive axiom; no computation; independent of univalence |
| 4 — Optional Axiom | ClassicalWorld and ConstructiveWorld in same file, same --safe flag; coexistence is syntactic | Classical.classic is global; separate files needed for separation | Em pervasive; no clean syntactic coexistence |
| 5 — DecEq | Discrete from BMV.Relation.Nullary.Base; Discrete→isSet (Hedberg) from library | EqDec typeclass; Hedberg in HoTT library; similar story | DecidableEq typeclass; Hedberg less prominent; h-level consequences less visible |
| 6 — DNE Translation | ¬¬ monad structure checked definitionally; dn-app, dn-pair-intro as explicit terms | monad structure in Prop; all terms equivalent by irrelevance | Classical.em makes translation trivial and invisible |
| 7 — Same Proof? | funExt-section and funExt-refl hold by refl (definitional); the path IS the proof | funext_section requires propositional proof; not definitionally equal | funext_section trivial (Prop); no path-level distinction |
| 8 — Markov | postulate without --safe; honest boundary; LEM → MP proved | also postulated; same admissibility story; classical Coq includes it | not in Mathlib; same intermediate role; same admissibility status |
| 9 — FunExt | proof term is `λ i x → p x i`; round-trips by refl; COMPUTES | functional_extensionality is an axiom; no reduction; transport blocked | funext produces a proof but not via interval; no computation rule |
| 10 — Cubical Interval | I : IUniv (not a type); transp, hcomp as primitives; sym-sym = refl by definition | no interval; J is an axiom with reduction for refl only; hcomp absent | no interval; Eq in Prop; J trivial; no cubical machinery |
| 11+12 — Univalence Theorem | ua defined via Glue; uaβ is a reduction rule; transport computes | Univalence is Axiom; no reduction; transport stuck | univalence not primitive; transport does not compute via equiv |
| 9+13 — Computational HIT | data TwoPoint native; bridge path constructor accepted; PathP over ua-path computes | TwoPoint requires axioms for path constructor; transport stuck | HITs with path constructors not supported in kernel |
| 14 — Coexistence | BaseTheory module shared; ClassicalWorld parametrized; both in one --safe file | Classical.classic is global; coexistence by file separation, not modules | Classical.em pervasive; coexistence requires avoiding Mathlib |
| 15 — Brouwer | entire development in --cubical --safe; univalence computes; HITs native | requires multiple axioms; transport partially blocked | requires Classical, funext axioms; HITs absent |

Status legend: ✓ = mathematically equivalent  ✗ = content lost (computation blocked or absent)

---

## Philosophical Footnote: What Cubical Agda's Demands Reveal

Cubical Agda demands computation. Every proof must reduce.

This demand is not a restriction — it is a revelation. When the type checker
asks for a reduction rule for `ua`, it is not being pedantic. It is asking:
*what does this path mean?* A path in type-space `A ≡ B` must mean something
when you transport along it. An axiom gives you the path but refuses to say
what it means. The Glue type says: the path means "apply the equivalence."

Brouwer's original objection to Hilbert was not that classical mathematics
is false. It was that classical mathematics erases meaning. A proof by
contradiction tells you the thing exists; it does not tell you *which* thing.
The Mole's proof of `f ≡ g` from an axiom is correct. But it does not
normalize. When Achilles asks "what does this path do when you transport along
it?", the axiomatic system says: "I don't know. It just exists."

Cubical type theory answers every such question. `transport (ua e) x` reduces
to `equivFun e x`. The path means something. The proof computes.

This is the difference between the two columns on the blackboard. Not:
one is right and the other is wrong. But: one knows where the tunnels lead.

The grey chalk line between them is the question that remains: how much of
classical mathematics can be given computational content, and how much must
remain in the dark?

Chapter ∞ will ask this question differently. It will ask: which universe?

The line remains on the board. Achilles does not erase it.

---

*This file compiles cleanly with `agda --cubical --safe BrouwersVindication.lagda.md`
(or via `bash check-agda.sh chapter+15`). Every import above type-checks.
The Markov principle (Ch15.Markov) is documented as the exception:
it drops --safe to use a postulate, and is deliberately not imported here.*
