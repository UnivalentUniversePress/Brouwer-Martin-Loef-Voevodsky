# The Unique Point — Cubical Agda Companion

*Chapter −2 of Brouwer, Martin-Löf, Voevodsky: Adventures in the Univalent Universe*

*A literate Agda narrative for Chapter −2: The Contractible Prelude.*

---

This file is the top-level Cubical Agda companion to the dialogue "The Unique
Point." It imports the single challenge file, narrates the mathematical
content, and contains the three-system comparison table.

At h-level −2 there are no challenge rounds. The form follows the content:
one exchange, one file, one center.

```agda
{-# OPTIONS --cubical --safe #-}

module UniquePoint where

-- The single challenge: contractibility of the Unit type
open import Ch2.ContractiblePoint
```

---

## The Mathematics of the Prelude

### Contractibility: the degenerate case

A type `A` is *contractible* — `isContr A` in Cubical Agda — when it
carries a distinguished center `c : A` together with a function that
assigns to every `x : A` an explicit path `c ≡ x`. In Cubical Agda:

```agda-example
-- isContr A = Σ[ c ∈ A ] ((x : A) → c ≡ x)
```

This is not a propositional assertion. It is a Σ-type: both the center and
the path family are first-class computational terms. The path `c ≡ x` is
a function from the cubical interval `I` to `A`, with `p i0 = c` and
`p i1 = x` definitionally.

**Path**'s insight: a contractible space can be continuously deformed onto a
single point — not by decree, but along explicit retraction paths that fill
the entire space.

**Type**'s insight: a contractible type requires no case analysis. There is
one element up to unique proof, and a program needing a value needs no
conditionals, no branches.

They are the same insight.

### The canonical example

```agda-example
isContrUnit-explicit : isContr Unit
isContrUnit-explicit = tt , (λ _ → refl)
```

The center is `tt`. For every `x : Unit` — and the only element is `tt` —
the path `tt ≡ tt` is witnessed by `refl = λ i → tt`. This is a genuine
computation; no axiom is invoked.

### Consequences of contractibility

From `isContr A` we can derive:

- **Any two elements are equal**: via `contr-all-equal`, composing the path
  from `x` back to the center with the path from the center to `y`.

- **The type is a mere proposition** (`isProp A`): `isContr→isProp` lifts
  from h-level −2 to h-level −1.

- **The contractibility predicate is itself a mere proposition**:
  `isPropIsContr` says any two proofs of `isContr A` are equal.
  The notion of contractibility has no interesting higher structure.

### The contractibility of singletons

A fundamental theorem: for any `a : A`, the type
`singl a = Σ[ x ∈ A ] (a ≡ x)` is contractible with center `(a, refl)`.
This is `isContrSingl` in the library. It encodes Type's observation:
the tower of identifications collapses to a single filament.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| Contractibility of `Unit` | `isContr Unit = Σ[ c ∈ Unit ] ((x : Unit) → c ≡ x)`; the path `c ≡ x` is a cubical function `I → Unit`; proof is `(tt , λ _ → refl)` — computes definitionally | `Contr Unit = { center : Unit & ∀ x, center = x }`; path is a term in `Type`; proof is `{center := (); contr := fun x => rfl}` — proof-relevant but not computational | `IsContr Unit`; `IsContr` lives in `Prop`; the path `h.1 = x` is proof-irrelevant; proof is `⟨(), fun _ => rfl⟩` — correct but tower collapses |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

| System | h-level tower | `isContr` | Path type | Notes |
|---|---|---|---|---|
| Cubical Agda | Infinite; all n-cells first-class | Σ-type in `Type`; path is `I → A` | Computation rule | Univalence is a theorem (not an axiom) |
| Coq + HoTT | Infinite; all n-cells proof-relevant | Record in `Type`; path is inductive | Requires `funext` as axiom | Equivalent to Cubical but axiomatic |
| Lean 4 + Mathlib | Collapses at level 0 | `Prop`-valued; path is proof-irrelevant | `Eq` in `Prop` | `Subsingleton.elim` replaces tower above floor 0 |

---

## Philosophical Footnote

Cubical Agda's insistence on computational paths — functions `I → A` — means
that the proof `(tt , λ _ → refl)` does not merely assert that `Unit` is
contractible; it *is* the contraction. The center is handed to you. The path
family reduces. There is nothing left to believe on faith.

This is the force of h-level −2: at the bottom of the hierarchy, every
question has been answered before it was asked. The space is so simple that
inhabiting it requires no choice. The type is not empty; it is saturated.

The two characters in the dialogue — Path and Type — are speaking the same
definition from two sides. Cubical Agda is the system in which those two
descriptions are definitionally equal: the function-from-interval and the
term-witnessing-identity are one and the same mathematical object, seen from
inside the cubical model.

They do not yet know they are the same thing. But the proof assistant already
does.

**The path is the proof.**

---

*Zero layers of self-reference. The regress has not yet begun.*
