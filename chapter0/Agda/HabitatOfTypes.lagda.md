# The Census — Cubical Agda Companion

*A literate Agda narrative for Chapter 0: Habitat of Types*

---

夜明け前
引き出し開ける
同じとは

*yoake mae / hikidashi akeru / onaji to wa*

*Before the dawn comes — / opening each drawer in turn — / what does "same" mean here?*

---

This file is the top-level Cubical Agda companion to the dialogue "The Census."
It imports both concept-cluster files, narrates their mathematical progression,
and contains the three-system comparison table.

The two files correspond to the two structural layers of the chapter: the flat
catalog of types (layer one) and the isSet condition that organizes the catalog
(layer two). The chapter's form enacts its content: two files, no loops, each
with exactly one mathematical function.

```agda
{-# OPTIONS --cubical --safe #-}

module HabitatOfTypes where

-- Concept File A: Basic types — the census entries
open import Ch0.Types

-- Concept File B: isSet proofs — the organizing condition
open import Ch0.HSet
```

---

## The Ascent: A Narrative

### The Sorting Room

Before dawn, in a natural history museum's sorting room, Achilles opens a
notebook and begins his census. The task seems simple: count the inhabitants
of each type. The drawers are labeled. The entries, at first, are obvious.

The two files mirror this opening movement. `Ch0.Types` is the first sweep of
the drawers — unit, empty, boolean, natural numbers, functions, products, sums,
and the identity type. `Ch0.HSet` is the organizing principle that Achilles
does not yet see he is assuming: that every identity type in his census has at
most one inhabitant.

---

### File A — `Ch0.Types`: The Census Entries

The first file demonstrates the four judgment forms of Martin-Löf type theory
as concrete Cubical Agda constructions:

- **Judgment 1** (`A type`): `Bool`, `Unit`, `⊥`, `ℕ`, `A × B`, `A ⊎ B`,
  `A → B` — all established as well-formed types by the module declarations.

- **Judgment 2** (`a : A`): `tt : Unit`, `true : Bool`, `zero : ℕ`,
  `pair-example : Bool × ℕ` — specimens placed in drawers.

- **Judgment 3** (`A ≡ B type`): `Bool ≡ Bool` by `refl` — the identity of
  a type with itself is definitional, not proved.

- **Judgment 4** (`a ≡ b : A`): `J-computes` — in Cubical Agda, `J P base refl`
  reduces to `base` definitionally. The computation rule is a definition,
  not a proposition requiring proof.

The J-rule is demonstrated explicitly. In Cubical Agda, J is not an axiom but
a derived principle from the interval's elimination rule: `J P base p` is
`transp (λ i → P (p i) (λ j → p (i ∧ j))) i0 base`. The computation
`J P base refl ≡ base` holds definitionally.

The census stalls at `census-IdNat`: to prove that any two proofs of
`zero ≡ zero` are equal requires importing `isSetℕ`. This is not an accident
of the proof — it is the chapter's central observation. The statement is true,
but its truth requires machinery (Hedberg's theorem, the encode-decode argument)
that belongs to a different drawer. The type is a census entry; its verification
is the chapter's theorem.

---

### File B — `Ch0.HSet`: The Organizing Condition

The second file proves what the Mole assumed without examination: every type
in the census satisfies `isSet`.

The route to sethood for `ℕ` and `Bool` is **Hedberg's
theorem**: a type with decidable equality (`Discrete A`) is a set
(`Discrete→isSet`). The file makes the chain explicit:

```haskell
  discreteℕ : Discrete ℕ          -- decidable equality by recursion
  Discrete→isSet : Discrete A → isSet A   -- Hedberg
  -- therefore: isSetℕ : isSet ℕ
```

For `Unit`: the type is contractible, hence a proposition, hence a set.
For `⊥`: vacuously a proposition (no elements), hence a set.
For products: `isOfHLevelProd 2` from `BMV.Data.Prod.Properties`.
For function types: `isSetΠ` from `BMV.Foundations.HLevels`.

**`funExt` is a theorem** in Cubical Agda. Paths between functions `f g : A → B`
are functions `I → ((x : A) → B x)`, so function extensionality holds by the
interval's computation rules without any axiom. This is why `isSetΠ` works: it
uses `funExt` internally, and `funExt` is already present in the kernel.

The file closes by exhibiting `notEq : Bool ≡ Bool` — a non-trivial path in the
universe. This is the first indication that `Type` is not a set. Univalence
(a **theorem** in Cubical Agda, proved from the `Glue` type primitive) implies
that `Bool ≡ Bool` has at least two distinct inhabitants: `refl` and `notEq`.
The Crab's gesture — "the drawer labeled 'loop space' is further in" — is
this observation, formalized.

---

## Comparison Table

| Concept | Cubical Agda demanded | Coq/HoTT would demand | Lean 4 would give |
|---|---|---|---|
| A — Basic types | Four judgment forms as kernel rules; `J P base refl` reduces definitionally; `_≡_` is a genuine type in `Type` | Same judgment structure; J is `path_ind` (propositional reduction by default); `Eq` lives in `Type` | `Eq` lives in `Prop`; all proofs of `a = b` are identified by proof irrelevance; `J` computes trivially |
| A — Identity type | `a ≡ b` is `I → A` with definitional endpoints; `refl = λ i → a`; paths are concrete functions, not opaque constructors | `a = b` is an inductive type with constructor `eq_refl`; paths are terms, not functions | `a = b` is a `Prop`; the single-constructor inductive `Eq`; `rfl` is the only proof and all proofs are equal |
| B — isSet definition | `isSet A = ∀ x y → isProp (x ≡ y)` — a genuine predicate; proofs of isSet are terms with computational content | `isSet A` is the same definition; proofs are terms in `Type`; `isProp (x = y)` requires a separate lemma | Every type is automatically a set (Prop-valued equality); `isSet` is trivially provable by `fun_prop` |
| B — funExt | A theorem: holds because `f ≡ g = (I → ∀ x, f x = g x)` by definition of path type | An axiom: `functional_extensionality` must be imported or assumed | A theorem via `propext` + proof irrelevance in `Prop`; but the proof is trivial because all function paths collapse |
| B — Hedberg's theorem | `Discrete→isSet` is a computable collapsing construction; verified by the kernel | `Hedberg` is a proved lemma; uses a choice-free collapsing argument | Automatic: decidable equality implies h-prop equality (proof irrelevance), so nothing to collapse |
| B — `notEq : Bool ≡ Bool` | Exists as a concrete term via `isoToPath notIso`; univalence is a **theorem** from the `Glue` primitive | Exists via the univalence axiom; `ua notEquiv : Bool = Bool` | Does not exist as a distinct term from `rfl`; univalence cannot be expressed because `Eq Bool Bool` is a `Prop` |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote

What does Cubical Agda's handling of Chapter 0 reveal?

The Mole is right — for every type that can be defined by the census (unit,
empty, boolean, natural numbers, finite products and sums, function spaces over
these), the identity type has exactly one inhabitant. The isSet condition is
satisfied. The Mole's ledger is correct.

But the Mole's correctness is not obvious — it is a theorem, proved by Hedberg,
requiring a non-trivial construction (the collapsing function). In Lean 4, the
theorem is invisible: every type is automatically a set because equality lives
in `Prop` and all proofs are identified. The Mole's ledger is correct in Lean 4
for the trivial reason that all ledgers are correct.

In Cubical Agda, the theorem has weight. The collapsing construction in
`Discrete→isSet` is a real function that takes a decision procedure and produces
a path-contraction. The kernel checks it. The correctness is computational.

And then there is `notEq`. The non-trivial `Bool ≡ Bool` path exists in Cubical
Agda as a genuine term — not because an axiom was assumed, but because the `Glue`
type primitive makes the univalence theorem provable. Univalence says that
equivalences between types *are* paths in the universe. The path `notEq` is
witnessed by the equivalence `not : Bool ≃ Bool`.

This is what the census cannot settle: the universe `Type` is not a set, because
it has at least this non-trivial path. The Crab names the level — zero, a set —
for the types in the census, but the space of types themselves lives higher.

The sorting room contains sets. The museum contains the sorting room. The museum
is larger than any floor plan suggested.

The catalog is the first construction. The loop is the first discovery.
