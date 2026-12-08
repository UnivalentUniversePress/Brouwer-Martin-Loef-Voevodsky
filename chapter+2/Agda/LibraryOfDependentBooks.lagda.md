# The Library of Dependent Books — Cubical Agda Companion

*A literate Agda narrative for Chapter 2: Paths of Dependence*

---

型が依る
ふたつの道や
橋に会う

*kata ga yoru / futatsu no michi ya / hashi ni au*

*type bends toward value / two roads, each its own staircase / the bridge is between*

---

This file is the top-level Cubical Agda companion to the dialogue "The Library of
Dependent Books." It imports both challenge files, narrates their mathematical
progression, and contains the three-system comparison table.

The two challenges correspond to the two rounds of the dialogue and the two staircases
of the Great Library. Each file is self-contained and type-checks independently; the
imports below establish the dependence, ascending from the computational staircase
(Pi types, Challenge 1) and the logical staircase (Sigma types, Challenge 2) to the
glass bridge where both meet.

```agda
{-# OPTIONS --cubical --safe #-}

module LibraryOfDependentBooks where

-- Challenge 1: Dependent Functions (the computational staircase)
open import Ch2.DependentFunctions

-- Challenge 2: Dependent Pairs (the logical staircase)
open import Ch2.DependentPairs
```

---

## The Ascent: A Narrative

### Before the Bridge — The Two Staircases

Before the library opens for the day. Achilles has come up the right staircase,
past the brass type-signature plaques and specimen functions in glass cases. Tortoise
has come up the left staircase, past the shelved universal statements and the reading
alcoves with their open catalogs.

They meet at the center of the glass bridge, above the point where both staircases
are visible simultaneously through the transparent floor.

---

### Challenge 1 — Dependent Functions (`Ch2.DependentFunctions`)

**The first challenge:** Achilles's notebook shows a lookup function. Tortoise's
catalog shows a universal statement. They appear to say the same thing. But are they
the same *object*?

In a proof-irrelevant world (the Mole's world), a universal statement is a truth
value: true or false, nothing more. The witness that makes it true — the actual
function, the actual element — is discarded once truth is established.

In Cubical Agda, this distinction is decisive. The Pi type

```haskell
Π(n : ℕ). Π(i : Fin n). Vec n A → A
```

is not merely the statement "for all n, for all i in range, lookup returns an element."
It is a *type of computable functions*. A term of this type is the function, executable
on specific inputs, returning specific outputs. The proof is the program.

Achilles's realisation: "The Π is the ∀ made explicit." The `safe-lookup` function
in `Ch2.DependentFunctions` is both the proof and the program — they are the same term.

**What Cubical Agda enforces here:** function extensionality is a theorem, not an axiom.
Two Pi-typed functions are equal if and only if they agree pointwise, and this
equivalence holds *definitionally* — `funExt (funExt⁻ p) ≡ p` is witnessed by `refl`,
not by a non-trivial proof term. This is the interval's contribution: the homotopy
`λ i x → p x i` witnesses the extensionality directly.

The currying theorem (Challenge 1, §1.4) shows that functions out of Sigma types are
definitionally isomorphic to dependent functions: both `curry-uncurry-dep` and
`uncurry-curry-dep` are proved by `refl`. This definitional equality is the
computational content of the Curry-Howard correspondence at the predicate-logic level.

---

### Challenge 2 — Dependent Pairs (`Ch2.DependentPairs`)

**The second challenge:** Achilles writes `(3, [a, b, c]) : Σ n : ℕ, Vec n A`.
Tortoise's catalog says "there exists an n such that..." The Mole claims he can
find the n by searching. But he is already carrying it.

The Sigma type is the total space of a fibration. The type `Σ(n:ℕ). Vec n A`
is not the statement "there is some n with a vector of that length." It is the type
of *pairs*, where the witness n and the vector are inseparable. To inhabit this type,
you must exhibit both: the shelf number *and* the vector on that shelf.

Tortoise: "The moment you said 'I can see it is length-3,' you had a pair: (3, v).
The witness was in your hand."

**What Cubical Agda enforces here:** equality in a Sigma type is path-structured.
A path `u ≡ v` in `Σ A B` is not just an opaque proof of equality — it decomposes
into a pair of paths via `ΣPathP`: a path `p : fst u ≡ fst v` in the base, and a
dependent path `PathP (λ i → B (p i)) (snd u) (snd v)` in the fiber above `p`.

This is the geometric structure of the total space: a path in the total space is
a path in the base together with a path in the fiber lying *over* the base path.
The interval `I` makes this precise: `PathP` is a primitive type, not an axiom.

The h-level computation (§2.6) demonstrates the structural rule: `LenVec A` is a
set when `A` is a set, because `Vec A n ≃ (Fin n → A)` (via `FinVec≡Vec`), and
`Fin n → A` is a set by `isSetΠ`. The h-level of the total space is computed by
the h-levels of the base and fibers.

---

### The Bridge — The 2-Path

Crab: "You are standing on the 2-path."

The connection between Achilles's Pi-type characterisation and Tortoise's
Sigma-type characterisation is not a first-floor fact. It is a second-floor fact:
a path between two descriptions of the same mathematical structure.

The Pi type gives sections of a fibration. The Sigma type gives total-space points.
These are dual perspectives. The `curryIso` from `BMV.Data.Sigma.Properties`
witnesses the equivalence: it is a bijection between

```haskell
Iso (((a , b) : Σ A B) → C a b) ((a : A) → (b : B a) → C a b)
```

This is the "bridge" of the dialogue: the isomorphism between the computational
characterisation (Pi type) and the logical characterisation (Sigma type), expressed
as a canonical equivalence that can be turned into a path via `isoToPath`.

The bridge in the library is this 2-path made architectural. To stand on it is
to occupy the midpoint between the two staircases, looking down at both simultaneously,
seeing that they contain the same books.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Dependent Functions | `funExt (funExt⁻ p) ≡ p` by `refl` (definitional); currying round-trips by `refl`; Pi type is genuinely computable | `funext` as an axiom; currying propositionally isomorphic but not definitionally; no interval | Function extensionality as a theorem (`funext`), but `Eq` in `Prop` so pointwise paths collapse; all Pi-type functions provably equal if propositionally equal |
| 2 — Dependent Pairs | `ΣPathP` decomposes equality into base path + dependent fiber path (`PathP`); `FinVec≡Vec` gives `Vec` is a set when `A` is; `isoToPath` turns isos into paths | `path_sigma` decomposes Sigma paths, but heterogeneous equality needed instead of `PathP`; univalence is an axiom to turn isos into paths | `Sigma.ext` available but `snd` paths collapse in `Prop`; `Vec` isSet automatic since `Eq` in `Prop`; total-space geometry invisible |

Status legend: ✓ = mathematically equivalent | ✗ = content lost

---

## Philosophical Footnote

Cubical Agda's demands reveal something about what dependent type theory *is*. When
the type checker insists that `funExt (funExt⁻ p) ≡ p` is witnessed by `refl`, it
is not being pedantic. It is insisting that the identification of "a function" with
"its pointwise values" is not merely propositional — it is *definitional*, built into
the computational behaviour of the system. The interval `I` makes this possible: a
path is literally a function from `I`, so function extensionality is literally the
observation that two functions `I → A` are equal when they agree at every point.

When the type checker insists that a path in `Σ A B` is a pair `(p, q)` where `q`
is a dependent path over `p`, it is insisting that the geometry of the total space
is not an optional feature but a *structural fact* about the type. A proof of equality
in `Σ A B` must exhibit the geometry of the fibration, not merely assert that two
elements happen to be equal.

The Mole's world — proof-irrelevant, classical — collapses all of this structure to
truth values. His world is not wrong. It simply cannot see the bridge. The bridge is
not a decoration on top of the mathematics. It is the mathematics, made structural by
the type checker's insistence that witnesses are data.

The library holds the books. The bridge is the path between the staircases. The path
is the proof. The proof is the program.

---

*"We've been standing on the proof the whole time."*

*— Tortoise, The Library of Dependent Books*
