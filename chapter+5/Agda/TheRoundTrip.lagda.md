# The Round Trip — Cubical Agda Companion

*A literate Agda narrative for Chapter 5: Homotopy and the Fundamental Group*

---

*石の辺や*
*霞たつ岸*
*数増ゆる*

*ishi no be ya / kasumi tatsu kishi / kazu mayuru*

*Again at the cairn — / the shore where mist still rises / one more than before*

---

This file is the top-level Cubical Agda companion to the dialogue "The Round Trip."
It imports all five challenge files, narrates their mathematical progression, and
contains the three-system comparison table.

The five challenges correspond to the five windings of the dialogue: five circuits
of the same theorem — π₁(S¹) ≅ ℤ — each approached from a deeper direction.
The Agda files are ordered by the dialogue's five approaches: intuitive, geometric,
algebraic, categorical, and synthetic.

```agda
{-# OPTIONS --cubical --safe #-}

module TheRoundTrip where

-- Winding 1: The winding number as a homotopy invariant
open import Ch5.WindingNumbers

-- Winding 2: The universal cover and path lifting
open import Ch5.CoveringSpaces

-- Winding 3: Van Kampen's theorem and the free group
open import Ch5.VanKampen

-- Winding 4: The fundamental groupoid; groupoid laws as 2-paths
open import Ch5.FundamentalGroupoid

-- Winding 5: The synthetic loop space; encode-decode; univalence as a theorem
open import Ch5.SyntheticLoop
```

---

## The Five Windings: A Narrative

### The Cairn — Before the First Circuit

Before dawn, at the circular alpine lake. Achilles and Tortoise stand at the cairn
— the conventional basepoint, the reference location on a path with no beginning
and no end. On the marker post beside it: Escher's *Whirlpools*, two interlocking
vortices of fish, each revolution counting forward or backward depending on which
school you follow.

The question Achilles brings to the walk: *what does it mean to go around?*

---

### Winding 1 — `Ch5.WindingNumbers`

**The winding number as a homotopy invariant.**

The first approach is intuitive: going around once clockwise is +1; anticlockwise,
−1; doing nothing, 0. The winding number is a function from loops to integers.

Cubical Agda makes this immediate: the circle S¹ is a HIT with a path constructor
`loop : base ≡ base`, and the winding number `winding : ΩS¹ → ℤ` is defined via
`encode` — transport along the helix fibration, starting at 0. The computation
is definitional: `winding loop = pos 1` by reduction, not by proof.

The key algebraic fact — `winding (p ∙ q) = winding p + winding q` — is
`winding-hom`, proved in the library. This makes the winding number a group
homomorphism. The isomorphism `ΩS¹Isoℤ` then establishes the bijection.

Achilles: *"The clock goes around once: +1. Twice: +2. The integer accumulates."*

---

### Winding 2 — `Ch5.CoveringSpaces`

**The universal covering space and the lifting of paths.**

The second approach is geometric: unroll the circle into a line. The real line ℝ
(represented here by ℤ) lies above S¹ as a universal cover. Every loop in S¹
lifts uniquely to a path in ℝ. The winding number is the endpoint of the lift.

In Cubical Agda, this is the helix fibration `helix : S¹ → Type` with:

- `helix base = ℤ` (the fibre is the integers)
- Transport along `loop` acts by `sucℤ` (definitionally, via `ua(sucEquiv)`)

The encode function `encode base : (base ≡ base) → ℤ` is exactly the lift:
start at 0, transport along the loop, arrive at the winding number.

The key definitional equalities — `encode base loop = pos 1`,
`encode base refl = pos 0` — type-check by reduction. **Univalence is a theorem**
here: `ua(sucEquiv)` is constructed from the Glue type, not postulated.

---

### Winding 3 — `Ch5.VanKampen`

**The free group on one generator and Van Kampen's theorem.**

The third approach is algebraic: the fundamental group of S¹ is the free group
on one generator — ℤ — because S¹ is assembled from contractible pieces with
one monodromy.

The free group `FreeGroup Unit` is a HIT with five kinds of path constructors
for the group laws: `assoc`, `idr`, `idl`, `invr`, `invl`. Defining a function
`FreeGroup Unit → ℤ` requires pattern matching on *all* constructors, including
these path constructors — each requires a proof that the corresponding equation
holds in ℤ.

This is the algebraic demand of the HIT: the winding number function
`winding : FreeGroup Unit → ℤ` is not merely a function on the generators;
it must respect the group structure, and the type checker verifies this by
requiring a term for each path constructor case.

---

### Winding 4 — `Ch5.FundamentalGroupoid`

**The groupoid laws as 2-paths; basepoint independence.**

The fourth approach is categorical: instead of fixing a basepoint, consider the
entire fundamental groupoid Π₁(X) — one object per point, one morphism per path.

The crucial observation from the dialogue: *"The groupoid law is an object, not a
theorem."* Associativity of path concatenation is not a truth value — it is a
specific 2-path `assoc p q r : p ∙ q ∙ r ≡ (p ∙ q) ∙ r` that lives as a term
in the type theory.

Cubical Agda makes the 2-path structure concrete: `assoc p q r` is defined using
the interval, giving a function `I → (x ≡ w)` — a 2-dimensional cube. The
unit laws `lUnit`, `rUnit` and cancellations `lCancel`, `rCancel` are similarly
2-paths.

The basepoint independence isomorphism `conjugate : (x ≡ y) → (x ≡ x) → (y ≡ y)`
uses these 2-paths for its construction.

---

### Winding 5 — `Ch5.SyntheticLoop`

**The synthetic encode-decode proof; ΩS¹ ≅ ℤ as a theorem.**

The fifth approach is synthetic: work entirely within type theory. The circle
is defined, the fibration `helix` is defined using `ua`, encode and decode are
defined, and their mutual inverse properties are proved.

The five windings converge here:

1. `winding` (Ch. 1) = `encode base` (Ch. 5): the same function, two descriptions
2. `encode base loop = pos 1`: definitional (univalence computes)
3. `decodeEncode`: every loop is the power of its winding number (S¹ induction)
4. `windingℤLoop`: the winding number of loop^n is n (ℤ induction)

The synthesis: the covering-space argument (Winding 2) and the type-theoretic
argument (Winding 5) are the same argument written in different languages.
`encode` is the lift; `decode` is the section; the isomorphism is the theorem.

**Univalence is a theorem, not an axiom.** The path `ΩS¹ ≡ ℤ` is proved by
`ΩS¹≡ℤ = isoToPath ΩS¹Isoℤ`, using `isoToPath` which invokes univalence
as a theorem proved from Glue types in Cubical Agda.

---

### The Cairn Again

Achilles and Tortoise return to the cairn. Five circuits. The mist is gone.
The postcard of *Whirlpools* is still on the marker post, the fish still turning.

The answer to the opening question — *what does it mean to go around?* — is:
it means exactly what you think. An integer, signed, constructive, computable,
categorically inevitable, synthetically derivable. The winding number is real.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — WindingNumbers | The HIT `S¹` with `loop : base ≡ base`; `winding : ΩS¹ → ℤ` defined via transport along `helix`; `winding loop = pos 1` is definitional (univalence computes); `ΩS¹ ≅ ℤ` proved from the encode-decode pair | Circle HIT with separate axioms; `winding` defined via J and the covering space; transport along `ua e` requires an extra axiom for computation | Eq in Prop; `ΩS¹` is a type, but all loops are identified; winding number cannot distinguish loop from loop ∙ loop; the isomorphism ΩS¹ ≅ ℤ is inaccessible ✗ |
| 2 — CoveringSpaces | The helix fibration `helix : S¹ → Type` defined by S¹ recursion with `helix base = ℤ` and `transport (helix ∘ loop) n = sucℤ n` definitionally; this requires `ua(sucEquiv)` as a path of types, which is a theorem (Glue types) not an axiom | The covering space exists; `helix` is defined; the computation `transport (ua e) x = e x` requires an explicit axiom for computation | The covering space theorem holds as a classical statement; constructive path lifting is inaccessible because all paths are proof-irrelevant ✗ |
| 3 — VanKampen | `FreeGroup A` is a HIT with path constructors `assoc, idr, idl, invr, invl, trunc`; defining functions on `FreeGroup` requires handling all 10 constructors (5 point + 5 path) including checking group laws in the target; no category theory infrastructure needed | FreeGroup is axiomatised; the group laws are separate postulates; the Van Kampen proof requires a separate HIT for the pushout of groupoids | FreeGroup exists as a quotient in Mathlib; group laws hold propositionally; the HIT structure is absent ✓ (algebraically equivalent) |
| 4 — FundamentalGroupoid | Groupoid laws `assoc, rUnit, lUnit, rCancel, lCancel` are genuine 2-paths in `p ≡ q` types; they carry computational content as 2-dimensional cubes; asking whether two 2-paths are equal requires a 3-path; no quotienting is performed | The groupoid laws exist as terms proved by J; they carry computational content; the situation is structurally similar ✓ | The groupoid laws exist but are collapsed by proof-irrelevance; `assoc p q r` and `refl` are propositionally equal (both in Prop); the hierarchy above h-level 0 is erased ✗ |
| 5 — SyntheticLoop | `ua(sucEquiv) : ℤ ≡ ℤ` is a theorem proved from Glue; transport along it is definitional; the encode-decode isomorphism `ΩS¹Isoℤ` is proved internally; `ΩS¹ ≡ ℤ` as a path of types uses `isoToPath` (which invokes proved univalence); the commutativity `comm-ΩS¹` follows from the isomorphism | Univalence is an AXIOM (no computational content); `transport (ua e) x ≡ e x` requires a separate propositional axiom; the encode-decode proof exists in the HoTT library but lacks the definitional equalities ✗ | Univalence imported from Mathlib with no computational content; π₁(S¹) ≅ ℤ is a theorem but proved classically; the synthetic path-level proof is inaccessible ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote: What Five Circuits Reveal

Achilles asked: *what does it mean to go around?*

After five circuits, the answer is complete. But the more interesting observation
is what Cubical Agda demanded in order to accept the proof.

**Univalence as a theorem is not a cosmetic detail.** When Tortoise says in Winding 5
that "the path `loop` in S¹ corresponds, under `code`, to the path `ua(succ)` in `𝒰`
— the path given by the successor equivalence," she is describing a computation.
In Cubical Agda, this computation reduces definitionally: `transport (ua e) x` is
`e x` by the operational semantics of the Glue type. The type checker verifies
this not by adding an extra axiom but by reducing the term.

In Coq + HoTT, the same statement requires a propositional equality — an additional
axiom asserting that transport and ua commute in the expected way. The mathematics
is the same; the computational content differs. One produces a normal form; the
other produces a proof tree.

**The free group's path constructors are not decoration.** Winding 3 reveals
something structural: defining a function `FreeGroup Unit → ℤ` is not merely
specifying where the generator goes. It requires specifying where all five
group-law path constructors go — proving that the group equations hold in ℤ.
This is the type theory demanding that the map respect the structure it is
claiming to be a homomorphism of. The obligations are not hidden; they appear
as explicit pattern-matching cases.

**The groupoid laws as 2-paths are not a philosophical position.** They are a
provable fact about how path concatenation in Cubical Agda works. `assoc p q r`
is a term, not a theorem. It inhabits a type. It can be transported, composed,
reversed. Two different witnesses to associativity can be asked whether they are
equal — and the answer is a 3-path, not a truth value.

In Lean 4, associativity of paths is true, but it is a proposition in Prop.
There is only one proof. The 3-path above is trivially refl. The tower collapses.

**What the five windings share.** The same integer — the winding number — emerges
from five different directions. In the type theory, this is not a coincidence but
a theorem: each approach is definitionally or propositionally equal to each other
via the encode-decode isomorphism. The five paths around the theorem are homotopic
to each other.

The dialogue begins with a question and ends at the same question, now answered.
The proof is itself a round trip.

---

*The postcard fish are still winding. The clock in Achilles's pocket is still
turning. The winding number of the walk itself is five. All five circuits are
present simultaneously from the cairn — the lowest still barely visible through
the remnant haze, the highest here in clear morning air.*

---

*Note: This file is the Cubical Agda companion to Chapter 5 ("The Round Trip").
The five challenge files are:
`Ch5/WindingNumbers.agda`, `Ch5/CoveringSpaces.agda`, `Ch5/VanKampen.agda`,
`Ch5/FundamentalGroupoid.agda`, `Ch5/SyntheticLoop.agda`.*
