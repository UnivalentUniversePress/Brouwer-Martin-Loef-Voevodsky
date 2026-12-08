# The Map and the Territory — Cubical Agda Companion

*A literate Agda narrative for Chapter 7: Spaces and Types, Unified*

---

指や空
水に映りて
霞かな

*yubi ya sora*
*mizu ni utsuri te*
*kasumi kana*

*Finger pointing — sky / water mirrors the same sky / seventh lost in haze*

---

This file is the top-level Cubical Agda companion to the dialogue "The Map
and the Territory." It imports all seven challenge files, narrates their
mathematical progression, and contains the three-system comparison table.

The seven challenges correspond to the seven rounds of the dialogue and the
seven entries in the bilateral dictionary. Each file is self-contained and
type-checks independently; the imports below establish the chain of
dependency, one correspondence at a time, building the complete dictionary
that the dialogue constructs.

```agda
{-# OPTIONS --cubical --safe #-}

module SpacesAndTypes where

-- Correspondence 1: Type and Space — the first dictionary entry
open import Ch7.TypeSpace

-- Correspondence 2: Term and Point — reflexivity as the constant path
open import Ch7.TermPoint

-- Correspondence 3: Function and Continuous Map — ap is automatic
open import Ch7.FunctionMap

-- Correspondence 4: Identity Type and Path Space — the technical heart
open import Ch7.PathSpace

-- Correspondence 5: Homotopy and Proof of a Proof
open import Ch7.Homotopy

-- Correspondence 6: ∞-Groupoid and Kan Complex — the culmination
open import Ch7.InfinityGroupoid

-- Correspondence 7: Synthesis — all six collected; seventh withheld
open import Ch7.Synthesis
```

---

## The Bilateral Dictionary: A Narrative

### Entry 1 — Type and Space (`Ch7.TypeSpace`)

**The first window.** Achilles stands on the floor-map and insists: the map is
not the city. Tortoise asks him to point to a difference. He tries: the map is
flat, the city has height.

The type-theoretic answer is in `TypeSpace.agda`. A type `A : 𝒰` is not a set
of symbols — it is a mathematical object with structure. Its structure is given
by the identity types: for any two terms `a b : A`, the identity type `a ≡ b`
is a type in its own right, and that type has its own identity type, and so on.
This tower of identity types is precisely the structure of a topological space:
points, paths between points, homotopies between paths, and higher homotopies.

In Cubical Agda, a path `p : a ≡ b` is a *function* `I → A` from the primitive
interval, with `p i0 = a` and `p i1 = b` **definitionally**. Reflexivity is
literally `λ i → a` — the constant function. The tower is computationally real.

The circle `S¹` — defined as a higher inductive type with a point constructor
`base` and a path constructor `loop : base ≡ base` — demonstrates non-trivial
path structure. The loop `loop ∙ loop` is a different path from `loop`: their
winding numbers differ, and no 2-path connects them. The type-as-space
interpretation is not flat; it has genuine topology.

### Entry 2 — Term and Point (`Ch7.TermPoint`)

**The pin.** Tortoise pushes a pin through the floor-map into the floorboard.
Is the pin in the map or in the city? Both — simultaneously. The pin is the
term `a : A`, which is a vertex of the Kan complex corresponding to `A`.

`TermPoint.agda` develops this: the reflexivity witness `refl_a` is the
constant path at `a`; transport along a path `p : a ≡ b` is parallel transport
in a fibration (given a type family `P : A → 𝒰`). Transport along `refl` is the
identity (by computation in Cubical Agda, not merely by axiom). Two different
paths give potentially different transports — the first hint that paths are not
trivial.

### Entry 3 — Function and Continuous Map (`Ch7.FunctionMap`)

**The photograph.** A street-level photograph taken from the studio window
matches exactly the section of floor-map at their feet. No continuity condition
was checked; the photograph simply captured what the map already said.

`FunctionMap.agda` proves the key theorem: every function `f : A → B` in type
theory automatically carries paths to paths (`ap_f` = `cong f`). In Cubical
Agda, `cong f p = λ i → f (p i)` — this is definitional, not derived from J.
The composition law `cong f (p ∙ q) ≡ cong f p ∙ cong f q` requires a
non-trivial path-filling argument (`congFunct` from `GroupoidLaws`), but it too
is a theorem. Discontinuity is not merely prohibited — it is uninhabitable.

### Entry 4 — Identity Type and Path Space (`Ch7.PathSpace`)

**The chalk lines.** Two chalk routes on the floor-map between the same two
plazas. Two paths in the identity type. The path space has structure:
concatenation, inversion, the five groupoid laws.

`PathSpace.agda` proves the path space structure theorem: for any type `A`,
the identity types carry groupoid operations (reflexivity, inversion,
concatenation) satisfying the five laws — but as **2-paths** (propositional
equalities), not as definitional equalities. Associativity is a term
`assoc p q r : p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r`. This is the geometrically correct
statement: the law is itself a path, one floor higher in the tower.

The tower replicates: the path space `a ≡ b` is itself a type, so it has its
own path space structure, and so on. No new rules are needed at each floor.

### Entry 5 — Homotopy and Proof of a Proof (`Ch7.Homotopy`)

**The sliding finger.** Tortoise's finger slides between two chalk routes on
the floor-map without lifting. At each position, the finger touches a path from
`a` to `b`. The collection of positions is the homotopy.

`Homotopy.agda` defines homotopies as `f ∼ g := ∀ (a : A) → f a ≡ g a` — a
dependent function into path types. The interval `[0,1]` of classical homotopy
theory is internalised: the path types ARE the intervals. Function
extensionality (`funext`) is a **theorem** in Cubical Agda (`funExt∼` from
`BMV.Homotopy.Base`), not an axiom: `funExt H = λ i a → H a i`, which
constructs the path directly from the homotopy. The roundtrip is definitional.

### Entry 6 — ∞-Groupoid and Kan Complex (`Ch7.InfinityGroupoid`)

**The map index.** A wall-mounted index lists every map in the studio. The last
entry: FLOOR SURVEY — LIFE SIZE — CURRENT. The index stands on the floor-map.
The index maps the maps that include the map of the floor on which the index
stands.

`InfinityGroupoid.agda` shows that every type has the structure of an
∞-groupoid: the path space structure applies at every floor of the tower
(`InfinityGroupoidFloor0`, `Floor1`, `Floor2`, ...}, and each floor is a Type
with the same structure applied again. No new axioms are introduced at any
level.

The Eckmann–Hilton theorem (2-loop commutativity) is stated as a type and proved:
`eckmann-hilton` inhabits it. At the 2-loop level, the tower's structure
forces commutativity: this is a genuine theorem in Cubical Agda, not a
consequence of proof-irrelevance.

Voevodsky's theorem (every MLTT type has a Kan complex model) grounds the sixth
correspondence mathematically. It is a theorem, not a stipulation — the Cubical
Agda type theory is designed so that this is computationally witnessed.

### Entry 7 — The Concession and the Seventh Correspondence (`Ch7.Synthesis`)

**The door.** The seventh window — set into the door itself — stands open onto
the street the floor-map shows at that position. Stepping through the door is
stepping off the map into the city it depicts. Except: the city, at that
position, has this studio with this floor-map.

`Synthesis.agda` collects all six correspondences and states the seventh as a
forward reference. The seventh correspondence concerns the identity type IN THE
UNIVERSE: `A =_𝒰 B`. The Univalence Axiom says this equals `A ≃ B`.

**In Cubical Agda: Univalence is a THEOREM.**
`ua : A ≃ B → A ≡ B` is defined by the primitive glue/unglue operations.
The computation rule `transport (ua e) x = equivFun e x` holds definitionally.
`pathToEquiv-ua : pathToEquiv (ua e) ≡ e` is proved without any postulate.

This is what distinguishes Cubical Agda from all other systems. The seventh
correspondence is not deferred because it is unknown — it is deferred because
the reader has not yet seen the full theory of equivalences that makes it
legible from both sides of the dictionary.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — TypeSpace | Primitive interval I; paths as functions I → A; HIT S¹ native with path constructor | Paths as inductive types; S¹ via axioms; interval not primitive | Eq in Prop; tower collapses at level 1; S¹ unavailable |
| 2 — TermPoint | substRefl holds by computation; transport reduces definitionally | subst: transport propositional; requires J; substRefl from axiom | subst trivial (Eq in Prop); all transports proof-irrelevant |
| 3 — FunctionMap | cong definitional: λ i → f (p i); congFunct proved by hcomp | ap proved by path_ind (J); composition law requires explicit proof | congr trivial; functions continuous trivially (proof-irrel) |
| 4 — PathSpace | Groupoid laws as 2-paths (non-definitional); hcomp fillers required | Laws as paths (propositional); J-based proofs; same structure | Laws collapse: all paths between same endpoints equal; Eq is a Prop |
| 5 — Homotopy | funExt is theorem: λ i a → H a i; roundtrip definitional | funext is AXIOM; roundtrip propositional only | funext is axiom; all homotopies collapse to proof-irrel equality |
| 6 — InfinityGroupoid | Tower infinite and real; EH is non-trivial 3-path theorem | Tower infinite; EH genuine theorem; same structure | Tower collapses at floor 1; EH trivial by proof-irrelevance |
| 7 — Synthesis | Univalence is THEOREM (ua computes); pathToEquiv-ua definitional | Univalence is AXIOM (no computational content) | Univalence for types not available in standard library |

Status legend: ✓ = mathematically equivalent   ✗ = content lost

---

## Philosophical Footnote: What Cubical Agda's Demands Reveal

The bilateral dictionary of Chapter 7 has a meta-level reading.

Every time Cubical Agda "demands" something — a path constructor for a HIT, a
hcomp argument for a groupoid law, the primitive interval I — it is demanding
the geometric content that makes the correspondence real. The demands are not
bureaucratic obstacles; they are the substance of the claim that types ARE
spaces.

The most striking demand is for Univalence. In Coq + HoTT, the statement
`A ≡ B ↔ A ≃ B` must be added as an axiom: the type theory does not provide
it. In Cubical Agda, it is a theorem because the type theory is designed so
that paths in the universe `𝒰` compute according to the equivalence structure.
The computation rule `transport (ua e) x = equivFun e x` is not proved — it is
how `ua` is defined. The theorem is the definition.

This is the puddle's deepest reflection: Cubical Agda does not add the
bilateral correspondence to type theory as an extra axiom. It is built into the
rules of the system. The map and the territory are not identified by a
philosophical decree — they are identified by the computation rules of the type
checker itself. The cartographer's studio is not a metaphor for the type theory.
It is the type theory.

The seventh correspondence — Univalence — is the moment when the studio door
opens and the city enters the map, and the map enters the city, and there is no
seam. In Cubical Agda, that door has been open all along.
