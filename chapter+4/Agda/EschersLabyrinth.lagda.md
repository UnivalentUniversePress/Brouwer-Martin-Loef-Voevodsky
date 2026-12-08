# Escher's Labyrinth — Cubical Agda Companion

*A literate Agda narrative for Chapter 4: The Topology of Continuity*

---

This file is the top-level Cubical Agda companion to the dialogue "Escher's
Labyrinth." It imports all four challenge files, narrates their mathematical
progression through the four gates of the hedge maze, and contains the
three-system comparison table.

The four challenges correspond to the four rounds of the dialogue and the four
faces of the same jewel: point-set topology, algebraic topology, categorical
topology, and type-theoretic topology. Each file is self-contained and
type-checks independently; the imports below establish the dependency chain.

```agda
{-# OPTIONS --cubical --safe #-}

module EschersLabyrinth where

-- Challenge 1: Topological spaces and the first definition of homotopy
open import Ch4.TopologicalSpaces

-- Challenge 2: Homotopy as a relation; the Mole's position; the deformation is genuine
open import Ch4.HomotopyRelation

-- Challenge 3: Natural transformations as categorical homotopies; the 2-cell
open import Ch4.NaturalTransformations

-- Challenge 4: The type-theoretic synthesis; funext as theorem; the groupoid tower
open import Ch4.FunctionHomotopy
```

---

## The Four Gates: A Narrative

### Gate 1 — Topological Spaces (`Ch4.TopologicalSpaces`)

Achilles stands at the first gate and reads the inscription: a topological
space is a set with a notion of nearness, and a continuous map is one that
preserves it. In type theory, every function is automatically continuous in
the homotopy sense — the relevant structure is not open sets but paths.

A homotopy `H : f ~ g` is defined as `∀ (x : X) → f x ≡ g x`. In Cubical
Agda, each `f x ≡ g x` is a function `I → Y` with endpoints `f x` and `g x`,
so `H` is a 2-dimensional term: one dimension from `X`, one from `I`. This is
not an assertion that `f` and `g` are equal — it is a specific deformation, a
term with computational content.

Achilles's closing question — "The deformation itself, is it just a proof? Or
is it something?" — is the question that drives the remaining three gates.

### Gate 2 — Homotopy Relation (`Ch4.HomotopyRelation`)

The Mole surfaces through the root-mat with his lantern and his ledger. His
position: homotopy is an equivalence relation; record the class `[f]`, forget
the witness `H`. This is formalised as `MolePropHomotopy`: the axiom that
`isProp (f ~ g)` for all `f g`.

The file shows that `MolePropHomotopy` is not provable in Cubical Agda — it
is an hypothesis, not a theorem. Under that hypothesis all homotopies collapse
to a single entry in the ledger. Without it, the type `f ~ g` has as many
inhabitants as there are paths in the function space, and two inhabitants `H₁`
`H₂` require a 2-homotopy `H₁ ~~ H₂` to be identified.

The h-level analysis makes the tower visible: if `Y` is a set, `f ~ g` is a
proposition (the Mole's world); if `Y` is a groupoid, `f ~ g` is a set; and
so on. The propositional truncation `∥ f ~ g ∥₁` formalises exactly what the
Mole's ledger records — and shows what is lost when it is applied.

### Gate 3 — Natural Transformations (`Ch4.NaturalTransformations`)

The third quadrant has a carved naturality diagram on its gate. The Tortoise
explains: a natural transformation `η : F ⇒ G` assigns to each object `A` a
morphism `η ⟦ A ⟧ : F .F-ob A → G .F-ob A`, subject to the naturality square.

The file uses the foundation's `NatTrans` record. Vertical composition
`_●ᵛ_` is `seqTrans`; horizontal composition is `whiskerTrans`. The two
whiskering compatibility lemmas —

- `lwhisker-vcomp`: left whiskering distributes over vertical composition
  (definitionally; proof is `makeNatTransPath refl`)
- `rwhisker-vcomp`: right whiskering distributes over vertical composition via
  `F-seq` (the functor composition law; proof uses `funExt` and `F-seq`)

— are proved as genuine terms. Each proof is a path between natural
transformations: a 2-cell. The Mole writes "2-path?" in his ledger. In
Cubical Agda, the 2-cell exists whether or not he records it.

### Gate 4 — Function Homotopy (`Ch4.FunctionHomotopy`)

The Crab arrives through the fourth gate carrying four leaves. He holds up
four fingers and names the structure: a 4-groupoid of approaches, each a face
of the same jewel.

The type-theoretic synthesis: `f ~ g :≡ ∀ x, f x ≡ g x`. Function
extensionality is proved by argument transposition — `funext-by-transposition H
= λ i x → H x i` — which is definitional in Cubical Agda. The two roundtrip
equations `funext-roundtrip1` and `funext-roundtrip2` both hold by `refl`.
This is unavailable in Coq (where funext is an axiom) or Lean 4 (where all
homotopies collapse in Prop).

The groupoid laws for homotopy composition — associativity, left/right unit,
left/right cancellation — are proved by `funExt` applied to the corresponding
laws in `Y`. Each law is a 2-cell: a path between paths between functions.

The tower continues: `_~~_` is the type of 2-homotopies; its inhabitants
are paths in `f ~ g`; their equality requires 3-paths. The funext equivalence
`(f ~ g) ≃ (f ≡ g)` is a theorem, proved via `isoToEquiv` from `funExtIso`.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — TopologicalSpaces | `H : f ~ g` is a genuine 2d term `(x : X) → I → Y`; `funExt` by transposition; roundtrips are `refl` | `H : ∀ x, f x = g x` is proof-relevant; `funext` is a postulated axiom; no definitional roundtrip | `H : ∀ x, f x = g x` lives in `Prop`; all homotopies are equal by proof irrelevance; tower collapses |
| 2 — HomotopyRelation | `MolePropHomotopy` is not provable; `isProp (f ~ g)` depends on h-level of `Y`; truncation `∥ f ~ g ∥₁` is explicit | `isProp (f ~ g)` depends on h-level of `Y`; proof-relevant; no automatic collapse | `isProp (f ~ g)` is automatic (= in Prop); Mole's axiom holds definitionally; tower is flat |
| 3 — NaturalTransformations | Whiskering compatibility proofs are genuine 2-cells (`NatTrans ≡ NatTrans`); `makeNatTransPath` reduces to `funExt`; `F-seq` provides computation | Naturality proofs are proof-relevant; interchange requires explicit rewrites; 2-cells exist but need axioms for computation | Equality of nat-trans lives in Prop; all 2-cells are equal; `makeNatTransPath` is trivial |
| 4 — FunctionHomotopy | `funExt` is a theorem by interval transposition; roundtrips are `refl`; groupoid laws hold by `funExt` + Y-laws; `(f ~ g) ≃ (f ≡ g)` via `isoToEquiv` | `funext` is an axiom; roundtrips are propositional; groupoid laws hold but require more steps | `funext` holds (propositionally); `f ~ g = f = g` in `Prop`; no tower; no groupoid structure above `Prop` |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

For Lean 4: challenges 1–4 are all ✗ in the sense that the homotopy tower
is erased — the mathematics of the deformation is invisible to the type
checker. The Mole's position is the definitional stance of Lean 4. It is not
wrong; it is a choice that forecloses the four-gate structure.

---

## Philosophical Footnote

What does it mean that Cubical Agda demands all of this?

In each of the four gates, the demand is the same: the deformation must be
exhibited, not merely asserted. A homotopy `H : f ~ g` is not a proof that
`f` and `g` are the same function. It is a path in the function space — a
specific route from `f` to `g` through the space of all continuous maps
between `X` and `Y`. The route exists whether or not you record it.

The Mole's ledger records only the endpoint: `[f] = [g]`. This is correct.
The homotopy class is a genuine mathematical object. But the class forgets
the deformation — forgets how `f` moves into `g`, forgets that two different
deformations `H₁` and `H₂` may themselves be related by a 2-homotopy.

In Cubical Agda, the choice not to track the deformation must be made
explicitly, by applying propositional truncation `∥_∥₁`. The structure is
present whether or not you use it. In Lean 4, the choice is made for you, at
the level of the type theory's foundations: `Eq` lives in `Prop`, and the
deformation is erased before it can accumulate structure.

This is the gap that the four gates traverse: between a type theory that
can see the full homotopy tower (Cubical Agda), one that can see it via
axioms (Coq + HoTT), and one that cannot see past the first floor (Lean 4).
The gap is not about correctness. All three systems prove the same theorems
about sets. The gap is about what counts as a mathematical object — about
whether the deformation itself is a thing you can hold in your hand, turn
over, compare with another deformation, and ask whether they are equal.

The hedge maze has four quadrants. The Escher print above the gate shows
three staircases in three incompatible gravitational directions. Each
staircase is locally consistent. The figures walking them never meet. The
print predates the conversation and will outlast it. It does not explain
what it means. It is furniture.

---

*This file type-checks with `{-# OPTIONS --cubical --safe #-}`.*
*All four challenge files pass individually and together.*
