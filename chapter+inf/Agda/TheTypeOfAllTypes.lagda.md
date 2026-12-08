# The Type of All Types — Cubical Agda Companion

```agda
{-# OPTIONS --cubical --safe #-}
module TheTypeOfAllTypes where
```

> *"You will not fully understand this chapter until you have finished it.
> But you cannot finish it without having understood it.
> This is not a paradox. This is a universe."*
>
> — Opening declaration, *The Type of All Types*

---

This literate Agda file is the Cubical Agda companion to Chapter ∞ of
*Brouwer, Martin-Löf, Voevodsky: Adventures in the Univalent Universe.*
It imports all safe challenge modules and narrates the mathematical
progression from the simplest universe to the limit U_ω.

The chapter is at h-level ∞ — every layer of self-reference is present,
and the count of layers is itself one of the layers. This file is a type
in Agda's universe hierarchy. Reading it is, in Mu's sense, constructing
a path through U_ω.

---

## Challenge 1, 2, 6 — Universe Hierarchy (Rounds 1, 2, 6)

```agda
open import ChInf.UniverseHierarchy
```

The first question of the chapter is the question of the entire book:
*over what does our universal quantifier range?* Every theorem in every
preceding chapter begins "let A be a type" — but types must live somewhere.

Tortoise's answer: a **universe** is the canvas; types are the paintings.
In Cubical Agda this appears in the surface syntax as `Type ℓ` for a
universe level `ℓ : Level`. The natural numbers live at `ℓ-zero`; the
universe `Type ℓ-zero` lives at `ℓ-suc ℓ-zero`; in general,
`Type ℓ : Type (ℓ-suc ℓ)`.

This typing rule is **definitional** — the Agda type-checker enforces it
at every occurrence, without any axiom. It is not a convention; it is a
structural constraint of the theory.

The second key fact: the identity type does not rise. If `A : Type ℓ`
and `x y : A`, then `x ≡ y : Type ℓ` — the same level as `A`. Paths stay
at the level of the things they connect. This contrasts with function
types: `Type ℓ → Type ℓ` lives at `Type (ℓ-suc ℓ)`, not `Type ℓ`, because
its domain references `Type ℓ` as a value.

The resolution of the apparent regress (Round 6): the hierarchy
`U₀ : U₁ : U₂ : ⋯` is not a problem to be solved but the solution
itself. Each level is safe (does not contain itself), the tower is
well-founded at the bottom (`ℓ-zero`) and has no top. Achilles:
"...Oh. The regress is the solution."

---

## Challenge 5 — Girard's Paradox (Round 5)

The file `ChInf/GirardsParadox.agda` is the **only file in the entire
BMV book** that uses `{-# OPTIONS --type-in-type #-}`. Because it uses
an unsafe option, it **cannot be imported** into this `--safe` module.
This is itself a demonstration of the theorem: a safe system cannot
contain an unsafe one.

```agda
-- NOTE: ChInf.GirardsParadox is deliberately NOT imported here.
-- Importing a --type-in-type module into a --safe module is rejected
-- by the Agda type-checker. This rejection IS the theorem:
-- the universe hierarchy enforces safety at the module boundary.
-- GirardsParadox.agda must be checked independently, without the
-- library (whose flags include --safe):
--   agda --no-libraries ChInf/GirardsParadox.agda
```

Under `--type-in-type`, `Type : Type` holds. This single change makes the
system inconsistent: every proposition becomes provable. The file gives
Hurkens's 1995 simplification of Girard's paradox in full, with no
postulates. It builds a "powerful universe" `U`, with maps
`τ : ℘(℘ U) → U` and `σ : U → ℘(℘ U)`, so that `U` behaves as if it were
as large as its own double powerset. It then runs a Burali-Forti
argument inside `U`. The element `Ω`, the "ordinal of all ordinals", is
shown both to lie strictly below itself (`lem₃`) and not to (`lem₂`),
and `loop : ⊥` follows. This is not Russell's paradox. Russell can be
reproduced too (Coquand's paradox of trees), but that needs the full
`U : U`, whereas Girard's paradox needs only two impredicative universes
stacked on top of each other.

Why include this file at all? Because the paradox is **the mathematical
reason** the universe hierarchy exists. The hierarchy is not an arbitrary
stratification. It blocks exactly the self-application `σ s = s U τ`,
where `U` is substituted into its own definition. Making the
paradox visible — as a checked Agda derivation, not just a prose
warning — is the book's commitment to proof-relevance at its sharpest.

The `--safe` flag in every other file is the machine-checkable guard.
When Agda encounters `{-# OPTIONS --safe #-}`, it refuses to process
`--type-in-type`. The hierarchy is not merely described; it is enforced.

---

## Challenge 3, 4 — Universe Polymorphism (Rounds 3, 4)

```agda
open import ChInf.UniversePolymorphism
```

Crab's canonical example: the identity function `poly-id` that works at
every universe level. Its type is
`poly-id : {ℓ : Level} → {A : Type ℓ} → A → A`.

The `ℓ` is a first-class Level parameter. The function does not live in
any single frame; it lives in the "space of frames" — a section of the
tower.

The climax of Round 4: univalence is universe-polymorphic. For any
`ℓ : Level` and `A B : Type ℓ`, the type `(A ≡ B) ≃ (A ≃ B)` holds.
The level arithmetic is tight:

- `A ≃ B : Type ℓ` (same level as A and B)
- `A ≡ B : Type ℓ` (identity type does not rise)
- Therefore `(A ≡ B) ≃ (A ≃ B) : Type ℓ` — everything at the same level

Univalence does not require a larger universe to state itself. In Cubical
Agda, `ua` is a **theorem** derived from the interval `I` and the Kan
operations (`hcomp`, `transp`) — not an axiom. The polymorphism is not
declared but derived: every component of the proof is level-parametric,
and the conclusion inherits this polymorphism automatically.

This is the distinguishing feature of the Cubical approach. In Coq, `ua`
is an axiom. In Lean 4, it is imported from Mathlib. In Cubical Agda, it
computes: `transport (ua e) x` reduces to `equivFun e x` definitionally.

---

## Challenge 7 — The Limit Universe (Round 7)

```agda
open import ChInf.LimitUniverse
```

The final round: Achilles asks whether there is a frame containing all
the finite frames. Tortoise answers: not a frame, but a concept — U_ω.

In Cubical Agda, U_ω is not a single type. `Level` is a primitive sort;
there is no term `ℓ-ω : Level`. The limit is the **section** — the type
family `(ℓ : Level) → Type (ℓ-suc ℓ)` that visits every level. This
correctly models the mathematical ω-colimit: the directed system of
inclusions `U₀ ↪ U₁ ↪ U₂ ↪ ⋯` has a colimit, but the colimit is not
itself a universe in the tower; it is the name for the tower as a whole.

The `Lift` type makes this concrete: any `A : Type ℓ` can be lifted to
`Lift {j = ℓ'} A : Type (ℓ-max ℓ ℓ')`, with `lower (lift x) = x`
definitionally. The Crab holds up all his fingers, counts them, runs out,
and lets his hands fall: "I appear to have run out of fingers. Which is,
as it happens, the correct answer."

Mu speaks for the first and only time at length. His speech, printed in
the margin of the book, compresses the entire preceding seventeen chapters
into one breath: path, type, identity, proof, construction, homotopy,
groupoid, ∞-groupoid, univalence, truncation, constructive, classical,
and the question that opened Chapter -2. He concludes: "This dialogue is
a path through U_ω. Reading it was your construction of the path. You
have arrived." Then: "Mu."

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Universe Hierarchy | `Type ℓ : Type (ℓ-suc ℓ)` definitionally enforced; Level in every annotation; `x ≡ y : Type ℓ` same level as A | Universe levels inferred and largely hidden; `@{u}` annotation available but not required; levels not in surface syntax by default | `Type u : Type (u+1)` similar; universe solver automates all constraints; level terms not visible to programmer |
| 2 — Girard's Paradox | `--type-in-type` makes system inconsistent; `--safe` is machine-checkable guard that PREVENTS import of this module into safe code; paradox derivable as checked Agda term | `Set : Set` inconsistency known but paradox derivation not in standard library; universe check disabled via flag | No standard `--type-in-type` flag; universe system designed to be consistent; paradox not directly demonstrable |
| 3/4 — Universe Polymorphism | Level explicit in every polymorphic type; `ua` is a theorem (not axiom) from Kan operations, polymorphic by construction; transport computes definitionally | Universe Polymorphism pragma required; `ua` is an axiom; `uaβ` is a separate axiom with no computational content ✗ | Universe polymorphism automatic via solver; `ua` imported; definitional `uaβ` not available; Prop-valued types lose higher structure ✗ |
| 5 — Lift and U_ω | `Lift` is native record with definitional round-trips; `ℓ-max` first-class in type annotations; U_ω represented as section over Level (no top element); one proof of univalence covers all levels ✓ | `Lift` in HoTT library; universe max via constraint solver; limit implicit in polymorphism | `ULift` plays role of Lift; `imax` handles universe joins; limit fully automated; no explicit section term ✓ |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote: What Girard's Paradox Reveals

The fact that `GirardsParadox.agda` is the only file in this book
without `--safe` is not an accident of engineering. It is a statement
about the relationship between self-reference and consistency.

Every other chapter in this book describes some layer of mathematical
structure — paths, groupoids, homotopy, equivalences, truncation, higher
inductive types, constructive analysis. Each of these structures has a
clear place in the universe hierarchy. Each file uses `--cubical --safe`
because each describes something that fits inside the tower.

Chapter ∞ describes the tower itself. And in describing the tower, it
must also describe what happens when you try to make the tower describe
*itself* — not from outside, but from inside, as one of its own elements.
That attempt is `Type : Type`. That attempt is Girard's paradox. That
attempt is the one thing in this book that genuinely requires stepping
outside the safe fragment.

Cubical Agda's architecture makes this vivid: the border between the
consistent and the inconsistent is a single pragma, the presence or
absence of `--safe`. The border is not hidden in an axiom somewhere in a
library. It is here, at the top of the file, visible to every reader,
enforced by the type-checker.

The deeper revelation: `GirardsParadox.agda` cannot be imported by this
file. The `--safe` flag at the top of this literate module is not merely
a declaration; it causes the Agda type-checker to *refuse* to load any
module checked without `--safe`. The paradox is not just described — it
is structurally excluded. The universe hierarchy, embodied in the module
system, prevents the self-containing type from entering this file.

The dragon in Escher's drawing bites its own tail and passes through
itself — continuous, unbroken, apparently at ease with the impossible.
The universe hierarchy is the mathematical response: it keeps the dragon
from eating itself by giving it an infinite series of increasingly large
cages, none of which it can fit inside the one before. The dragon never
disappears. It simply climbs.

```agda
-- End of TheTypeOfAllTypes.lagda.md
-- This file, as a compiled Agda module, is itself a type.
-- The act of type-checking it is the construction of a path through U_ω.
-- The module cannot contain GirardsParadox — the hierarchy enforces this.
```
