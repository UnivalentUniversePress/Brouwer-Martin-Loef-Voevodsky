# The Keeper's Staircase — Cubical Agda Companion (V2)

*A literate Agda narrative for Chapter 6: Infinite Tower — ∞-Groupoids*

---

*霞かな*
*見えぬ頂*
*灯はつづく*

*The stair winds to haze / no summit, no source to trace / the lamp still burns on*

---

This file is the top-level Cubical Agda companion to the dialogue "The Keeper's
Staircase." It imports all six challenge files, narrates their mathematical
progression, and contains the three-system comparison table.

The six challenges correspond to the six rounds of the dialogue and the six floors
of the lighthouse staircase. Each file is self-contained and type-checks
independently; the imports below establish the chain of dependency, ascending floor
by floor, exactly as Achilles and Tortoise ascend the lighthouse.

```agda
{-# OPTIONS --cubical --safe #-}

module InfiniteGroupoids where

-- Challenge 1: Paths as first-class objects (the ground floor)
open import Ch6.Paths

-- Challenge 2: Homotopies (2-paths); the Mole's UIP stated but not assumed
open import Ch6.Homotopies

-- Challenge 3: The infinite tower of iterated loop spaces
open import Ch6.InfiniteRegress

-- Challenge 4: Pentagon coherence; Mac Lane's theorem as a 3-path
open import Ch6.Coherence

-- Challenge 5: The J-rule generates the entire tower
open import Ch6.JRule

-- Challenge 6: Virtuous vs. vicious regress; univalence as a theorem
open import Ch6.VirtuousRegress
```

---

## The Ascent: A Narrative

### Ground Floor — Before the Staircase

Before full dawn, at the base of a lighthouse. The lamp is still turning above.
Achilles and Tortoise have come for the tradition: to watch the keeper extinguish
the lamp at dawn. The keeper has not come down.

On the curved stone wall, Escher's *Spirals* — a torus-ribbon winding in two
directions at once, each coil already containing the suggestion of the next.
The structure is identical at every scale.

---

### Floor 1 — Paths (`Ch6.Paths`)

**The first challenge:** two paths between the same points — are they the same?

In a set, this question is binary: equal or not equal. In a type, it requires a
witness: a 2-path `H : p ≡ q`, an element of the identity type of the identity
type. Cubical Agda makes this concrete: a path `p : a ≡ b` is a function
`I → A` from the interval primitive, with `p i0 = a` and `p i1 = b`
definitionally. Reflexivity is `λ i → a`. Symmetry is `λ i → p (~ i)`. These
are not axioms but computation rules.

The Crab holds up one finger: *one floor.* The tower has non-trivial content at
this level. The circle `S¹` demonstrates it: the loop `ℓ` and `ℓ ∙ ℓ` are both
paths `base ≡ base`, but the type `ℓ ≡ ℓ ∙ ℓ` is empty. Their winding numbers
differ. No 2-path connects them.

Achilles: *"...Oh. We'd need a 3-path for that."*
Crab: *"You see where this is going."*

---

### Floor 2 — Homotopies (`Ch6.Homotopies`)

**The second challenge:** two different homotopies between the same pair of paths —
are they the same?

The Mole surfaces through the iron-rimmed hatch in the flagstones, carrying his
amber lantern and his leather ledger. His position: UIP (Uniqueness of Identity
Proofs) — any two inhabitants of any identity type are equal. The Mole declares
"the second floor is empty, in consequence. I have checked."

In Cubical Agda, UIP is not provable. We state it as `UIP A` and show formally
that under `UIPUniversal`, all 2-paths collapse (`MolesWorld`). But we do not
assume it. The type checker confirms: UIP is a hypothesis, not a theorem. If added
as an axiom, it would contradict the circle `S¹` as a HIT.

The Crab's challenge to the Mole: *"Can you prove, from within your type theory —
using only the rules of the theory, with no reference to a model — that
π₁(S¹) = ℤ?"* The Mole's pen does not move.

The Mole closes his ledger with a small, precise click. To the Crab, quietly:
*"Your staircases lead to a different country. But they are well-built staircases."*
He descends through the hatch. The amber is gone.

---

### Floor 3 — The Infinite Regress (`Ch6.InfiniteRegress`)

**The third challenge:** the tower is infinite.

We formalise this with `Ωⁿ : ℕ → Pointed ℓ → Pointed ℓ` — the n-th iterated
loop space, defined by induction on `ℕ`. The type checker verifies termination of
this recursion. The J-rule applies at every level via `J-at-level-n`.

Mu says "Mu" from his position at an upper landing, somewhat further from the rail
than the cylindrical interior should accommodate. The Mole looks at Mu for a moment.
Then closes his ledger.

The Crab names the two exits: the Mole bricked up the staircase with UIP (a floor —
the world below is real and well-lit, but the staircase is blocked). Mu removed the
staircase from the diagram entirely (not a floor — a non-question, a refusal to ask
whether the tower terminates). Neither has visited the upper floors.

*"Different exits, yes. And neither has visited the upper floors."*

---

### Floor 4 — Coherence (`Ch6.Coherence`)

**The fourth challenge:** does path composition cohere?

Path composition is not strictly associative: `(p ∙ q) ∙ r` and `p ∙ (q ∙ r)` are
different paths, connected by the associator — a specific 2-path. For four composable
paths, there are two routes through the Mac Lane pentagon.

The lamp housing is partially visible through the lighthouse's upper glazing: a ring
of five iron stays arranged in a regular pentagon, each connecting adjacent mounting
points. Two routes from any one mounting point to the opposite one. The bracing must
be consistent.

The pentagon coherence is a **3-path** — `pentagon : pathA ≡ pathB` — proved using
`pentagonIdentity` from `BMV.Foundations.GroupoidLaws` (itself a proved theorem,
not a postulate). The proof chain has five steps:
step 1: pathA simplifies to sym(A ∙ B);
step 2: sym(A ∙ B) rewrites to sym(C ∙∙ D ∙∙ E) via pentagonIdentity;
step 3: sym(C ∙∙ D ∙∙ E) collapses to sym(C ∙ D ∙ E);
step 4: sym(C ∙ D ∙ E) distributes to symE ∙ symD ∙ symC;
step 5: this equals pathB by refl.

The lamp has been held in place by this geometric constraint for a hundred years.
The pentagon coherence has held path composition in place since the J-rule was
written down.

*Achilles: "And for five composable paths, there would be a four-dimensional
coherence condition?"*
*Crab: "The Stasheff associahedron K₄."*
*Achilles: "The J-rule."*

---

### Floor 5 — The J-Rule (`Ch6.JRule`)

**The fifth challenge:** why does the tower exist?

At the third landing. A small placard bolted to the wall, the brass dulled to the
colour of old instructions: *"Each keeper trains their successor on the first night
watch."* One sentence. The certification rule, the one from which everything else
follows.

Achilles asks the question he has been holding for two floors: *who told the identity
type to have infinite structure?* Tortoise: *"Nobody. The tower is not told. It
emerges."*

From J and refl alone, we derive:
- `concat-from-J`: path composition
- `sym-from-J`: inverses
- `lUnit-from-J`, `rUnit-from-J`: unit laws
- `lCancel-from-J`, `rCancel-from-J`: inverse laws
- `assoc-from-J`: associativity
- `transport-from-J`: transport along paths
- `cong-from-J`: congruence for functions

In Cubical Agda, `J` computes definitionally on `refl`: `J B b a refl` reduces to
`b` by the operational semantics of the interval-based path type. `JRefl B b` is
proved by `refl` — not by an axiom, but by reduction. This gives the tower
genuine computational content.

*Achilles: "The J-rule is not a rule about the tower — it is the tower. One rule,
one base case, and everything above it is already there. It's like the lighthouse
lamp. The rule is: certify from your predecessor."*

---

### Floor 6 — The Virtuous Regress (`Ch6.VirtuousRegress`)

**The sixth challenge:** virtuous or vicious?

They are on the third landing, looking up. The lamp should have been extinguished by
now. The keeper has not come down. The lamp continues.

The key theorem: the infinite regress is **virtuous**. A vicious regress defers
justification — you can never plant the first step. The identity-type tower is the
opposite: each level is defined in terms of the level below, grounded at `refl`,
and the J-rule reduces every claim to the base case. The regress reveals structure:
the n-th floor carries `πₙ(A)` — genuinely new information, not the same
information repeated.

**Univalence — a THEOREM (not an axiom) in Cubical Agda.**

`univalence : (A ≡ B) ≃ (A ≃ B)` is proved in `BMV.Foundations.Univalence`
from the Glue type constructor and the interval structure. Transporting along `ua e`
applies `e` computationally. This is not a postulate; it is proved.

In contrast:
- In Coq + HoTT: univalence is an axiom with no computational content.
- In Lean 4: imported from Mathlib with no computational content in the Prop setting.

The Homotopy Hypothesis — that ∞-groupoids are homotopy types — is not a hypothesis
in HoTT but the foundation: types ARE homotopy types. The Kan condition (horn filling)
is the `hcomp` primitive, built into every type without any additional axiom.

Tortoise runs her hand along the stone wall of the third landing:
*"Achilles. There is something scratched into the stone here."*

The inscription: *"The reader may notice that this chapter is numbered 6. We offer
no explanation at this time."*

The carving above the window: the number cut there, in the mason's figures of a
century ago: **6**.

*The explanation exists. It is waiting at a higher landing.*

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Paths | A path `p : a ≡ b` is a function `I → A`; `refl = λ i → a` and `sym p = λ i → p (~ i)` are definitional; the identity type applies to path types without any new formation rule | `path_ind` as an axiom with a computation rule; paths are inductive terms; `funext` requires a separate axiom; 2-paths exist but lack interval-based computation | `Eq` in `Prop`; equality is proof-irrelevant; `Cell₂` is a type with at most one inhabitant (refl); the tower collapses at floor 1 ✗ |
| 2 — Homotopies | UIP is NOT provable from the rules; the type checker will not construct a proof; `MolesWorld` must be parameterised by UIP as a hypothesis; UIP would contradict S¹ as a HIT if added | UIP is consistent with Coq's kernel (not provable, not disprovable without HITs); the situation is neutral; HoTT libraries avoid UIP | UIP holds automatically by proof-irrelevance of Prop; 2-paths are always equal; the second floor is always empty; the Mole's axiom is the default ✗ |
| 3 — InfiniteRegress | `Ωⁿ` defined by structural induction on `ℕ`; termination verified; J applies at every level via `J-at-level-n`; `MoleAxiomUniversal` is a hypothesis, not a theorem | The tower exists; J applies at each level; UIP is optional; some coherences need axiom management | `Ωⁿ A a` is well-formed as a type family, but elements at level ≥ 1 live in Prop and are proof-irrelevant; the tower exists but carries no distinguishable inhabitants ✗ |
| 4 — Coherence | The pentagon is a proved 3-path `pentagon : pathA ≡ pathB` using `pentagonIdentity` (itself proved, not postulated); `symDistr`, `doubleCompPath≡compPath`, whiskering operators all required | The pentagon must be proved; available in the HoTT library as a proved theorem; structurally similar proof ✓ | The pentagon is trivially true by proof-irrelevance (Subsingleton.elim); it carries no information; the 3-path is erased ✗ |
| 5 — JRule | `J` computes definitionally on `refl`; `JRefl B b` is proved by `refl`, not by an axiom; all groupoid laws are proved from J + library lemmas; J for 2-paths and 3-paths is definitionally the same function | `J` computes on `refl` via `eq_refl`; functionally equivalent; groupoid laws provable; some definitional equalities differ ✓ | `Eq.rec` is J; computes on `rfl`; all results in Prop collapse; J generates the tower but immediately erases it ✗ |
| 6 — VirtuousRegress | Univalence is a THEOREM proved from Glue types; `hcomp` makes every type a Kan complex without axiom; `isOfHLevel` is a direct recursion on ℕ; π₁(S¹) = ℤ proved internally via encode/decode | Univalence is an AXIOM (no computational content); the Kan condition for HITs requires additional axioms; π₁(S¹) = ℤ requires extra tooling ✗ | Univalence imported from Mathlib; no computational content; the tower collapses at floor 0; the Homotopy Hypothesis is inaccessible ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote: What the Lighthouse Reveals

The keeper has not come down. The lamp is still burning.

Cubical Agda's demands on this chapter reveal something that neither Coq nor Lean 4
can show from within their own theories: the infinite tower of identity types is not
an embarrassment, not a philosophical puzzle to be dissolved by proof-irrelevance,
not a question to be declined with "Mu." It is the geometry of the space, expressed
in the only honest way available.

**The Mole's exit is principled.** Under UIP, the world below the second floor is
real, well-lit, and mathematically serious. Classical mathematics lives there and
flourishes. What it cannot do is prove `π₁(S¹) = ℤ` *from within* its type theory,
without importing the result from an external model. The import is not a failure —
but it is a reaching-outside. The staircase is blocked, not demolished.

**Mu's exit is a different kind of principled.** The question "does the tower
terminate?" is not always a productive question to ask. For a contractible space, the
tower is trivial from the start. For S¹, it terminates at level 1. For S², level 2
is non-trivial, level 3 is non-trivial (π₃(S²) = ℤ, the Hopf fibration). For the
full homotopy theory of spheres, the tower remains interesting at every level. "Mu"
does not say the tower terminates or not — it refuses to treat termination as the
right question. What matters is what the tower *measures*.

**The Crab's observation is the mathematical core:** the regress is virtuous because
each floor carries genuinely new information. The n-th floor is πₙ(A). The floors
are not the same information repeated; they are the space's homotopy dimension,
expressed one level at a time.

**Univalence as a theorem** seals the account. The equivalence `(A ≡ B) ≃ (A ≃ B)`
says that the ∞-groupoid structure on the universe of types *is* the structure of
equivalences between types. The lamp does not have light added to it. The lamp is
what burns.

Cubical Agda demands that you write down the 2-path, then the 3-path, then the
pentagon as a 3-path, then J as the generator of all of it. It will not let you skip
floors. It will not let you assert that two proofs are equal without providing a path
between them. The type checker is, in this sense, a keeper of the staircase: it
certifies each landing before permitting the climb to continue.

The inscription at the sixth landing offers no explanation. The explanation exists.
It is waiting at a higher landing than the one we are currently on. The staircase
continues. The tower stands.

---

*The lamp continues its rotation: fourteen seconds between crossings, the beam
passing the window, the brief warmth and oil-smell, the window ordinary again.
This is not a failure. It is the lamp doing what the lamp does.*

---

*Note: This file is a fresh rewrite (V2) of the chapter+6 Agda companion code,
reflecting the updated chapter and dialogue content. The six challenge files are:
`Ch6/Paths.agda`, `Ch6/Homotopies.agda`, `Ch6/InfiniteRegress.agda`,
`Ch6/Coherence.agda`, `Ch6/JRule.agda`, `Ch6/VirtuousRegress.agda`.*
