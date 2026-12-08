# The Spectrum of Sameness — Cubical Agda Companion

*A literate Agda narrative for Chapter 8: The Hierarchy of Homotopy Levels*

---

*階層の*
*映る鏡よ*
*八が八*

*Levels on levels: / a mirror within the glass — / eight counts its own eight*

---

This file is the top-level Cubical Agda companion to the dialogue "The Spectrum
of Sameness." It imports all eight challenge files, narrates their mathematical
progression, and contains the three-system comparison table.

The eight challenges correspond to the eight rounds of the dialogue and the
eight layers of the observatory dome's chalk labels — each challenge climbs
one rung of the h-level hierarchy. By the eighth, the characters find
themselves counting the rungs they have climbed, and then counting the act
of counting.

```agda
{-# OPTIONS --cubical --safe #-}

module TheSpectrumOfSameness where

-- Challenge 1: Contractibility and mere propositions (h-levels -2 and -1)
open import Ch8.ContractibleAndProp

-- Challenge 2: Sets and the Mole's flat types (h-level 0)
open import Ch8.SetsAndFlatTypes

-- Challenge 3: Groupoids and the loop space of S¹ (h-level 1)
open import Ch8.GroupoidsAndLoops

-- Challenge 4: Higher groupoids and the uniform recursive rule (h-levels 2, 3, ...)
open import Ch8.HigherGroupoids

-- Challenge 5: Truncation — the photographic plate that selects a level
open import Ch8.TruncationLevels

-- Challenge 6: The Mole at level zero — proof irrelevance as a module parameter
open import Ch8.MoleAtLevelZero

-- Challenge 7: The self-indexed conversation — univalence as a theorem,
--              the universe is not a set, and h-level predicates are propositions
open import Ch8.TheSelfIndexedConversation

-- Challenge 8: Counting the eight layers — the hierarchy names itself
open import Ch8.CountingEightLayers
```

---

## The Ascent: A Narrative

### Before the Ascent — The Observatory

Late night, verging on the false dawn. An observatory dome. The dome slit is
open, the great telescope pointed — or was pointed — at a fixed star. It now
points at the interior wall, where a small mirror shows a reflection that
contains another mirror. The chalk labels ascend from the floor: −2, −1, 0,
1, 2, ... Near the dome slit, the handwriting is very small.

The number 8 is chalked on the wall at the height of a raised hand. Nobody
remembers writing it.

---

### Challenge 1 — Contractible and Prop (`Ch8.ContractibleAndProp`)

**The quietest types.** The dome's theodolite sits in its brass cradle at the
floor, locked in one position. It is the centre. Every measurement returns to
it.

A contractible type is the theodolite's mathematical analogue: a type with a
distinguished center of contraction, and a path from that center to every
element. The unit type is contractible. The empty type is not.

A mere proposition — h-level −1 — is one step up: any two elements are equal,
but there may be no elements at all. The empty type is a proposition but not
contractible.

**Theorem 8.1** is proved by construction:
`contr-implies-prop-explicit : isContr A → isProp A`
`contr-implies-prop-explicit (c , φ) x y = sym (φ x) ∙ φ y`

The path from x to y is built by composing the inverse of the contraction path
at x with the contraction path at y. No axiom is required — the interval's path
operations suffice.

**Theorem 8.4 preview:** `isPropIsContr` and `isPropIsProp` show that the
h-level predicates are themselves propositions — the gauge is simpler than
the objects it measures.

---

### Challenge 2 — Sets and Flat Types (`Ch8.SetsAndFlatTypes`)

**The chalk census.** Every label on the dome wall appears once. No label
appears twice at the same position. The wall is a set: discrete, flat.

A set (h-level 0) is a type where all parallel paths between any two elements
are equal. The Mole arrives through the observatory floor, carrying his brass
lantern and leather ledger.

**The Mole's Principle (UIP):** `UIP A := (x : A) (p : x ≡ x) → refl ≡ p`

Under universal UIP, every type is a set and the tower above collapses. In
Cubical Agda, this cannot be proved globally — it is a module parameter.
The `MolesWorld` module (in `Ch8.SetsAndFlatTypes`) takes `UIPUniversal`
as an explicit argument and derives `loop-equals-refl : loop ≡ refl` from it.

The type checker confirms: without `UIPUniversal`, the type `loop ≡ refl` has
no closed inhabitant. The Mole's world is consistent — but it requires the
parameter.

---

### Challenge 3 — Groupoids and Loops (`Ch8.GroupoidsAndLoops`)

**The dome's rotation ring.** One full revolution returns to the starting
position, but the count accumulates. The ring accumulates winding — a full
revolution adds one to the count, and the count is an integer.

A groupoid (h-level 1) is a type whose identity types are sets. The circle
S¹ is a groupoid: `isGroupoidS¹ : isGroupoid S¹` — a proved theorem using
the encode-decode method.

The loop space `ΩType A a := (a ≡ a)` is a genuine type with group structure:
- Identity: `refl`
- Multiplication: `_∙_`
- Inverse: `sym`
- Group laws: `loop-lUnit`, `loop-rUnit`, `loop-assoc`, `loop-lCancel`, `loop-rCancel`

All group laws are proved from path induction; in Cubical Agda, `lUnit` and
`rUnit` are definitional (computed from interval endpoint conditions).

---

### Challenge 4 — Higher Groupoids (`Ch8.HigherGroupoids`)

**The chain of mirrors.** In the telescope's line of sight: a reflection of
a reflection of a reflection. Each mirror contains the one before it. The
structure is the same at every depth.

The recursive definition in Cubical Agda:
`isOfHLevel 0 A = isContr A`;
`isOfHLevel 1 A = isProp A`;
`isOfHLevel (suc (suc n)) A = (x y : A) → isOfHLevel (suc n) (x ≡ y)`.

**Theorem 8.2 (Hierarchy inclusion):**
`hierarchy-inclusion : (n : ℕ) → isOfHLevel n A → isOfHLevel (suc n) A`
`hierarchy-inclusion n = isOfHLevelSuc n`

The proof is by structural induction on n. At each step, the proof builds
path-witnessing programs at the next level from those at the current level.
The construction is uniform because the recursive definition is uniform.

The chain of mirrors: for a groupoid, the depth-2 path spaces are propositions
— each reflection contains the level below.

---

### Challenge 5 — Truncation Levels (`Ch8.TruncationLevels`)

**The photographic plate.** A long-exposure image squashes star-trails into
streaks. The moment of each star's passage is gone; what remains is the fact
of passage.

The n-truncation `‖A‖_n` is a higher inductive type with:
- A point constructor: `∣_∣ₕ : A → ‖A‖_n`
- A path constructor that squashes all (n+1)-cells

In Cubical Agda, these HITs are native — the constructors compute.

The hierarchy of truncations, from finest to coarsest:
- `‖A‖₁` (propositional truncation): preserves only "A holds" — the verdict
- `‖A‖₂` (set truncation): equates all paths, retaining only set-structure
- `‖A‖₃` (groupoid truncation): equates all 2-paths
- `‖A‖_n` (general n-truncation): retains exactly h-level-n structure

The recursor has genuine computational content:
`trunc-rec n hB f : ‖A‖_n → B` computes on `∣a∣ₕ` by applying `f a`.

---

### Challenge 6 — The Mole at Level Zero (`Ch8.MoleAtLevelZero`)

**The grating in the dome floor.** From above: a grid of equal squares, a
set of holes. From below: the amber lantern moving away through the dark.

The Mole's world (UIP as a module parameter) forces `loop ≡ refl`. This is
proved as a theorem inside `MolesWorld`, not globally. The type checker
confirms that without the parameter, there is no proof.

The Mole's argument is itself at h-level 0 — it is a proposition:
`UIP-pred-is-prop : (A : Type ℓ) → isProp (UIP A)`

Proof: UIP A is a Π-type; under UIP A itself, the fibres `refl ≡ p` are
propositions (using `isPropΠ2` and `isProp→isSet`).

The Mole closes his ledger. He descends through the observatory floor. The
amber light recedes through the grating.

---

### Challenge 7 — The Self-Indexed Conversation (`Ch8.TheSelfIndexedConversation`)

**The telescope at the centre, pointed inward.** In the mirror: the dome. In
the reflection: another mirror. In that: the dome again, smaller. The chain
continues without visible end.

**Univalence — a THEOREM in Cubical Agda:**
`univalence : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)`

Proved from the Glue type constructor and interval structure. The computation
rule `uaβ e x : transport (ua e) x ≡ equivFun e x` holds definitionally —
no `admit`, no `postulate`.

**The universe is not a set.** Bool has two self-equivalences (identity and
negation). By univalence, `Bool ≡ Bool` has two distinct elements: `refl`
and `ua notEquiv`. The path `ua notEquiv` sends `true` to `false`:
`path-not-computes : transport path-not true ≡ false`

Hence the universe is not a set.

**Theorem 8.4:** `hlevel-pred-is-prop : (n : ℕ) → isProp (isOfHLevel n A)`

The hierarchy classifies types; the classifiers are themselves propositions.

---

### Challenge 8 — Counting Eight Layers (`Ch8.CountingEightLayers`)

**The chalk number on the dome wall.** Crab's finger touches the numeral 8.
In the telescope's mirror-chain, the numeral appears at every depth.

All ten layers are formalised as genuine Agda types:

- Layer 1: `Layer1-type = ℕ → Type ℓ-zero → Type ℓ-zero` (the hierarchy)
- Layer 2: `Layer2-proof : Layer2-count ≡ 8` (8 rounds)
- Layer 3: `Layer3-type = (A : Type ℓ-zero) → UIP A` (Mole's claim)
- Layer 4: `Layer4-is-prop : isProp (isOfHLevel 8 (isOfHLevel 8 Bool))`
- Layer 5: `Layer5-is-prop : isProp (isOfHLevel 9 (isOfHLevel 9 Bool))`
- Layer 6: `Layer6-number : ℕ` (= 8)
- Layer 7: `Layer7-self-index : Layer7-indexing 8 ≡ 8`
- Layer 8: `Layer8-count : ℕ → ℕ` (the reader's counting function)
- Layer 9: `Layer9-element : Layer9-type` (counting as proof-object)
- Layer 10: `Layer10-proof : Layer10-type` (this module, type-checking)

**Layer 10 is the proof that Chapter 8 has ten layers.** When this file
type-checks, that proof is complete.

`Mu.`

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — ContractibleAndProp | `isContr→isProp` constructed by `sym (φ x) ∙ φ y` using interval path operations; `isPropIsContr` proved as a theorem; all without axioms | Same path construction via `path_ind`; structurally equivalent; `isPropIsContr` proved ✓ | `isContr` and `isProp` exist but proofs of `isContr A` are proof-irrelevant by `Prop`; the construction `sym (φ x) ∙ φ y` cannot be inspected ✗ |
| 2 — SetsAndFlatTypes | UIP must be a module parameter; `MolesWorld` is a parameterised module; the type checker refuses a global proof of UIP | Same: UIP is not provable; under a hypothesis the same consequences hold ✓ | UIP holds globally for `Eq` in `Prop`; `MolesWorld` is the default world; no hypothesis needed ✗ |
| 3 — GroupoidsAndLoops | `isGroupoidS¹` is a PROVED theorem (not a postulate) via encode-decode for `π₁(S¹) = ℤ`; group laws proved from `GroupoidLaws` | `isGroupoidS¹` proved in HoTT library via `π₁(S¹) = ℤ`; same structure ✓ | Loop space `base ≡ base` lives in `Prop`; all loops equal `refl`; group structure is trivial; integer winding number cannot be constructed ✗ |
| 4 — HigherGroupoids | `isOfHLevel` defined by structural recursion on ℕ; termination verified; `isOfHLevelSuc` proved by induction; `isOfHLevel (suc (suc n)) A = (x y : A) → isOfHLevel (suc n) (x ≡ y)` unfolds definitionally | Same recursive definition; same hierarchy inclusion; structurally equivalent ✓ | `isOfHLevel` exists but carries no proof-relevant information above level 0; all levels collapse; there is no distinction between a groupoid and a set ✗ |
| 5 — TruncationLevels | `∥_∥₁`, `∥_∥₂`, `∥_∥₃`, `hLevelTrunc` are native HITs with path constructors; elimination computes on `∣_∣ₕ`; `isOfHLevelTrunc` is a proved theorem | `∥_∥₁` and set-truncation available in HoTT Coq; general n-truncation requires HIT extension ✓ (with HITs) | Only propositional truncation (`Prop`) and `Quotient` (set-level) available; general n-truncation not available; the tower of truncations cannot be expressed ✗ |
| 6 — MoleAtLevelZero | `loop ≡ refl` has no closed inhabitant in Cubical Agda; the type checker enforces this; under `MolesWorld`, it follows from the parameter | Same: `loop ≡ refl` not provable without UIP; `MolesWorld` is a hypothesis-parameterised module ✓ | `loop ≡ refl` is trivially true by `Prop`-irrelevance; the Mole's world is the default ✗ |
| 7 — TheSelfIndexedConversation | Univalence is a THEOREM proved from Glue types; `uaβ` computes definitionally; `Bool ≡ Bool` has two distinct elements witnessed by transport; `isPropIsOfHLevel` proved by induction | Univalence is an AXIOM with no computational content; `ua e` does not reduce; `uaβ` requires an additional axiom ✗ | Univalence imported from Mathlib with no computational content; universe-level reflection is inaccessible ✗ |
| 8 — CountingEightLayers | All ten layers are genuine Agda types that type-check; Layer 10 (this module) is itself the proof; `layer4-is-prop-check` is proved by `isPropIsOfHLevel 8` | All ten layers can be expressed; structurally equivalent ✓ | Layers 4–5 collapse (h-level predicates are trivially propositions by proof-irrelevance); counting carries no information ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote: What the Observatory Reveals

The telescope has been turned inward. The dome is reflecting itself.

Cubical Agda's demands on this chapter reveal the structure that was always
implicit in Martin-Löf's rules but that could not be seen until the geometry
was made explicit.

**The Mole's principled exit.** Under UIP, the world below the second floor
is real, well-lit, and mathematically serious. Classical mathematics flourishes
there. What it cannot do is prove `π₁(S¹) = ℤ` from within its own type
theory without importing the result from an external model. The staircase is
blocked, not demolished.

In Cubical Agda, UIP is a module parameter — something you can assume but
cannot derive. The type checker enforces this: `loop ≡ refl` has no closed
term in the global context. Under `MolesWorld`, it follows — but only under
the explicit hypothesis. The parameter makes the boundary visible.

**The telescope turned inward.** Univalence — a theorem, not an axiom — means
that the universe of types is a space of equivalences. Two types are equal
if and only if they are equivalent. The universe's own path type is the type
of equivalences. The universe cannot be a set, because Bool has two distinct
self-equivalences.

The h-level hierarchy classifies this complexity: types at h-level n have
path spaces at h-level n−1, and so on down to the contractible case. The
hierarchy is an invariant of the type, not imposed from outside. And the
hierarchy's own classifiers — the predicates `isOfHLevel n A` — are propositions:
the gauge is simpler than the objects it measures.

**Layer 10 and the self-indexing.** The chapter is numbered 8. The content
is about h-level 8. The form (8 challenges, 10 layers) enacts the content.
Layer 10 — the layer in which this counting is the proof — is this file,
type-checking cleanly. The hierarchy names itself.

**Mu's final word.** The hierarchy does not stop. For each n, the n-sphere
demonstrates that h-level n is genuinely occupied. The tower is infinite.
What the tower measures, at each level, is the homotopy dimension of the space —
a real geometric invariant that Cubical Agda can compute, the type checker
can verify, and no proof-irrelevant system can see.

The number 8 on the dome wall. It was written in the stone before the chalk
went over it. It will still be there when the chalk is wiped.

---

*Note: This file is the Cubical Agda companion for Chapter 8 of Brouwer,
Martin-Löf, Voevodsky: Adventures in the Univalent Universe. The eight
challenge files are:*
*`Ch8/ContractibleAndProp.agda`, `Ch8/SetsAndFlatTypes.agda`,*
*`Ch8/GroupoidsAndLoops.agda`, `Ch8/HigherGroupoids.agda`,*
*`Ch8/TruncationLevels.agda`, `Ch8/MoleAtLevelZero.agda`,*
*`Ch8/TheSelfIndexedConversation.agda`, `Ch8/CountingEightLayers.agda`.*
