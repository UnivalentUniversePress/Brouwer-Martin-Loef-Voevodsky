# The Specification Game — Cubical Agda Companion

*Chapter +14: Order from Truncation: Eilenberg-MacLane Spaces*

```agda
{-# OPTIONS --cubical --safe #-}
module SpecificationGame where
```

## Overview

This file is the top-level literate Agda companion to Chapter +14, "Order from
Truncation: Eilenberg-MacLane Spaces." The chapter's dialogue — fourteen rounds,
h-level 14 — unfolds in an amber-lit darkroom where Tortoise pulls prints from
chemical baths, each one slightly flatter than the last, higher homotopy structure
removed by each immersion.

The Cubical Agda companion formalises the four major mathematical stations of
the dialogue:

1. **Truncation** (Rounds 2–4, 10–11): propositional truncation, n-truncation,
   universal properties, Postnikov section maps.
2. **Set Truncation** (Round 5): `∥A∥₂` as a HIT; K(G,0) as a discrete space.
3. **Eilenberg-MacLane Spaces** (Rounds 5–9): K(G,0), K(G,1) = EM₁, K(ℤ,1) = S¹.
4. **Postnikov Towers** (Round 12): the tower `… → ∥A∥_{n+1} → ∥A∥_n → …` and
   its convergence to A.

```agda
import Ch14.Truncation
import Ch14.SetTruncation
import Ch14.EilenbergMacLane
import Ch14.PostnikovTower
```

## The Descent

Previous chapters climbed the h-level tower. Chapter 14 descends. The four
challenge files are arranged from the operation that makes descent possible
(truncation) through its applications (set truncation, Eilenberg-MacLane spaces,
Postnikov towers).

### Challenge Group 1 — Truncation (Rounds 2–4, 10–11)

The dialogue opens with Tortoise sliding a print from the tray. The first print
has full homotopy structure. Tortoise says: "Let us see what the chemical bath
can do." The chemical bath is propositional truncation.

In Cubical Agda, `∥A∥₁` (propositional truncation) is a native HIT:

```agda
-- data ∥_∥₁ (A : Type ℓ) : Type ℓ where
--   ∣_∣₁  : A → ∥ A ∥₁
--   squash₁ : ∀ (x y : ∥ A ∥₁) → x ≡ y
```

The constructor `squash₁` is a genuine cubical path, not an axiom. The interval
`I` witnesses it computationally. This is what the Mole recognises at Round 3:
proof irrelevance, delivered as a computation.

The n-truncation `∥A∥ₙ` generalises this to all levels via the hub-and-spoke
construction. The universal property — every map from A to an n-type factors
uniquely through `∥A∥ₙ` — is a theorem, not an axiom, following from the HIT
eliminator.

See `/home/andorp/Books/HoTT/chapter+14/Agda/Ch14/Truncation.agda` for the
complete formalisation.

### Challenge Group 2 — Set Truncation (Round 5)

When Crab holds up five fingers and calls out "Set-level. K(G,0). A discrete
space," Tortoise pulls a print from the set-truncation bath. The print is flat.
Every pair of points in the same path-component has been identified; no paths
remain above dimension zero.

In Cubical Agda, `∥A∥₂` is:

```agda
-- data ∥_∥₂ (A : Type ℓ) : Type ℓ where
--   ∣_∣₂    : A → ∥ A ∥₂
--   squash₂ : ∀ (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q
```

The `squash₂` constructor is a genuine cubical square — a 2-path, not a
postulate. It forces `∥A∥₂` to be a set. The computation `rec isSet f ∣a∣₂ = f a`
holds definitionally.

The Mole is briefly content at Round 5: sets are his natural habitat. He writes
in his ledger. He does not yet know what comes next.

See `/home/andorp/Books/HoTT/chapter+14/Agda/Ch14/SetTruncation.agda`.

### Challenge Group 3 — Eilenberg-MacLane Spaces (Rounds 5–9)

Round 8. Crab slides a specification under the door: `π₁ = ℤ, πₖ = 0 for k ≠ 1`.
Tortoise pulls the print from the tray. Achilles looks at it.

"That's… round. Is that the circle?"

"Yes."

K(G,1) in Cubical Agda is the HIT `EM₁`:

```agda
-- data EM₁ (G : Group ℓ) : Type ℓ where
--   embase  : EM₁ G
--   emloop  : G.fst → embase ≡ embase
--   emcomp  : (g h : G.fst) → PathP (λ j → embase ≡ emloop h j)
--                                     (emloop g) (emloop (g · h))
--   emsquash : ∀ (x y : EM₁) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s
```

The `emcomp` constructor is a PathP (dependent path in the cubical sense). The
`emsquash` constructor is a 3-path that makes EM₁ a groupoid. All four constructors
are native to Cubical Agda — not axioms, but genuine path constructors for which
the type checker computes.

The theorem K(ℤ,1) = S¹ (Chapter 13's encode-decode result) appears here as a
data point in the Eilenberg-MacLane programme. The circle is the unique connected
groupoid with `π₁ = ℤ`.

See `/home/andorp/Books/HoTT/chapter+14/Agda/Ch14/EilenbergMacLane.agda`.

### Challenge Group 4 — Postnikov Towers (Round 12)

Round 12. Achilles looks up at the print on the darkroom wall — Escher's "Depth,"
rows of fish receding into infinite perspective, each layer below the previous.
He looks back at the developing tray.

The Postnikov tower for A is the sequence (reading right to left, each map
forgets one dimension of structure):

    A --> ... --> ||A||_{n+1} --> ||A||_n --> ... --> ||A||_1 --> ||A||_0

Each section map `∥A∥_{n+1} → ∥A∥_n` exists by the universal property of
n-truncation: since `∥A∥_n` is an n-type (hence also an (n+1)-type), the
canonical map `A → ∥A∥_n` factors through `∥A∥_{n+1}`.

In Cubical Agda:

```agda
-- postnikov-section n = recₙ (isOfHLevelSuc n (isOfHLevelTrunc n)) ∣_∣ₕ
```

The section map is definitionally natural for n ≥ 1: `postnikov-section n ∣a∣ₕ ≡ ∣a∣ₕ`
holds by `refl`, because `recₙ` (the HIT eliminator) computes definitionally on
the point constructor `∣_∣ₕ`. For n = 0, both sides live in a contractible type,
and the path is supplied by `isContr→isProp`.

The tower converges to A: if A is already an n-type, `∥A∥_n ≡ A` by
`truncIdempotent` (which uses univalence as a theorem to convert the equivalence
to a path).

See `/home/andorp/Books/HoTT/chapter+14/Agda/Ch14/PostnikovTower.agda`.

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 2–4, 10–11 — Truncation | Native HIT with genuine path constructors; `squash₁` is a cubical path computed by the interval I; `recₙ` computes definitionally on `∣a∣ₕ`, making `postnikov-section-commutes` hold by `refl` | HIT with a squash constructor; universal property holds; some definitional equalities become propositional (controlled by `path_ind`) | `Trunc` is Prop-valued; the n-truncation tower collapses above h-level 0; `∥A∥ₙ` for n ≥ 2 requires additional axioms or is unavailable ✗ |
| 5 — Set Truncation | Native HIT with `squash₂ : ∀ (x y : ∥A∥₂) (p q : x ≡ y) → p ≡ q` as a genuine cubical square; `rec isSet f ∣a∣₂ = f a` definitionally; `setTruncUniversal` is a theorem | HIT with squash2; univalence used to prove idempotent | Lean's `Quotient` type gives set quotients for setoids; `∥A∥₂` as a HIT with squash₂ path constructor unavailable; discrete types (K(G,0)) work fine ✓ |
| 5–9 — Eilenberg-MacLane | `EM₁` has a 3-path constructor `emsquash` (genuinely native); `emcomp` is a PathP (dependent cubical path); `emloop-comp` is a theorem from `emcomp`, not postulated | `EM₁` available as a HIT; `emcomp` requires explicit path algebra; `emloop-comp` proved rather than postulated ✓ | K(G,1) requires a HIT with a 2-path constructor (`emcomp`); Lean 4 does not support higher-dimensional HITs natively; `emsquash` (3-path) inexpressible; K(G,1) approximable via groupoid quotients ✗ |
| 12 — Postnikov Tower | Section maps defined by universal property of HIT; `postnikov-section-natural` holds by `refl` for n ≥ 1 (definitional computation); `postnikov-stabilises` uses univalence as a theorem via `truncIdempotent` | Section maps exist; same universal property; some naturality is propositional ✓ | Full tower requires n-truncation for all n; unavailable as native HITs in Lean 4; only the base (set truncation) is accessible ✗ |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

## Philosophical Footnote

What does Cubical Agda's insistence on definitional computation reveal about
the structure of HoTT?

The Mole's world — propositional truncation, proof irrelevance, set-level
mathematics — is the `n = -1` slice (in HoTT book convention, `n = 1` in Agda's
HLevel) of a full tower. The Mole is not wrong; he lives in a perfectly valid
mathematical universe. But he does not see that his universe has depth.

Cubical Agda makes the depth visible through computation. The fact that
`postnikov-section-commutes n a = refl` — that the section map definitionally
sends `∣a∣ₕ` to `∣a∣ₕ` — means the information about `a` survives the trip
through `∥A∥_{n+1}` and back down. The point constructor remembers. The hub-and-spoke
construction collapses higher-dimensional spheres but preserves the point data.

This is the precise sense in which "the depth is still there." A is still there
in the homotopy limit of its Postnikov tower. Each print emerging from the chemical
bath is poorer in structure, but the original subject — the full type A — has not
been destroyed. It has been decomposed into its layers.

The `emsquash` constructor of `EM₁` is a 3-path in the type. In Lean 4, this
cannot be said. In Coq + HoTT, it can be said but costs more. In Cubical Agda,
the type checker knows `emsquash` because it is computed by the cubical interval.
The groupoid structure of `EM₁` is not declared; it is derived.

This is what the darkroom is doing. Each immersion does not destroy structure
randomly — it removes it by the precise specification of a HIT constructor.
The prints emerging are not accidents. They are what was asked for.

---

*The final print settles in the tray. Pure black-and-white. Crab's fourteen
fingers through the door slot. The darkroom timer clicks.*
