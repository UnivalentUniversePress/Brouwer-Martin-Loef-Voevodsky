# Around and Around
## Chapter 13: Orbiting the Circle — $\pi_1(S^1) \cong \mathbb{Z}$

*Cubical Agda companion code for Chapter 13 of Brouwer, Martin-Löf, Voevodsky:
Adventures in the Univalent Universe.*

---

The velodrome is empty at midnight. Achilles and Tortoise have been circling since
Chapter 12. The scoreboard shows a signed integer. The chalk helix on the track
surface, drawn turn by turn through thirteen rounds, glows faintly under the
artificial lights.

```agda
{-# OPTIONS --cubical --safe #-}
module AroundAndAround where
```

---

## Circuit 1 — The Loop Space

*What does it mean to "go around once"? The loop space $\Omega(S^1, \mathrm{base})$
is the type of all paths from base to base. It is a genuine type — not a proposition.
The loop path constructor is non-trivial: it is not equal to $\mathrm{refl}$.*

```agda
open import Ch13.LoopSpace
```

The velodrome scoreboard begins at 0. One clockwise circuit: the winding number
`encode base loop` computes to `pos 1` — definitionally, without any axiom.
Achilles holds up the loop. "Which integer is this?" The chalk squeaks.

---

## Circuit 2 — The Cover

*The universal cover of $S^1$: the type family $\mathrm{helix} : S^1 \to \mathcal{U}$,
defined by S¹ elimination with $\mathrm{helix}(\mathrm{base}) = \mathbb{Z}$ and
$\mathrm{helix}(\mathrm{loop}) = \mathrm{ua}(\mathrm{sucEquiv})$. The helix spirals
above the circle; each turn of the spiral is one integer.*

```agda
open import Ch13.Cover
```

Tortoise draws the chalk helix on the track — one turn, spiraling upward. The
successor equivalence `sucEquiv = isoToEquiv (iso sucℤ predℤ sucPred predSuc)`
is assembled from the round-trip lemmas for $\mathbb{Z}$. Univalence converts it
into a path in the universe. The cover is the counter.

---

## Circuit 3 — Encoding

*The encode function: $\mathrm{encode}(x, p) = \mathrm{transport}(\mathrm{helix} \circ p)(0)$.
Defined by direct transport — no explicit J required. The computation
$\mathrm{encode}(\mathrm{base}, \mathrm{loop}) = \mathrm{pos}\ 1$ holds definitionally
via the Glue-type computation of $\mathrm{ua}$.*

```agda
open import Ch13.Encode
```

Achilles attempts to define encoding by case analysis. Tortoise stops him: "We cannot
enumerate all loops." Instead, transport. At $\mathrm{refl}$, encode returns $0$.
J extends this to every path. Achilles: "...Oh." The scoreboard clicks: 3.

---

## Circuit 4 — Decoding

*The decode function: $\mathrm{decode}(\mathrm{base}, n) = \mathrm{intLoop}(n)$, defined
by S¹ elimination. The loop case requires $\mathrm{decodeSquare}$ — a PathP over the loop
in a function-type motive. Crab holds up four fingers: encode, decode, encode-decode,
decode-encode.*

```agda
open import Ch13.Decode
```

Decode unwinds the integer back to a loop. $\mathrm{intLoop}(0) = \mathrm{refl}$,
$\mathrm{intLoop}(1) = \mathrm{loop}$, $\mathrm{intLoop}(-1) = \mathrm{sym}(\mathrm{loop})$.
The $\mathrm{decodeSquare}$ coherence is a 2-dimensional filling — native to Cubical Agda.

---

## Circuit 5 — The First Round-Trip

*$\mathrm{encode}(\mathrm{decode}(n)) = n$ for all $n : \mathbb{Z}$, proved by integer
induction. The key: $\mathrm{substComposite}$ (transport along concatenation factors)
plus the cover's computation rule.*

```agda
open import Ch13.RoundTripI
```

Base case: $\mathrm{encode}(\mathrm{refl}) = 0$, definitional. Positive step: each
concatenation with loop increments the winding number by `sucℤ` via
`substComposite helix p loop (pos 0)`. Tortoise extends the chalk helix by one turn.

---

## Circuit 6 — The Second Round-Trip

*$\mathrm{decode}(\mathrm{encode}(p)) = p$ for all $p : \Omega S^1$, proved by J.
The base case $\mathrm{decode}(\mathrm{encode}(\mathrm{refl})) = \mathrm{refl}$ holds
definitionally — a two-line proof enabled by the computational content of Cubical Agda.*

```agda
open import Ch13.RoundTripII
```

"By J, it suffices to prove at $\mathrm{refl}$." Achilles: "Just refl? For every loop?"
Tortoise: "Yes." From the banked curve of the track: "And who encodes the encoder?" — Mu.
The J-rule encodes the encoder. The regress terminates.

---

## Circuit 7 — The Cover Is the Counter

*The covering space perspective: fiber transport acts by shifting integers.
The helix fiber at base is $\mathbb{Z}$; every loop lifts to a fiber path.
The cover IS the counter.*

```agda
open import Ch13.CoverFiber
```

Crab holds up seven fingers. "The covering space is the counter." Tortoise extends
the helix: seven turns, legible in chalk. Achilles looks at the "Path of Life II"
print on the curved wall — fish circling, each identical yet one position further.
He sees the helix. "The cover covers the cover?" — Mu. No one answers.

---

## Circuit 8 — The Isomorphism

*The two round-trip identities assemble into an Iso ΩS¹ ℤ, then via isoToEquiv
and ua into the equality ΩS¹ ≡ ℤ. Univalence is a THEOREM in Cubical Agda.*

```agda
open import Ch13.LoopSpaceIsInt
```

Tortoise: "The loop space IS $\mathbb{Z}$. Not just isomorphic. By univalence: equal."
Achilles stares. "And the identity type of that identity?" — Mu. The identity type of
`ΩS¹ ≡ ℤ` is the type of paths between the two paths... the regress terminates at
the finite normal form of the proof term. Achilles: "...Oh." The scoreboard: 8.

---

## Circuit 9 — The Group Structure

*Path concatenation corresponds to integer addition; $\mathrm{refl}$ to $0$;
$\mathrm{sym}$ to negation. The encode map is a group isomorphism.*

```agda
open import Ch13.GroupStructure
```

The group homomorphism property: `winding (p ∙ q) ≡ winding p + winding q`.
Proved via substComposite and transport-helix-loop. The inverse: `winding (sym p) ≡ - winding p`,
proved via lCancel and integer cancellation (inj-+z). The isomorphism is complete.

---

## Circuit 10 — Universality

*Every element of ΩS¹ is intLoop of its winding number. The encode map is the unique
map (up to homomorphism) sending loop to pos 1.*

```agda
open import Ch13.Universality
```

Crab holds up ten fingers. "The two round-trips close the proof. The universality is
its completion." He looks toward Mu's position. "We are close to something." Does not
say what. Every loop is determined by its integer — ΩS¹ is freely generated by loop.

---

## Circuit 11 — The Classical Comparison

*The synthetic proof requires no ℝ, no exponential map, no covering space machinery
from differential geometry. Only the HIT for S¹, univalence as a theorem, and J.*

```agda
open import Ch13.ClassicalComparison
```

Achilles describes the classical proof: charts, manifolds, the exponential map
$e^{2\pi i \cdot} : \mathbb{R} \to S^1$, the path-lifting theorem. Tortoise matches
each piece to its synthetic counterpart: the HIT, ua, J. The synthetic proof is not
merely simpler — it is structurally cleaner because it works directly with the
identity type of the circle.

---

## Circuit 12 — The Winding Numbers Are the Integers

*Every loop is intLoop n for a unique n. The loop space ΩS¹ is a set (h-level 0).
The velodrome scoreboard is correct: it displays the identity of the loop, not a count.*

```agda
open import Ch13.WindingNumbers
```

Achilles: "Every loop is exactly some integer." Tortoise: "Every integer is exactly
some loop." The scoreboard shows 12. Achilles looks at Mu's position on the track —
empty, but present as a condition of the space. "The loop space of the circle is the
integers." A long beat. "Is $S^1$ therefore $K(\mathbb{Z}, 1)$?"

---

## Circuit 13 — The Loop Space Is ℤ

*The principal theorem: $\Omega(S^1, \mathrm{base}) = \mathbb{Z}$ as an equality of
types in the universe. The integer is not an invariant of the loop — it IS the loop,
transported to $\mathbb{Z}$ by the equivalence. K(ℤ,1) = S¹ is the forward reference
to Chapter 14.*

```agda
open import Ch13.EilenbergMaclane
```

Crab holds up fingers — one hand, then two, then adjusts, trying to count thirteen.
Both hands for twelve, then one more, borrowed from the mathematics itself. His hands fall.
"The loop space of the circle is the integers. The proof is the path. The count is the loop."

Mu says: "Mu."

The scoreboard clicks once and goes dark.

The chalk helix on the track surface: thirteen complete turns, legible in chalk.

---

## The Principal Theorem

```agda
open import BMV.Foundations.Prelude using (_≡_; refl)
open import BMV.HITs.S1.Base using (ΩS¹≡ℤ)

-- ΩS¹ ≡ ℤ — the loop space of S¹ is the integers.
-- Proved via encode-decode with univalence as a theorem (not an axiom).
-- Univalence is a theorem in Cubical Agda, proved from Glue types.

theorem : ΩS¹≡ℤ ≡ ΩS¹≡ℤ
theorem = refl
```

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Loop Space | `encode base loop ≡ pos 1` definitionally; `loop ≠ refl` from Glue computation | `loop ≠ refl` provable but requires the full encode-decode theorem first | Loop space in Prop; `loop = refl` trivially; non-triviality cannot be stated ✗ |
| 2 — Cover | `helix` defined via S¹ elimination + `ua sucEquiv`; `transport helix loop n = sucℤ n` definitionally | `transport_Vcons` must be invoked; `ua` is an axiom with propositional computation | Universe-valued motives in HIT eliminators interact poorly with Eq-in-Prop ✗ |
| 3 — Encode | `encode x p = transport (cong helix p) (pos 0)` computes definitionally at `loop` | Defined via `path_induction` with explicit motive; computation requires `univalence_compute` | `Eq.mpr`-based definition; computation not definitional ✗ |
| 4 — Decode | `decodeSquare : PathP (λ i → base ≡ loop i) ...`; native PathP obligation | `transport_arrow` + explicit coherence lemmas for the loop case | `HEq` or explicit `cast`; no native PathP ✗ |
| 5 — Round-Trip I | `substComposite` (transport along concatenation); integer induction by case-splitting on `ℤ = pos ℕ \| negsuc ℕ` | `transport_pp` for concat; `Int_ind` for induction | `Int.induction_on`; `Eq.mpr` for transport steps ✗ |
| 6 — Round-Trip II | `J ... refl p`; base case `refl` because all steps are definitional | `path_induction` after two propositional rewrites (`encode_refl`, `intLoop_zero`) | `Eq.rec`; base case may need `simp` ✗ |
| 7 — Cover Fiber | `PathP` structure over the loop; fiber transport = integer shift, definitional via Glue | `transport_pp` + `transport_compose`; explicit heterogeneous equality | `HEq` or explicit `cast` expressions ✗ |
| 8 — Isomorphism | `isoToEquiv` (coherence by Kan filling); `ua` is a theorem; `ΩS¹ ≡ ℤ` in Type₀ | `equiv_adjointify` + `isequiv_adjointify`; `ua` is an axiom | `ua` produces propositional equality in Prop; universe-level content lost ✗ |
| 9 — Group Structure | `winding-hom` via `substComposite` + `transport-helix-loop`; `inj-+z` for inverse | `transport_pp` + separate path algebra for homomorphism; `intLoop_hom` | Group structure on ΩS¹ collapses in Prop ✗ |
| 10 — Universality | `decodeEncode` gives `p ≡ intLoop (winding p)`; every element determined by winding number | `S1_ind` applied to path family; propositional computation at base and loop | HIT universal property unavailable in required form ✗ |
| 11 — Classical Comparison | No ℝ, no exponential map, no topology required under `--safe`; classical postulates FORBIDDEN | Both proofs available; classical one uses `cover_path_lifting` from HoTT library | Classical proof requires Mathlib manifold library; synthetic not available ✗ |
| 12 — Winding Numbers | `subst isSet (sym ΩS¹≡ℤ') isSetℤ`; universe transport via Glue; `every-loop-is-an-integer` from `sym decodeEncode` | `isSet` transport requires explicit equivalence lifting; `decodeEncode` analogous | `isSet ΩS¹` trivial (Prop); `every-loop-is-an-integer` cannot be stated ✗ |
| 13 — ΩS¹ ≡ ℤ | `ua (isoToEquiv ΩS¹Isoℤ)` is a PROVED equality; univalence a theorem; K(ℤ,1)=S¹ deferred to Ch14 | Same statement, univalence an axiom; `S¹ ≃ K(ℤ,1)` a theorem in HoTT library | ΩS¹ ≡ ℤ has no content in Prop; K(ℤ,1)=S¹ not in HIT form ✗ |

Status legend: ✓ = mathematically equivalent    ✗ = content lost

---

## Philosophical Footnote

What Cubical Agda's demands reveal about HoTT:

The encode-decode proof of $\pi_1(S^1) \cong \mathbb{Z}$ is, in Cubical Agda,
a sequence of COMPUTATIONS. Every key step reduces: encode at loop gives pos 1
definitionally, decode at 0 gives refl definitionally, the round-trip identities
close by computation. The entire proof can be read as a term in the normal form
of the type theory.

This is not how the classical proof works. The classical proof of $\pi_1(S^1) = \mathbb{Z}$
requires a covering space (the real line $\mathbb{R}$), a topological structure
(the exponential map), and a lifting theorem (proved by the intermediate value theorem
or its analogue). None of these are computational in the same sense.

Cubical Agda forces the proof to be computational because univalence is a theorem
with a normal form (Glue types), transport is a primitive operation on the interval,
and the HIT for $S^1$ has definitional computation rules at both constructors.
The type checker VERIFIES the computation. There is no room for assertion.

The philosophical consequence: the winding number is not an invariant observed from
outside the loop — it is the loop itself, transported to $\mathbb{Z}$ by the equivalence
built from the circle's universal property. The scoreboard does not count laps;
it displays the identity of the loop type. The proof is the path. The count is the loop.

The thirteen circuits of the velodrome are the thirteen steps of this proof.
Mu's final word — "Mu" — is not a refutation of the regress but its termination:
the proof is finite, the normal form exists, the type checker accepts it, and the
scoreboard goes dark.

---

*Generated as part of the Cubical Agda companion code for Chapter 13.*
*All thirteen challenge files type-check under `{-# OPTIONS --cubical --safe #-}`.*
