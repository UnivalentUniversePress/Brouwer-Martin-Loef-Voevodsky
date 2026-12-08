# The Mathematician's Dream — Cubical Agda Companion

*Chapter 11: Power of Univalence*

*Part V: Synthesis*

```agda
{-# OPTIONS --cubical --safe #-}
module TheMathematiciansDream where
```

This file is the top-level literate Agda companion to Chapter 11 of
*Brouwer, Martin-Löf, Voevodsky: Adventures in the Univalent Universe*.
It imports all eleven challenge files and narrates their mathematical
progression. Every theorem is proved; no postulates appear; the
`--safe` flag is enforced throughout.

---

## Prologue: The Room, the Dream, the Axiom

The mathematician sleeps. On the ceiling, a faint tessellation. On
the wall, Escher's *Liberation* — birds escaping a grid, each one
defined by the grid it left, each one gone beyond it.

She has the Univalence Axiom. Chapter 10 gave it to her. In Cubical
Agda it is not an axiom at all: it is a theorem, proved from the
primitive Glue type. The question of Chapter 11 is:

**What can you build with an equality of types?**

The answer unfolds in eleven episodes.

---

## Imports

```agda
open import Ch11.Transport
open import Ch11.FunctionExt
open import Ch11.PropExt
open import Ch11.SubtypeEquality
open import Ch11.SIPPointed
open import Ch11.SIPGroups
open import Ch11.InvarianceUnderEquiv
open import Ch11.UAPowerTransport
open import Ch11.UnivalentFoundations
open import Ch11.HoTTBookAxioms
open import Ch11.Liberation
```

---

## Episode 1 — Transport

*File: `Ch11/Transport.agda`*

The simplest consequence of univalence is transport. Given an
equivalence `e : A ≃ B`, the function `ua e : A ≡ B` is a path in
the universe. Transport along this path carries any element of any
type family across the equivalence.

The critical computation rule — `uaβ` in Cubical Agda — states that
`transport (ua e) x ≡ equivFun e x`. This holds propositionally via
`uaβ`, with the underlying Glue reduction making it definitional at
the kernel level. In Cubical Agda, transport is not a declaration but
a computation.

The "keys still fit" lemma: if a property `P` holds of `equivFun e a`,
it holds of `transport (ua e) a`. All keys carry across the equivalence
automatically. You do not check each key separately — you pay once, for
the equivalence.

---

## Episode 2 — Function Extensionality

*File: `Ch11/FunctionExt.agda`*

Two functions that agree on every input are equal. In Cubical Agda,
`funExt` is proved by `λ i → λ x → h x i`. Given a homotopy
`h : ∀ x, f x ≡ g x`, this term is a function `I → (A → B)` sending
`i0` to `f` and `i1` to `g` — a path in the function type. The
interval type `I` with endpoints `i0`, `i1` is the primitive that
makes this work.

Key fact: `funExt` does not require univalence in Cubical Agda. It is
more fundamental. The computation rule `funExt⁻ (funExt h) x ≡ h x`
holds definitionally (proved by `refl`). In Book HoTT, this rule holds
only propositionally.

The two pencils in the dream: two functions that write identically at
every stroke are the same function. Not indistinguishable — the same.

---

## Episode 3 — Propositional Extensionality

*File: `Ch11/PropExt.agda`*

Logically equivalent mere propositions are equal as types. In Cubical
Agda, `propext` is derived from `ua`:

    propext hP hQ f g = ua (propBiimpl→Equiv hP hQ f g)

The `propBiimpl→Equiv` lemma constructs an equivalence from a
biimplication between mere propositions. Applying `ua` gives the path.

In Cubical Agda, `hPropExt` from `BMV.Foundations.Univalence`
packages this directly. `propext` is a theorem derived from `ua`, not
a separate axiom.

The two scraps of paper: two proofs of the same proposition — different
sequences of symbols — are the same proof, as equal elements of the
same proposition type.

---

## Episode 4 — Subtype Equality

*File: `Ch11/SubtypeEquality.agda`*

Two propositional subtypes with pointwise equivalent predicates are
equal. The proof assembles from three pieces:

1. Fiberwise `hPropExt`: for each `a : A`, `P a ≡ Q a`.
2. `funExt`: the pointwise equalities assemble to `P ≡ Q`.
3. `Σ-cong-snd`: lifts `P ≡ Q` to `Σ A P ≡ Σ A Q`.

The archive boxes: "even numbers" and "divisible by two" label the same
subtype. The label is metadata; the predicate is the content; and
pointwise-equivalent propositional predicates give equal subtypes.

---

## Episode 5 — SIP for Pointed Types

*File: `Ch11/SIPPointed.agda`*

The Structure Identity Principle for pointed types: two pointed types
are equal if and only if there is a basepoint-preserving equivalence
between them.

In the foundation: `pointedSIP A B : (A ≃[ PointedEquivStr ] B) ≃ (A ≡ B)`.

The direct construction via `ua∙` — given an equivalence `e` with
`equivFun e (snd A) ≡ snd B` — uses `uaβ` to check that transport
carries the basepoint correctly.

Two cubes with dots: the dot's position determines equality. No name,
no memory location — only: does the equivalence carry the dot?

---

## Episode 6 — SIP for Groups

*File: `Ch11/SIPGroups.agda`*

The Structure Identity Principle for groups: `GroupPath G H` gives
the equivalence `GroupEquiv G H ≃ (G ≡ H)`.

The key observation: group axioms (associativity, unit laws, inverse
laws) are mere propositions. Transport carries them automatically —
there is at most one proof of each axiom for a fixed operation, so
the transported proof equals the target proof.

Two organigrams: same tree of connections, different labels. Under SIP
for groups, they are the same institution.

---

## Episode 7 — Invariance Under Equivalence

*File: `Ch11/InvarianceUnderEquiv.agda`*

For any type-former `F : Type ℓ → Type ℓ'` and any equivalence `e : A ≃ B`,
we get `F A ≃ F B`. The proof: `invariance F e = substEquiv F (ua e)`.

`substEquiv` from `BMV.Foundations.Transport` converts a path
`A ≡ B` to an equivalence `F A ≃ F B`. Combined with `ua`, this gives
invariance for any equivalence.

Any predicate, operation, or structure stated in terms of `A` is
immediately available for any equivalent `B`. Not by individual
reproof — by transport.

---

## Episode 8 — UA Power Transport

*File: `Ch11/UAPowerTransport.agda`*

The master computation rule: `transport (sym (ua e)) x ≡ invEq e x`
(the `~uaβ` rule). For a predicate `P : B → Type ℓ'`, transporting
along `sym (ua e)` back to `A` and evaluating at `a` gives `P (equivFun e a)`.

Both `uaβ` and `~uaβ` are in `BMV.Foundations.Univalence`. The
master rule is the single equation underlying all eleven consequences
of univalence.

---

## Episode 9 — Univalent Foundations

*File: `Ch11/UnivalentFoundations.agda`*

In Cubical Agda, univalence is a THEOREM (not an axiom):

    univalence : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)

Proved via Glue types. The two directions `ua` and `pathToEquiv`
are inverse (propositionally via `uaη` and `pathToEquiv-ua`).

The consistency note: Cubical Agda is consistent relative to ZFC +
inaccessible cardinals, via the model in cubical/simplicial sets.

---

## Episode 10 — The HoTT Book Axioms

*File: `Ch11/HoTTBookAxioms.agda`*

All four axioms of the HoTT Book (Univalent Foundations Program, 2013)
are either theorems or unnecessary in Cubical Agda:

| HoTT Book Axiom | Cubical Agda Status |
|---|---|
| Univalence (Axiom 2.10.3) | THEOREM (Glue types) |
| Function extensionality (Thm 2.9.3) | THEOREM (interval) |
| Propositional extensionality (Cor 3.3.4) | THEOREM (from ua) |
| Propositional resizing (Axiom 3.5) | NOT NEEDED |

Tortoise: "The axioms are theorems." This is the concrete content of
that claim.

---

## Episode 11 — Liberation

*File: `Ch11/Liberation.agda`*

The synthesis. The Liberation Theorem:

```agda
-- The Liberation Theorem is in Ch11.Liberation:
-- LiberationTheorem F e = substEquiv F (ua e)
-- One payment (for the axiom). One mechanism (transport). All consequences.
_ = LiberationTheorem
```

One payment (for the axiom). One mechanism (transport). All consequences.

And from the desk — the sheet with slightly different ink — Tortoise
reads aloud: "A higher inductive type is a type defined by specifying
not only its point-constructors but also its path-constructors — the
paths that must exist between its points."

The ceiling-dreamscape fills in its eleventh region. The grid dissolves.
The mathematician writes the word "loop" — `loop : base ≡ base` — the
first definition of Chapter 12.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Transport | uaβ: transport(ua e, x) ≡ e(x), Glue-definitional | uaβ propositional only; J-based transport; not definitional | No ua for Type; transport trivial (Prop-irrel) |
| 2 — FunctionExt | Interval I; funExt = λ i x → h x i; computation by refl | funext axiom; computation propositional only | funext axiom; Eq in Prop collapses proof content |
| 3 — PropExt | ua ∘ propBiimpl→Equiv; derived theorem | propext axiom (or from univalence axiom) | Trivial (Prop proof-irrelevant); content lost |
| 4 — SubtypeEquality | funExt + hPropExt + Σ-cong-snd; assembled from 3 parts | funExt + propext axioms + Σ-congruence | Definitionally equal subtypes; no path content |
| 5 — SIPPointed | pointedSIP: theorem in BMV.Structures.Pointed | Provable with univalence axiom + extra bookkeeping | Isomorphic pointed types not provably equal |
| 6 — SIPGroups | GroupPath: theorem; group axioms as props carry for free | GroupPath provable; axioms must be shown propositional | Isomorphic groups not equal; no SIP in Lean 4 |
| 7 — InvarianceUnderEquiv | substEquiv F (ua e): universal; covers all F at once | Per-F proofs; no uniform theorem | Per-case; no uniform theorem; data types excluded |
| 8 — UAPowerTransport | uaβ + ~uaβ: both proved; master rule by cong P (uaβ e a) | Propositional only; rewriting required; not definitional | Not available for Type |
| 9 — UnivalentFoundations | univalence: THEOREM via Glue | univalence: AXIOM; consistency via separate model | univalence: unavailable |
| 10 — HoTTBookAxioms | All 4 Book axioms are theorems or unnecessary | All 4 are axioms or derived from axioms | None of the 4 available; different foundation |
| 11 — Liberation | substEquiv F ∘ ua: 2-line proof; HITs native | Requires univalence axiom; HITs via axioms | LiberationTheorem unstatable; HITs unavailable |

Status legend: the mathematical content is equivalent across all three systems,
but the computational status differs. Cubical Agda has all theorems with
definitional computation rules. Coq/HoTT has the mathematics but computation
is propositional only. Lean 4 lacks the univalent foundation entirely.

---

## Philosophical Footnote: What Cubical Agda's Demands Reveal

Every demand that Cubical Agda makes in Chapter 11 is a demand for a witness.

In Book HoTT, the Univalence Axiom is a declaration: "idtoeqv is an
equivalence." The declaration is accepted; the consequences follow; the
computation does not happen. In Cubical Agda, univalence is a proof term —
the Glue type is the explicit construction, and `uaβ` is its reduction rule.
The difference is not philosophical. It is operational: the Cubical Agda
kernel can check the computation; the Book HoTT proof assistant must accept
it on faith.

Function extensionality in Cubical Agda is proved by `λ i → λ x → h x i`.
This term is a computation, not an assertion. The two pencils in the dream
are the same pencil not because we declare them the same, but because the
term that would distinguish them does not normalise to a difference.

The Liberation Theorem — one axiom, all consequences — is precisely the
theorem that Cubical Agda makes visible. In classical set theory, the
Liberation Theorem does not hold: isomorphic structures are not equal, and
the bookkeeping of identity is a permanent tax on mathematical practice. In
Lean 4, some liberation is available at the Prop level but the tower
collapses at height 1. In Coq + HoTT, the liberation is available but the
computation is opaque.

Only in Cubical Agda is the Liberation Theorem evident — proved, computed,
checked, run. The birds are not merely described as free; the grid dissolves
in the normal form.

The mathematician writes "loop," and the dream continues.

---

*End of Chapter 11 Cubical Agda companion.*

*Next: Chapter 12 — Higher Inductive Types. The types that specify their own paths.*
