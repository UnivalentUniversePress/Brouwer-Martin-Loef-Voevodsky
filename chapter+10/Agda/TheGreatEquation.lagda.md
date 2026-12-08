# The Great Equation — Cubical Agda Companion

*A literate Agda narrative for Chapter 10: Equality by Equivalence: The Univalence Axiom*

---

*宵暗や*
*壁も変わりて*
*開くかな*

*Evening darkness —*
*even as the walls have changed*
*the door opens still*

---

This file is the top-level Cubical Agda companion to the dialogue "The Great
Equation." It imports all ten challenge files, narrates their mathematical
progression, and contains the ten-system comparison table.

The ten challenges correspond to the ten rounds of the dialogue — ten perspectives
on the Univalence Axiom, each related to the napkins accumulating on the table in
the renovated café. Each file is self-contained and type-checks independently;
the imports below establish the chain of dependency.

```agda
{-# OPTIONS --cubical --safe #-}

module TheGreatEquation where

-- Challenge 1: The natural map idtoeqv : (A ≡ B) → (A ≃ B)
open import Ch10.Idtoeqv

-- Challenge 2: Transport along equalities — what idtoeqv means computationally
open import Ch10.Transport

-- Challenge 3: The café analogy — two isomorphic record types made equal by ua
open import Ch10.CaféEquivalence

-- Challenge 4: The Univalence Axiom stated formally — a theorem, not a postulate
open import Ch10.UnivalenceAxiom

-- Challenge 5: Function extensionality — a theorem in Cubical Agda
open import Ch10.FunctionExt

-- Challenge 6: Propositional extensionality — a special case of univalence
open import Ch10.PropExt

-- Challenge 7: Isomorphic structures are equal — the Structure Identity Principle
open import Ch10.StructureIdentity

-- Challenge 8: The computation rules for ua (uaβ and uaη) — proved, not posited
open import Ch10.UaComputation

-- Challenge 9: Glue types — the computational primitive behind univalence
open import Ch10.GlueTypes

-- Challenge 10: The Great Equation — synthesis of all ten perspectives
open import Ch10.TheGreatEquation
```

---

## The Ten Documents: A Narrative

### Before the First Challenge — The Café

The café has been renovated. The address is the same. The owner confirmed it this
morning. But inside: different chairs, different wallpaper, new menu board. Whether
it is the same café is the question the evening will answer.

In Cubical Agda, this is the ground state: the type `A ≡ B` and the type `A ≃ B`
both exist. The natural map `idtoeqv : (A ≡ B) → (A ≃ B)` exists. The question is
whether this map has an inverse — whether paths and equivalences are the same thing.

Mu is already in a corner. A corner that is further from the centre of the room
than the renovation should allow.

---

### Document 1 — Idtoeqv (`Ch10.Idtoeqv`)

**The natural map.** The map `idtoeqv : A ≡ B → A ≃ B` is defined as `pathToEquiv`
in the foundation. Given a path `p : A ≡ B` in the universe, transport along
`p` is an equivalence. This is definitionally computable in Cubical Agda.

The Univalence Axiom is the assertion that this map is an equivalence — that it has
an inverse `ua : A ≃ B → A ≡ B`. Challenge 1 sets up the question.

Crab (Round 1): "The map exists. It is natural. Is it an equivalence?"
One napkin. One arrow. Nothing yet on the right side.

---

### Document 2 — Transport (`Ch10.Transport`)

**What equality carries.** Transport along a path `p : A ≡ B` coerces elements of
`A` to elements of `B`. The key computational rule: `transport (ua e) x ≡ equivFun e x`.
This is `uaβ`, proved (not postulated) from the Glue type.

Tortoise (Round 2): "Transport is a path in the universe — draw the fibration."
A napkin with a path over a fibration. Same arrow, now with fibres.

---

### Document 3 — CaféEquivalence (`Ch10.CaféEquivalence`)

**The renovation as a type.** Two record types — `OldCafé` and `NewCafé` — are
defined with the same fields under different names. They are isomorphic via `caféIso`,
giving an equivalence `caféEquiv`, giving a path `caféPath = ua caféEquiv`.

`transport caféPath c ≡ equivFun caféEquiv c` — the transported old café IS the new café.
The transport computation rule makes this concrete.

Tortoise (Round 3): A used napkin from a previous customer. Same floor plan.

---

### Document 4 — UnivalenceAxiom (`Ch10.UnivalenceAxiom`)

**The formal statement.** The Univalence Axiom: `isEquiv(idtoeqv)`. In Cubical Agda,
this is proved as `isEquivPathToEquiv` — a THEOREM, not a postulate.

The full package: `ua`, `uaβ`, `uaη`, `idtoeqv-ua`. All proved. `EquivContr` shows
the universe is locally contractible. `EquivJ` mirrors path induction for equivalences.

Crab (Round 5): five fingers. "The map exists. It is natural. Is it an equivalence?"
The characters see for the first time that the answer is not obvious.

---

### Document 5 — FunctionExt (`Ch10.FunctionExt`)

**Function extensionality falls out.** In Cubical Agda, `funExt` holds definitionally
via the interval: a homotopy `h : ∀ x → f x ≡ g x` is literally `λ i x → h x i`,
a path. No axiom needed. The equivalence `(f ≡ g) ≃ (∀ x → f x ≡ g x)` is proved
as `funext-equiv`.

Achilles (Round 6): "...Oh. That's where function extensionality comes from."
A napkin drifts across the floor from another table.

---

### Document 6 — PropExt (`Ch10.PropExt`)

**Propositional extensionality.** Equivalent mere propositions are equal. This is
`hPropExt` from `BMV.Foundations.Univalence`, proved via `isProp→Iso + isoToEquiv + ua`.
The universe of propositions `hProp` is a set (`isSetHProp`).

Tortoise (Round 7): The Structure Identity Principle via triangles.
Tortoise's napkin now has three lines. She folds it to hide the third.

---

### Document 7 — StructureIdentity (`Ch10.StructureIdentity`)

**Isomorphic structures are equal.** The Structure Identity Principle for pointed
types: `A ≃∙ B → A ≡ B` via `ua∙`. Two presentations of the triangle `(Fin 3, fzero)`
are trivially equal by `SIP-pointed`. The key lemmas show the carrier path via `ua`
and the basepoint transport via `uaβ`.

Tortoise (Round 7): "Location is not a structure."
The napkins on nearby tables are blank.

---

### Document 8 — UaComputation (`Ch10.UaComputation`)

**The computation rules confirm correctness.** `uaβ`, `uaη`, `pathToEquiv-ua`,
`uaCompEquiv`. These are all theorems in Cubical Agda. They confirm that `ua` is
well-behaved: it transports correctly, composes correctly, and reduces on `idEquiv`
to `refl`.

Crab (Round 8): "This is not provable. It must be posited." — in Book HoTT.
"Here, it is proved." The word "posited" hangs, then dissolves.
Achilles counts the napkins: nine. He did not count them being placed there.

---

### Document 9 — GlueTypes (`Ch10.GlueTypes`)

**The computational primitive.** `Glue A f` is the type-theoretic primitive behind
univalence. The path `ua e` is defined as `λ i → Glue B [(i=0 ↦ (A, e)), (i=1 ↦ (B, id))]`.
Transport along this path computes because the Glue type reduces.

`univalenceIsATheorem : isEquiv pathToEquiv` — proved, not postulated.
`ua-unglueEquiv` shows the Glue path carries an equivalence.

Mu (Round 9): "What is the difference between an axiom and a theorem?"
The characters cannot answer. Tortoise sketches a Glue diagram on a different napkin.

---

### Document 10 — TheGreatEquation (`Ch10.TheGreatEquation`)

**The synthesis.** `TheGreatEquation : (A ≡ B) ≃ (A ≃ B)`. All ten consequences
assembled. The ten perspectives on univalence — each proved in a separate file —
collapse into one: `consequence-9 ≡ consequence-10` holds by `refl`.

The ten are one.

Crab (Round 10): produces his napkin. Places it on the table. "The Great Equation."
Achilles says: "So equivalence is equality." Mu says: "Mu."
The café falls silent.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Idtoeqv | `pathToEquiv` is definitionally computable; `isEquivPathToEquiv` is proved | `Axiom univalence : isEquiv idtoeqv` (postulate) | ua not available at universe level |
| 2 — Transport | `uaβ` holds by Glue reduction (definitional) | `uaβ` requires an additional axiom or is unprovable | transport computes via J but no ua |
| 3 — CaféEquivalence | `isoToEquiv + ua` gives a genuine path with `refl` coherences | `isoToEquiv + ua (axiom)` gives path; coherences are propositional | `Equiv.ext` gives extensional equality, not a path |
| 4 — UnivalenceAxiom | THEOREM via Glue; `isEquivPathToEquiv` in scope | AXIOM: `Axiom univalence : ...` | imported from HomotopyTypeTheory; opaque |
| 5 — FunctionExt | THEOREM by interval: `λ i x → h x i`; no axiom needed | AXIOM or derived from univalence axiom | AXIOM `funext`; does not compute |
| 6 — PropExt | THEOREM from `hPropExt = ua ∘ isoToEquiv ∘ isProp→Iso` | AXIOM `propext` or derived from univalence | AXIOM `propext`; applies only in Prop |
| 7 — StructureIdentity | `ua∙` uses `ua` (theorem) + `PathP`; structures are literally equal | SIP via sigma types + ua (axiom); propositional equality | Setoid-based; equality is only "up to isomorphism" |
| 8 — UaComputation | `uaβ`, `uaη`, `uaCompEquiv` all PROVED | `uaβ` must be assumed as a separate axiom | No analog; ua absent |
| 9 — GlueTypes | Glue type is a PRIMITIVE with computation rules; univalence PROVED | No Glue type; univalence posited without reduction | No Glue type |
| 10 — TheGreatEquation | `(A ≡ B) ≃ (A ≃ B)` is a proof term that normalises | Same type but all ua steps are stuck (no reduction) | Unavailable at full universe level |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote: What Cubical Agda's Demands Reveal About HoTT

The ten challenge files reveal a single structural fact about Cubical Agda and the
Univalence Axiom:

**In Cubical Agda, univalence does not need to be an axiom because the type theory
has enough computational structure to prove it.**

The Glue type is the key. It is a primitive — not definable from other primitives —
that packages a partial type with an equivalence to a base type. The reduction rule
for Glue types says: transport along a Glue path computes by applying the underlying
equivalence. This is the `uaβ` computation rule. And from `uaβ`, everything follows.

In Book HoTT, the absence of the Glue type means the transport computation cannot
be derived. The univalence axiom is postulated without a reduction rule. The system
is consistent — Voevodsky showed this — but it does not compute. Proofs using
univalence do not normalise. The proof assistant cannot "run" them.

In Cubical Agda, every proof in these ten files normalises. Transport along `ua e`
reduces to `equivFun e`. The identity path is `refl`. Two extensionally equal
functions are definitionally equal. The café is the same café.

Mu's question — "What is the difference between an axiom and a theorem?" — dissolves
in Cubical Agda not by answering it but by making it moot. There is no difference,
for univalence. The Glue type IS the proof. The proof IS the computation.
The computation IS the path.

The path is the proof.

---

*— End of Chapter 10 companion code —*

*The last line on Crab's napkin, below the Great Equation:*

*"For any n-type A, the loop space Ω(A) is an (n-1)-type."*

*(This is the first sentence of Chapter 11.)*
