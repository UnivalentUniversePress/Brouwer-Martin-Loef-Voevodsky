# The Translator's Paradox — Cubical Agda Companion

*A literate Agda narrative for Chapter 9: Homotopy Equivalence*

---

*春霧や*
*隙間を渡る*
*同じかな*

*Fog in the spring air —*
*something crosses through the slot —*
*is it the same one?*

---

This file is the top-level Cubical Agda companion to the dialogue "The Translator's
Paradox." It imports all nine challenge files, narrates their mathematical
progression, and contains the nine-system comparison table.

The nine challenges correspond to the nine rounds of the dialogue — nine definitions
of homotopy equivalence, each related to the document-passing ritual at the
translation bureau's glass partition. Each file is self-contained and type-checks
independently; the imports below establish the chain of dependency, from the
naive definition through the propositional definitions to the master theorem.

```agda
{-# OPTIONS --cubical --safe #-}

module TheTranslatorSParadox where

-- Challenge 1: The naive definition (quasi-inverse, NOT a prop)
open import Ch9.QuasiInverse

-- Challenge 2: The space of inverses is not contractible
open import Ch9.InverseSpace

-- Challenge 3: Homotopy equivalence — the topological view
open import Ch9.HomotopyEquiv

-- Challenge 4: Half-adjoint equivalence — first propositional definition
open import Ch9.HalfAdjoint

-- Challenge 5: Bi-invertibility — Mole's exit
open import Ch9.BiInvertible

-- Challenge 6: Contractible fibers — Voevodsky's definition
open import Ch9.ContractibleFibers

-- Challenge 7: All six definitions are logically equivalent
open import Ch9.EquivalenceOfDefs

-- Challenge 8: Voevodsky's choice and why univalence works
open import Ch9.VoevodskysDefinition

-- Challenge 9: The master theorem — all nine definitions equivalent
open import Ch9.AllDefinitionsEquiv
```

---

## The Nine Documents: A Narrative

### Before the First Challenge — The Bureau

Before anything is defined, Mu is already in the room. He stands in a corner
that is geometrically further from the partition than the room's dimensions
should allow. He has been on both sides of the partition. He does not say which
side he started on.

In Cubical Agda, this is the ground state: no definitions yet, but the
interval I is already present, i0 and i1 are already the endpoints, and
the path type A ≡ B is already defined as I → Type. Mu is the interval.

---

### Document 1 — Quasi-Inverse (`Ch9.QuasiInverse`)

**The naive definition.** Achilles: "I have f : A → B. I want a function back
and two homotopies. Is that not enough?"

```agda
-- qinv f = Σ (g : B → A), ((g ∘ f ~ id_A) × (f ∘ g ~ id_B))
```

It is not enough. The type qinv(id_{S¹}) has at least two distinct elements —
a fact proved using the Circle HIT and winding numbers. The key insight:
a path between two quasi-inverses would force refl ≡ loop (via PathP component
extraction and fromPathP), contradicting the winding number calculation.

Cubical Agda demands: the Circle is a native HIT (not an axiomatic type);
winding numbers are computed via encode/decode (not postulated); the proof
that refl ≢ loop uses `subst` with a distinguishing predicate.

---

### Document 2 — The Space of Inverses (`Ch9.InverseSpace`)

**Non-contractibility.** The two quasi-inverses qinvId₁ and qinvId₂ are
explicitly separated: no path connects them.

Cubical Agda demands: the same PathP decomposition, applied now to prove
that NO path exists (rather than constructing one). The winding number
argument gives a contradiction from any hypothetical path.

---

### Document 3 — Homotopy Equivalence (`Ch9.HomotopyEquiv`)

**Tortoise's reading.** "Hold both translations up to the partition light.
The text is the same. The paper is different."

The Iso type packages the same data as qinv, but as a record. Both leftInv
and rightInv are explicit function fields — not proof-irrelevant propositions.
Two Iso records can differ in their inverses even when the forward functions agree.

Cubical Agda demands: `isoToPath : Iso A B → A ≡ B` uses Glue types and
computes. Transporting along `isoToPath iso` applies `iso.fun` definitionally.

---

### Document 4 — Half-Adjoint (`Ch9.HalfAdjoint`)

**The Crab holds up four fingers.** "One coherence triangle is exactly what is
needed — neither more nor less — to make the type of equivalences propositional."

The isHAEquiv type adds a single coherence field com : ∀ a → cong f (linv a) ≡ rinv (f a).
This triangle identifies two paths that were free to differ in qinv.
The result: isPropIsHAEquiv (proved in BMV.Foundations.Equiv.Properties).

Cubical Agda demands: the com field is a genuine 2-path (I → I → B); the
isProp proof uses contractibility of homotopy spaces when f is an equivalence.

---

### Document 5 — Bi-Invertibility (`Ch9.BiInvertible`)

**The Mole's exit.** "Two independent verifications of the same fact are still
just one fact. If biinv(f) is a proposition, that is all I need."

The biinv type separates the left and right inverses: they may be DIFFERENT
functions. This freedom is real — but the space of each is contractible once
f is an equivalence, so their product is contractible (hence propositional).

The Mole descends through the customs house floorboards. His lantern glow
moves along the baseboards and is gone before Document 6 opens.

Cubical Agda demands: the proof uses isEquiv→isContrHasSection and
isEquiv→isContrHasRetract (from BMV.Foundations.Equiv.Properties), which
require f to already have an equivalence structure — obtained via the qinv chain.

---

### Document 6 — Contractible Fibers (`Ch9.ContractibleFibers`)

**The translator appears.** She passes the document with a receipt: "every
possible translation of this document lands in the same fiber."

isEquiv f = ∀ b : B, isContr(fib(f, b))

This is Voevodsky's definition. It is:
- A proposition (by isPropΠ + isPropIsContr)
- Equivalent to all prior propositional definitions
- The definition used throughout the foundation

The fiber fib(f, b) = Σ (a : A), f(a) ≡ b is a concrete Σ-type.
Contractibility says: exactly one preimage for each b (up to paths).

---

### Document 7 — All Definitions Equivalent (`Ch9.EquivalenceOfDefs`)

**Achilles's "...Oh."** All six documents arranged on the counter. They all
say the same thing. But they are not the same document.

The chain: qinv → ishae → biinv → isEquiv → ishae (cycle).
Since all three propositional definitions are logically equivalent propositions,
they are EQUAL as types — proved via hPropExt, which uses univalence.

Univalence in this proof is a THEOREM (not an axiom) in Cubical Agda.
The equality ishae≡isEquiv, biinv≡isEquiv are proved, not postulated.

---

### Document 8 — Voevodsky's Choice (`Ch9.VoevodskysDefinition`)

**The old handwritten note.** Predates the bureau. Different notation, same content.

Voevodsky chose the contractible-fibers definition because:
1. It is propositional (necessary for univalence to be well-typed)
2. It has the right computational behaviour with Glue types
3. ua : A ≃ B → A ≡ B satisfies: transport (ua e) x = equivFun e x (proved via uaβ)

**UNIVALENCE IS A THEOREM IN CUBICAL AGDA.**
`univalence : (A ≡ B) ≃ (A ≃ B)` is proved in BMV.Foundations.Univalence
from the Glue type constructor. Not postulated.

---

### Document 9 — The Master Theorem (`Ch9.AllDefinitionsEquiv`)

**Nine documents on the counter.** The Crab taps them into alignment.

The AllEquivalencesEquiv record packages all nine implications between the
definitions. Its inhabitant (allEquivalencesEquiv f) IS the proof that the
definitions are connected — a genuine Agda term, not a metamathematical claim.

The Crab asks: "All nine. What is the equivalence between the nine equivalences?"

The answer is allEquivalencesEquiv itself: a term of type AllEquivalencesEquiv f.
But AllEquivalencesEquiv f is a type — so the question "what are its inhabitants?"
is again a question about equivalence.

**Mu says "Mu."**

The question dissolves. The record IS its own answer.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — QuasiInverse | Native Circle HIT; `fromPathP` to extract transport equations; winding numbers via encode/decode (internal theorem); `subst` with distinguishing predicate to refute refl ≡ loop | Circle as axiomatic HIT; J-based transport; winding numbers via encode/decode (same structure, no interval) ✓ | qinv in Prop; all quasi-inverses equal (proof-irrelevant); theorem vacuously false ✗ |
| 2 — InverseSpace | Same PathP decomposition to prove NON-existence of path; two explicit witnesses with no connecting path; contractibility refuted by disconnection | Same argument with J-based PathP; structurally identical ✓ | Non-contractibility theorem vacuously false; all elements equal in Prop ✗ |
| 3 — HomotopyEquiv | `Iso A B` as a record with four fields; `isoToPath` uses Glue types and computes; two Iso records differ in leftInv (refl vs loopAt) — this is a theorem | `Iso A B` as a record; `isoToPath` requires univalence AXIOM; structurally same but no computation ✓ (modulo axiom) | `Equiv` in Prop; leftInv and rightInv erased; two Iso records with same fun are definitionally equal; the distinction is invisible ✗ |
| 4 — HalfAdjoint | `isHAEquiv.com` is a genuine 2-path (I → I → B); `isPropIsHAEquiv` proved from contractibility of homotopy spaces — itself proved, not postulated | `isHAEquiv.com` is a proof term; `isPropIsHAEquiv` available in HoTT library ✓ | `isHAEquiv` in Prop; com erased; isPropIsHAEquiv trivial by Subsingleton ✗ |
| 5 — BiInvertible | `biinv f = hasSection f × hasRetract f`; `isEquiv→isContrHasSection` and `isEquiv→isContrHasRetract` from Equiv.Properties; `isContr→isProp` to close; chain through qinv→Iso→isoToEquiv | Same argument; hasSection and hasRetract contractible when f is equiv; proof in HoTT library ✓ | biinv in Prop; isPropBiinv trivial; Mole's claim "it's all one fact" is the default ✗ |
| 6 — ContractibleFibers | `isEquiv f = ∀ b, isContr(fiber f b)` is the library definition; `isPropIsEquiv` proved by `isPropΠ + isPropIsContr`; fiber is a Σ-type with a path component | `isEquiv` via contr fibers available; `isPropIsEquiv` in HoTT library ✓ | `Equiv` based on bijection in Prop; contractible fibers not the primary definition; isProp trivial ✗ |
| 7 — EquivalenceOfDefs | `hPropExt : isProp A → isProp B → (A ↔ B) → A ≡ B` proved from univalence THEOREM; `ishae≡isEquiv`, `biinv≡isEquiv` are proved paths | `hPropExt` requires univalence AXIOM; logically same but no computation ✓ (modulo axiom) | All prop-valued types with same truth value are definitionally equal; no path needed; table collapsed ✗ |
| 8 — VoevodskysDefinition | `ua e` computes: `transport (ua e) x ≡ equivFun e x` proved via `uaβ` from Glue reduction; univalence is a THEOREM; `uaIdEquiv : ua (idEquiv A) ≡ refl` holds | `ua e` does not compute definitionally; `uaβ` requires funext + univalence axiom; computation is propositional only ✗ | `Equiv.ext` exists; no computational ua; univalence imported without computational content ✗ |
| 9 — AllDefinitionsEquiv | `AllEquivalencesEquiv` record with 9 fields; all proved; `three-defs-equal` via `hPropExt`; entire chain closes with `equiv→HAEquiv` from Equiv.HalfAdjoint | Same chain of logical equivalences; same record structure; propExt requires axiom ✓ (modulo axiom) | Record trivially inhabited by Subsingleton.elim; nine fields, all refl; no content ✗ |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote: What the Glass Partition Reveals

The glass partition in the translation bureau has a slot. Documents pass through
the slot. The question the chapter asks is: when a document passes left-right-left,
does it return with the same content?

For a quasi-inverse, the answer is: yes, but the return path is not unique. Two
different "return routes" are both correct. The space of return routes is not
contractible. This is the Escher mirror: two creatures emerge from both sides,
each a reflection of the other, each independent, each correct.

For a half-adjoint equivalence, biinv, or isEquiv, the answer is: yes, and the
return path is essentially unique. The space of return routes is contractible
(has a unique element up to homotopy). The mirror creatures are the same creature.

**The distinction is invisible from outside the system.** In classical mathematics
(the Mole's world), a bijection is a bijection: it has an inverse, and the inverse
is unique up to equality (because all proofs are equal). The Mole is right that
biinv(f) is a proposition — but his explanation (proof-irrelevance makes it trivial)
misses what makes it a proposition in the proof-relevant world: the geometric fact
that the space of sections is contractible. His claim is true; his reason is absent.

**Cubical Agda's demands expose the geometry.** The type checker requires you to
construct the contraction — the explicit homotopy from any section to the canonical
section. This is not bookkeeping. It is the substance of the theorem. The proof
that isEquiv is a proposition is a proof that the fiber space has a specific
homotopy-theoretic property (contractibility). Cubical Agda makes you write this
down; other systems let you skip it.

**Univalence as a theorem seals the account.** The fact that (A ≡ B) ≃ (A ≃ B)
computes — that transporting along ua e applies the equivalence function e —
means that the passage from "types are equal" to "types are equivalent" is not
a postulated correspondence but a proved computational fact. The glass partition
between types does not just transmit documents; it is made of the documents
themselves.

The translator has forgotten which language she started in. This is not confusion —
it is the contractible-fibers theorem. Each word in B has a unique preimage in A
(up to the homotopy structure). The "memory" of starting language is precisely
what the equivalence relation collapses. She forgot because there is nothing to
remember: the fiber is contractible.

**Mu's "Mu" is the final proof.** The question "what is the equivalence between
the definitions of equivalence?" is a question about equivalence. The AllEquivalencesEquiv
record is the answer. But the record is an element of a type — so the question
"what are the elements of AllEquivalencesEquiv f?" is again a question about
equivalence, at a higher level. Mu's "Mu" dissolves the question not by answering
it but by pointing to the fixed point: the question is its own answer.

Nine documents. The slot catches the light from both sides.

---

*Note: This file is the top-level literate Agda companion for Chapter 9. The nine
challenge files are `Ch9/QuasiInverse.agda`, `Ch9/InverseSpace.agda`,
`Ch9/HomotopyEquiv.agda`, `Ch9/HalfAdjoint.agda`, `Ch9/BiInvertible.agda`,
`Ch9/ContractibleFibers.agda`, `Ch9/EquivalenceOfDefs.agda`,
`Ch9/VoevodskysDefinition.agda`, `Ch9/AllDefinitionsEquiv.agda`.*
