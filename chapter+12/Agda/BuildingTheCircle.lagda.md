# Building the Circle — Cubical Agda Companion

*Chapter 12: Ruled by Their Paths: Higher Inductive Types*

```agda
{-# OPTIONS --cubical --safe #-}
module BuildingTheCircle where
```

This file is the top-level literate Agda narrative for Chapter 12.
It imports all ten challenge files (plus `Diaconescu`, a companion to
the chapter's "Existence and Choice" subsection) and narrates the progression from
the interval HIT through the circle, suspension, pushout, CW-complexes,
truncations, the universal property, and the forward reference to
Chapter 13's winding number theorem.

```agda
open import Ch12.Interval
open import Ch12.Circle
open import Ch12.CircleElim
open import Ch12.Suspension
open import Ch12.Pushout
open import Ch12.CWComplex
open import Ch12.PropTrunc
open import Ch12.NTrunc
open import Ch12.UnivProperty
open import Ch12.CircleToZ
open import Ch12.Diaconescu
```

---

## The Sculptor's Principle

A sculptor who specifies rather than carves: she describes the structure
she wants — here a loop, there a 2-cell — and the clay arranges itself.
The circle on the work table has been defined by its basepoint and its
loop. It does not need to be round to be a circle.

This is the principle of **Higher Inductive Types** (HITs). A HIT is a
type specified by its generators, including its *path generators*. The
type is whatever freely satisfies the given rules. No coordinates. No
ambient space. No carving.

---

## Round 1 — The Interval HIT

The interval is the simplest HIT: two point constructors and one path
constructor.

```agda
-- From Ch12.Interval:
-- I-HIT-zero : Interval        (= zero)
-- I-HIT-one  : Interval        (= one)
-- seg        : zero ≡ one      (the path constructor)
-- Interval-contr : isContr Interval
-- funext-from-Interval : ((a : A) → f a ≡ g a) → f ≡ g
```

In Cubical Agda, the built-in interval `I` and the HIT `Interval` are
the same object: paths `a ≡ b` are functions `I → A` with definitional
endpoints. Function extensionality follows directly — the witness
`λ i a → H a i` has definitional content, not axiomatic content.

Crab, arriving with tea: "We are not carving. We are specifying."
He holds up one finger. "One path constructor. That is the interval."

---

## Rounds 2–3 — The Circle HIT

The circle is the next step: one point constructor and one *loop*
constructor.

```agda
-- From Ch12.Circle:
-- S¹-base : S¹                         (= base)
-- S¹-loop : base ≡ base               (= loop)
-- one-basepoint-one-loop : Iso (S¹ → A) (Σ[ x ∈ A ] x ≡ x)
-- S¹-isGroupoid : isGroupoid S¹
```

The wire armature on the work table: a single loop, a marked bead.
It does not need to be round. Crab holds up three fingers: "One basepoint.
One loop. That is all." He does not answer whether it needs to be round.

Achilles: "...Oh." He was trying to enumerate all the points. There is
only one generator, plus a loop back to it. The circle is a specification.

---

## Round 5 — The Eliminator

```agda
-- From Ch12.CircleElim:
-- S¹-elim : (C : S¹ → Type ℓ) → (b : C base)
--           → (l : PathP (λ i → C (loop i)) b b)
--           → (x : S¹) → C x
-- elim-computes-on-base : S¹-elim C b l base ≡ b  (= refl, definitional)
-- elim-computes-on-loop : PathP (λ i → C (loop i)) (S¹-elim C b l base)
--                                                   (S¹-elim C b l base)
```

Tortoise traces the armature with her finger. The elimination rule
requires not just a point `b : C base` but a **dependent path over
the loop**: `l : PathP (λ i → C (loop i)) b b`. The path constructor
`loop` becomes an obligation in the elimination rule.

Mole objects: "That is just a pair." Achilles: "But the pair has to be
compatible. The path part has to be a dependent path *over the loop*,
not just any path." In Cubical Agda, this computation rule is
*definitional*: `λ i → elim C b l (loop i)` reduces to `l`.

---

## Round 6 (first half) — Suspension

```agda
-- From Ch12.Suspension:
-- north south : Susp A
-- merid : (a : A) → north ≡ south
-- Susp-rec : (n s : B) → (A → n ≡ s) → Susp A → B
-- Susp-universal-property : Iso (Susp A → B) (Σ[ n ∈ B ] Σ[ s ∈ B ] (A → n ≡ s))
-- S¹-is-SuspBool : Iso S¹ (Susp Bool)
```

The suspension `Susp A` generalises the circle: north and south poles,
with a meridian `merid a : north ≡ south` for each `a : A`. The sphere
`S¹` is `Susp Bool` (two meridians, looped together). The sphere `S²`
is `Susp S¹`. Every sphere is a HIT.

---

## Rounds 6–7 — Pushout and What the Mole Cannot See

```agda
-- From Ch12.Pushout:
-- inl : B → Pushout f g
-- inr : C → Pushout f g
-- push : (a : A) → inl (f a) ≡ inr (g a)
-- Pushout-rec : ... → (a : A) → hB (f a) ≡ hC (g a) → Pushout f g → D
-- Pushout-elim : ... → ((a : A) → PathP (λ i → P (push a i)) ...) → ...
-- Pushout-sym : Pushout f g ≃ Pushout g f
```

Crab holds up six fingers: "General position. Every CW-complex is a HIT."

The pushout `Pushout f g` glues `B` and `C` along `A` via `f` and `g`.
The path constructor `push a : inl (f a) ≡ inr (g a)` is the gluing.
To eliminate from the pushout into a type family `P`, one must provide
a `PathP` over `push a` for each `a : A` — a genuinely 2-dimensional
obligation.

Mole, closing his ledger: "Your loops have no material. But they hold."
He descends through the flagstones. His lantern glow fades below.

The Mole's set-theoretic pushout (the amalgamated sum in classical set
theory) is proof-irrelevant: any two witnesses that `f a = g a` give the
same element of the quotient. In HoTT, `push a` is a proof-relevant path,
and different witnesses give genuinely different maps out of the pushout.
This is what the Mole cannot see.

---

## Round 8 — CW-Complexes, Synthetically

```agda
-- From Ch12.CWComplex:
-- Torus : Type₀    (from BMV.HITs.Torus.Base)
--   point : Torus
--   line1 line2 : point ≡ point
--   square : PathP (λ i → line1 i ≡ line1 i) line2 line2   (2-path constructor)
-- Tetrahedron : Type₀    (locally defined)
--   v₀ v₁ v₂ v₃ : Tetrahedron      (4 point constructors)
--   e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : ...  (6 path constructors)
-- v₁-reaches-v₀ v₂-reaches-v₀ v₃-reaches-v₀ : connectivity
```

Any CW-complex is a HIT. Zero-cells are point constructors. Attaching
maps are path constructors. Two-cells are 2-path constructors — elements
of `PathP` types over the boundary loops, living in `I → I → A`.

The Torus has a genuine 2-path constructor `square`: a `PathP` over the
square boundary, showing that `line1 ∙ line2 ≡ line2 ∙ line1` in the
appropriate dependent sense. This is the 2-dimensional commutativity,
not a propositional rewrite.

The icosahedron (12 vertices, 30 edges, 20 faces) is also a HIT —
and the chapter itself, with its twelve sections and twelve connecting
paths, is homotopy equivalent to the icosahedron.

---

## Round 9 — The Truncation HIT

```agda
-- From Ch12.PropTrunc:
-- ∥_∥₁ : Type → Type    (propositional truncation)
-- ∣_∣₁ : A → ∥ A ∥₁    (inclusion)
-- squash₁ : (x y : ∥ A ∥₁) → x ≡ y    (path constructor forcing isProp)
-- PropTrunc-isProp : isProp (∥ A ∥₁)
-- PropTrunc-rec : isProp B → (A → B) → ∥ A ∥₁ → B
-- Moles-world-is-trunc : isProp A → ∥ A ∥₁ ≃ A
```

Crab holds up nine fingers: "The Mole's floor. Reached from above."

The propositional truncation `∥ A ∥₁` is a HIT whose path constructor
`squash₁` forces all elements to be equal. This is how HoTT *constructs*
the Mole's proof-irrelevant world from within the proof-relevant universe.
The Mole's floor is not eliminated — it is recovered as the special case
of a HIT whose path constructor identifies everything.

### Interlude — Existence and Choice

```agda
-- From Ch12.Diaconescu:
-- ∃ A P = ∥ Σ A P ∥₁                          (the Mole's existential)
-- acΣ : (∀ a → Σ (B a) (R a)) → Σ[ g ] ∀ a → R a (g a)   (a theorem)
-- AC ℓ ℓ' ℓ''                                 (the axiom, for sets; a statement)
-- diaconescu : AC ℓ ℓ-zero ℓ → (P : Type ℓ) → isProp P → Dec P
```

The two choice principles differ by one truncation. `acΣ` is a
one-line rearrangement of data; `AC` must open every sack at once, and
Diaconescu's theorem shows the price: quotient `Bool` by
`x ∼ y := ∥ (x ≡ y) ⊎ P ∥₁`, choose a section of `[_]`, and compare
its values at `[ true ]` and `[ false ]` — equality on `Bool` is
decidable, so `P` is too. The set quotient used here is itself a HIT,
and the proof needs its effectiveness (`[ a ] ≡ [ b ] → a ∼ b`).

---

## Round 10 — Higher Truncations

```agda
-- From Ch12.NTrunc:
-- ∥_∥_ : Type → ℕ → Type    (n-truncation)
-- ∥_∥₂ : Type → Type        (set truncation)
-- squash₂ : (x y : ∥ A ∥₂) (p q : x ≡ y) → p ≡ q   (2-path constructor)
-- isSet-SetTrunc : isSet (∥ A ∥₂)
-- trunc-hierarchy : (n : ℕ) → isOfHLevel n (∥ A ∥ n)
-- SetTrunc-universal-property : isSet B → (A → B) → ∥ A ∥₂ → B
-- n-trunc-idempotent : (n : ℕ) → isOfHLevel n A → ∥ A ∥ n ≡ A
```

The n-truncation generalises: `∥ A ∥ n` kills all homotopy above
dimension n. The set truncation `∥ A ∥₂` uses a 2-path constructor
`squash₂` that forces all parallel paths to be equal.

The armature on the work table is now the complete icosahedron.
Achilles: "This chapter is the icosahedron."
Tortoise: "The chapter is a HIT."
Achilles: "Is the book a HIT?" Tortoise does not answer immediately.

---

## Round 11 — The Universal Property Is a Path

```agda
-- From Ch12.UnivProperty:
-- FunSpaceS¹-Equiv : (S¹ → A) ≃ (Σ[ x ∈ A ] x ≡ x)
-- univ-prop-is-a-path : (S¹ → A) ≡ (Σ[ x ∈ A ] x ≡ x)
-- the-type-IS-its-univ-prop : (S¹ → S¹) ≡ (Σ[ x ∈ S¹ ] x ≡ x)
```

By univalence — a *theorem* in Cubical Agda, not an axiom — the
equivalence `(S¹ → A) ≃ (Σ[ x ∈ A ] x ≡ x)` is an *equality* of types.
The `ua` function converts equivalences to paths with definitional
computational content: transporting along `ua e` is the same as
applying `e`.

Crab, not holding up fingers: "Equivalence?"
Tortoise: "By univalence —"
Crab: "Equality." He settles back. "The type is ruled by its paths.
The proof is the path."

---

## Round 12 — The Circle's Map to ℤ

```agda
-- From Ch12.CircleToZ:
-- ΩS¹ : Type₀                        (= base ≡ base)
-- winding-number : ΩS¹ → ℤ
-- winding-number-is-equiv : ΩS¹ ≃ ℤ  (from ΩS¹Isoℤ + isoToEquiv)
-- winding-number-path : ΩS¹ ≡ ℤ      (from ΩS¹≡ℤ, via univalence)
-- pred-loop-coherence : (n : ℤ) → PathP (λ i → base ≡ loop i)
--                                         (intLoop (predℤ n)) (intLoop n)
```

The armature is complete. The icosahedron is steady on the work table.
The clay dry and pale at the edges.

Crab holds up twelve fingers — both hands — adjusts, tries again, lets
both hands fall slowly. "The type is ruled by its paths. The proof is
the path."

Achilles: "And which integer gives winding number one?"
Tortoise: "That is Chapter Thirteen."

The winding number equivalence `ΩS¹ ≃ ℤ` is stated and proved here
(from the library's encode-decode machinery). The full encode-decode
proof — the Licata-Shulman construction that computes `π₁(S¹) = ℤ` from
the HIT structure of `S¹` — opens Chapter 13.

---

## Comparison Table

| Challenge | Cubical Agda demanded | Coq/HoTT demanded | Lean 4 gave |
|---|---|---|---|
| 1 — Interval | Definitional `funext`: `λ i a → H a i` with no transport noise; `elim` for `Interval` at `Type₀` | `functional_extensionality` as a separate axiom; propositional computation | `funext` as a kernel axiom with opaque proof; no Interval HIT |
| 2–3 — Circle | Native HIT `S¹` with definitional `loop` constructor; `isGroupoidS¹` proved from encode-decode | Axiomatic `base` and `loop` with propositional computation rules | Cannot define `S¹` as a HIT; quotient type workaround loses loop |
| 5 — CircleElim | `PathP (λ i → C (loop i)) b b` as the dependent loop obligation; definitional computation at `loop` | `S1_rect_loop` as propositional rule; explicit rewriting needed | Cannot express dependent `PathP` over a loop constructor natively |
| 4 — Suspension | Family of path constructors `merid : (a : A) → north ≡ south`; `PathP` in the dependent eliminator | Axiomatic `merid` with propositional computation; explicit rewrites at each meridian | Cannot define `Susp` with a path constructor; universal property unavailable |
| 5 — Pushout | `PathP` over `push a` required in dependent elimination; proof-relevant witnesses give distinct maps | Propositional `push` rule; proof-relevance of witnesses requires explicit transport | Quotient type collapses proof-relevance; universal property in full generality lost |
| 6 — CWComplex | 2-path constructor `square : PathP (λ i → line1 i ≡ line1 i) line2 line2`; `I → I → A` natively | Axiomatic 2-cell for Torus; propositional commutativity path | Cannot define Torus as a HIT; 2-path constructors unavailable |
| 7 — PropTrunc | `squash₁` as native path constructor with definitional transport; coherence requires `isProp B` | `squash` as axiom with no computation rule; proof-irrelevance imposed from outside | Lives in `Prop`; `squash₁` invisible; HIT aspect lost to definitional proof-irrelevance |
| 8 — NTrunc | Hub-and-Spoke HITs with higher-dimensional path constructors; 2-path `squash₂` kills homotopy | Similar hub-and-spoke but axiomatic; propositional computation at spokes | Set truncation via `Quotient`; n-truncation at n≥1 unavailable natively |
| 9 — UnivProperty | Univalence as a **theorem** with definitional `uaβ`: `transport (ua e) x` computes to `equivFun e x` | Univalence as axiom; `ua` non-computational; explicit rewrites needed after transport | `propext`+`funext` approximate univalence for propositions; full `ua` with computation unavailable |
| 10 — CircleToZ | `PathP` over `loop` for `decodeSquare`; `ua sucEquiv` in helix definition computes definitionally | Encode-decode with axiomatic HITs and univalence; more propositional rewrites | Cannot state `ΩS¹ ≃ ℤ` natively; `S¹` unavailable; encode-decode requires full HIT infrastructure |

Status legend: ✓ = mathematically equivalent  ✗ = content lost

---

## Philosophical Footnote

What do Cubical Agda's demands reveal about Homotopy Type Theory?

Each challenge in this chapter required Cubical Agda to do something
that other proof assistants could not do — or could only do at the cost
of losing computational content. The pattern is consistent:

**HITs are native.** In Cubical Agda, a HIT is defined by its generators
and path constructors, and the computation rules are *definitional*. This
is not a convenience — it is what makes the mathematics work. When the
Torus's `square` constructor reduces definitionally, transport along it
computes. When `elim` reduces at `loop` definitionally, dependent functions
out of `S¹` compute. The definitional content is load-bearing.

**Univalence is a theorem.** The `ua` function is not postulated but proved
from the cubical structure. Its computation rule `uaβ` — transporting along
`ua e` reduces to applying `e` — is what makes the universal property of
`S¹` computationally transparent. When Crab says "Equality" (not merely
"Equivalence"), he is pointing at this: in Cubical Agda, there is no
distinction between types and their universal properties, because univalence
identifies them with computational content.

**PathP is the native language.** The dependent path type `PathP` is not an
encoding trick — it is the natural type for sections of type families over
paths. Every HIT path constructor generates a `PathP` obligation in the
elimination rule. This 2-dimensional structure is what the Mole cannot see:
proof-irrelevance collapses paths to equations, and equations have no
direction. In Cubical Agda, paths have direction, and `PathP` makes that
direction visible to the type checker.

The sculptor's studio lesson: the type is ruled by its generators, including
its path generators. The type checker enforces this ruling automatically —
you cannot define a section of a type family over a HIT without respecting
every path constructor. This is not a limitation. This is the HIT's promise:
the universal property holds *by construction*, not by axiom.

Tortoise picks up a leftover wire — from the last connection made — and
turns it in her fingers. She does not place it anywhere. It is the path
from this chapter to the next.
