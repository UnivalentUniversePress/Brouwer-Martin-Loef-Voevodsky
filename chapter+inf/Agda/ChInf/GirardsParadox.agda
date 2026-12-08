-- ╔══════════════════════════════════════════════════════════════════════════╗
-- ║  WARNING: THIS FILE USES --type-in-type, AN UNSAFE OPTION.              ║
-- ║  It is THE ONLY FILE in the entire BMV book that does so.               ║
-- ║  Its purpose is to DEMONSTRATE INCONSISTENCY, not to prove anything.    ║
-- ║  Nothing proved in this file should be relied upon elsewhere.           ║
-- ╚══════════════════════════════════════════════════════════════════════════╝
{-# OPTIONS --type-in-type #-}
-- NOTE: --safe is deliberately ABSENT from this file.
-- NOTE: --cubical is deliberately ABSENT from this file (nothing here
--       uses paths; the paradox lives in plain dependent type theory).

{-
  Challenge 5: Girard's Paradox — The Collapse (U₄)
  ==================================================
  "Girard showed — in 1972, against Martin-Löf's first system — that
   U : U entails an inhabitant of the empty type: from a universe
   containing itself you can construct a proof of ⊥."
                                   — Crab, The Type of All Types

  This file gives a COMPLETE, postulate-free derivation of ⊥ from
  Set : Set, following

    A. J. C. Hurkens, "A Simplification of Girard's Paradox",
    TLCA 1995, LNCS 902, pp. 266–278.

  Background (see chapter.md, §∞.3–§∞.4):

  * Girard (1972) showed that his System U is inconsistent. System U
    combines System F with higher-order logic, in the way HAω combines
    System T with Heyting arithmetic. It does NOT have U : U; it has two
    impredicative universes, one on top of the other. Hurkens's term
    already typechecks in the weaker system U⁻. So Girard's paradox is
    the STRONGER one: it needs less than U : U.

  * Girard's argument is the type-theoretic BURALI-FORTI paradox (the
    ordinal of all ordinals), not Russell's. Russell's paradox CAN be
    reproduced literally in type theory (Coquand's paradox of trees),
    but that needs the full rule U : U.

  * Hurkens's construction is a variation on Cantor's theorem, but not a
    direct diagonalisation. It builds a "powerful universe" U that
    behaves as if it were as large as its own DOUBLE powerset ℘(℘ U),
    and then runs a compressed Burali-Forti argument inside U.

  Under --type-in-type every ∀ over Set lands back in Set, so the
  impredicativity Hurkens needs is available for free. Every definition
  below is of type Set or lives in Set; that is where the hierarchy
  would object.
-}

module ChInf.GirardsParadox where

-- ──────────────────────────────────────────────────────────────────────────
-- §1.  Impredicative logic inside Set
-- ──────────────────────────────────────────────────────────────────────────

-- Falsity, impredicatively: a proof of ⊥ proves every type.
-- Under the hierarchy this type would live in Set₁, not Set.
⊥ : Set
⊥ = (A : Set) → A

¬_ : Set → Set
¬ A = A → ⊥

-- The "powerset" of A: predicates on A.
℘ : Set → Set
℘ A = A → Set

-- ──────────────────────────────────────────────────────────────────────────
-- §2.  The powerful universe
-- ──────────────────────────────────────────────────────────────────────────

-- U quantifies over ALL of Set; this is the step that needs Set : Set
-- (or, in System U⁻, an impredicative upper universe).
U : Set
U = (X : Set) → (℘ (℘ X) → X) → ℘ (℘ X)

-- τ packs a set of predicates on U into an element of U ...
τ : ℘ (℘ U) → U
τ t = λ X f p → t (λ x → p (f (x X f)))

-- ... and σ unpacks an element of U into a set of predicates on U.
σ : U → ℘ (℘ U)
σ s = s U τ

-- The key property (it holds by computation, no proof needed):
--
--     σ (τ C)  ≡  λ p → C (λ x → p (τ (σ x)))
--
-- So σ ∘ τ is the identity "up to a twist by τ ∘ σ": U behaves as if it
-- were as large as ℘(℘ U). Cantor says no type can be; the rest of the
-- file turns this into a contradiction — not by diagonalising, but by
-- a well-foundedness argument (Burali-Forti).

-- Reading the elements of U as "ordinals":
--   y < x      means   ∀ p. σ x p → p y        (y is below x)
--   p is inductive  means  ∀ x. σ x p → p x
-- An inductive predicate is one that is closed under the order, so it
-- holds of every well-founded element.

-- ──────────────────────────────────────────────────────────────────────────
-- §3.  Ω — the "ordinal of all ordinals"
-- ──────────────────────────────────────────────────────────────────────────

-- Ω collects all inductive predicates.
Ω : U
Ω = τ (λ p → (x : U) → σ x p → p x)

-- Lemma 1 (Ω is well-founded): every inductive predicate holds of Ω.
lem₁ : (p : ℘ U) → ((x : U) → σ x p → p x) → p Ω
lem₁ p ind = ind Ω (λ x → ind (τ (σ x)))

-- D says: τ (σ Ω) is below Ω. Since τ (σ Ω) is Ω up to the twist, D
-- says that Ω lies strictly below itself.
D : Set
D = (p : ℘ U) → σ Ω p → p (τ (σ Ω))

-- ──────────────────────────────────────────────────────────────────────────
-- §4.  The two halves of the contradiction
-- ──────────────────────────────────────────────────────────────────────────

-- Δ: the elements that are NOT below themselves (in the twisted sense).
Δ : ℘ U
Δ y = ¬ ((p : ℘ U) → σ y p → p (τ (σ y)))

-- Lemma 2: Δ is inductive, so by Lemma 1 it holds of Ω:
-- Ω is not below itself.
lem₂ : ¬ D
lem₂ = lem₁ Δ (λ x δ below → below Δ δ (λ p → below (λ y → p (τ (σ y)))))

-- Lemma 3: Ω IS below itself. Apply Lemma 1 to the predicate
-- "p holds after the twist".
lem₃ : D
lem₃ p = lem₁ (λ y → p (τ (σ y)))

-- ──────────────────────────────────────────────────────────────────────────
-- §5.  The collapse
-- ──────────────────────────────────────────────────────────────────────────

-- The ordinal of all ordinals is both below itself and not.
loop : ⊥
loop = lem₂ lem₃

-- Everything follows.
everything-is-provable : (A : Set) → A
everything-is-provable = loop

{-
  Where the hierarchy objects:

  * ⊥ = (A : Set) → A quantifies over Set; in safe Agda it lives in Set₁.
  * U = (X : Set) → (℘ (℘ X) → X) → ℘ (℘ X) likewise lives in Set₁, so
    U cannot be substituted for X in its own definition: σ s = s U τ
    fails to typecheck. That single self-application is where the
    paradox is blocked.

  Two impredicative universes are enough to make σ typecheck (Hurkens's
  system U⁻); one is not. That is why the Calculus of Constructions,
  with a single impredicative Prop at the bottom, is consistent
  (chapter.md, §∞.4, "One Impredicative Universe, and No More").

  Note on evaluation: `loop` is a closed term of type ⊥ in a system
  where ⊥ should be empty. Asking Agda to normalise it does not
  terminate — the paradox is also a looping combinator (cf. Coquand and
  Herbelin, "A-translation and looping combinators in pure type
  systems", JFP 1994). Typechecking is fine; evaluation never ends.
-}
