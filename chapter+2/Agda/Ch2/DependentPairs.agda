{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: Dependent Pairs (Sigma Types)
  ==========================================
  "A vector paired with its length. The length isn't separate. It isn't
   something you look up or derive after the fact. It's part of the value.
   The type is Σ(n:ℕ). Vec(n, A), and this specific pair tells you: there
   exists a length, namely 3, and here is a vector of exactly that length."
                                         — Achilles, The Library of Dependent Books

  This file demands: that the Sigma type be understood as a type of
  dependent pairs where the witness is inseparable from the proof. Cubical
  Agda makes equality of Sigma types path-structured: a path in Σ A B is
  a pair of a path in A and a dependent path in B, witnessed by ΣPathP.
  This reflects the topological total-space structure: a path in the total
  space is a pair of a path in the base and a path in the fiber above it.
-}

module Ch2.DependentPairs where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type; Σ-syntax; _,_; fst; snd; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; cong; transport; subst
        ; funExt; funExt⁻
        ; J; JRefl
        ; isProp; isSet; isContr)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isoToPath; section; retract)
open import BMV.Data.Sigma.Properties
  using (ΣPathP; PathPΣ; Σ-assoc-Iso; ΣPathTransport)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)
open import BMV.Data.Vec.Base
  using (Vec; []; _∷_)
open import BMV.Foundations.HLevels
  using (isSetΣ; isSetΠ)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §2.1  The Sigma type: dependent pairs as witnesses
-- ──────────────────────────────────────────────────────────────────

-- The dialogue's central example: a vector paired with its length.
-- The witness (length) is inseparable from the data (vector).
-- Compare: the Mole's ∃n. Vec(n, A) hides the n; the Σ-type keeps it.

-- The type of length-annotated vectors:
LenVec : (A : Type ℓ) → Type ℓ
LenVec A = Σ[ n ∈ ℕ ] Vec A n

-- A specific example: the pair (3, [a, b, c]).
-- The first component is the witness; the second depends on it.
example-vec : {A : Type ℓ} → (a b c : A) → LenVec A
example-vec a b c = (suc (suc (suc zero)) , a ∷ b ∷ c ∷ [])

-- Two different length-annotated vectors are provably different
-- because their TYPES are different — Vec A 2 ≠ Vec A 3.
-- The Mole's world cannot express this distinction: ∃n collapses all.

-- ──────────────────────────────────────────────────────────────────
-- §2.2  Three readings of the Sigma type
-- ──────────────────────────────────────────────────────────────────

-- Reading 1: Logic — existential statement
-- Σ(x:A). B(x) is "there exists x : A such that B(x) holds."
-- A term (a, b) : Σ(x:A). B(x) is the witness a and the proof b : B(a).

-- Reading 2: Topology — total space of a fibration
-- B : A → Type is a fibration. Σ(x:A). B(x) is its total space:
-- all pairs (base point, fiber point). The projection fst is the bundle map.

-- Reading 3: Computation — dependent record type
-- A pair where the type of the second field depends on the value of the first.
-- The type system enforces consistency: snd p always has type B (fst p).

-- The projections:
proj₁ : {B : A → Type ℓ'} → Σ[ a ∈ A ] B a → A
proj₁ = fst

proj₂ : {B : A → Type ℓ'} → (p : Σ[ a ∈ A ] B a) → B (fst p)
proj₂ = snd
-- Note: the TYPE of proj₂ is itself a dependent function (Π-typed).
-- The projections of Σ are Π-typed: the two type formers are intertwined.

-- ──────────────────────────────────────────────────────────────────
-- §2.3  Equality in Sigma types: paths in the total space
-- ──────────────────────────────────────────────────────────────────

-- The Crab: "You are standing on the 2-path."
-- The bridge is the 2-path. To prove (a, b) ≡ (a', b') in Σ A B, we need:
-- - a path p : a ≡ a' in the base A
-- - a dependent path PathP (λ i → B (p i)) b b' in the fiber above p
-- This is the ΣPathP theorem.

-- ΣPathP: a pair of paths (base + dependent fiber) gives a path in Σ.
-- The type structure of Σ is reflected in the type structure of its paths.

-- Concretely: two length-annotated vectors are equal iff
-- their lengths are equal AND their contents are related by a dependent path.

LenVec-path : {A : Type ℓ}
            → (u v : LenVec A)
            → (p : fst u ≡ fst v)                              -- lengths equal
            → PathP (λ i → Vec A (p i)) (snd u) (snd v)        -- vectors over p
            → u ≡ v
LenVec-path u v p q = ΣPathP (p , q)

-- Conversely, any path in LenVec decomposes into a base path and fiber path:
LenVec-path-decomp : {A : Type ℓ}
                   → (u v : LenVec A)
                   → u ≡ v
                   → Σ[ p ∈ (fst u ≡ fst v) ] PathP (λ i → Vec A (p i)) (snd u) (snd v)
LenVec-path-decomp u v eq = PathPΣ eq

-- ──────────────────────────────────────────────────────────────────
-- §2.4  The total space interpretation: library shelves
-- ──────────────────────────────────────────────────────────────────

-- Tortoise: "Your catalog entry says: somewhere in this library, your
-- vector has a shelf. The Σ-type says: here is your vector, and here
-- is its shelf number."

-- The bundle projection extracts the shelf number:
shelf-number : {A : Type ℓ} → LenVec A → ℕ
shelf-number = fst

-- The fiber above a given shelf n is the type Vec A n.
fiber-above : (A : Type ℓ) → ℕ → Type ℓ
fiber-above A n = Vec A n

-- A "point in the total space" is exactly an element of LenVec:
-- it consists of a shelf number AND a vector on that shelf.
-- The Mole carrying "a length-3 vector" is already carrying the pair (3, v).

-- Tortoise: "The moment you said 'I can see it is length-3,' you had a pair:
-- (3, v). The witness was in your hand."

mole-already-has-sigma : {A : Type ℓ} → (v : Vec A (suc (suc (suc zero)))) → LenVec A
mole-already-has-sigma v = (suc (suc (suc zero)) , v)

-- ──────────────────────────────────────────────────────────────────
-- §2.5  Pi and Sigma are dual: the bridge is the 2-path
-- ──────────────────────────────────────────────────────────────────

-- Crab: "A section of the fibration B → A and a point in the total space
-- Σ(a:A). B(a) correspond, by a canonical equivalence. The correspondence
-- is a second-floor fact. A path between paths. A 2-path."

-- The Σ-Π duality:
-- Sections of B (i.e., elements of Π(x:A). B(x)) are "choice functions":
-- they pick one element from each fiber.
-- Points of the total space (i.e., elements of Σ(x:A). B(x)) are
-- "selected fiber elements": one particular point in one particular fiber.

-- These are DUAL perspectives on the same fibration.
-- The equivalence between them is the bridge of the dialogue.

-- The Σ-Π isomorphism:
-- Σ-Π-Iso : Iso ((a : A) → Σ[ b ∈ B a ] C a b)
--               (Σ[ f ∈ ((a : A) → B a) ] ∀ a → C a (f a))
-- This says: a dependent function landing in Σ-types decomposes
-- into a pair of functions, one for each component. This is the
-- "second-floor" fact: it is a path between two characterizations.

-- We exhibit the simpler Pi/Sigma correspondence:
-- The type of sections of a trivial fibration B : A → Type is
-- equivalent to the dependent function type — but the full duality
-- involves dependent currying, which we established in Challenge 1.

-- ──────────────────────────────────────────────────────────────────
-- §2.6  Sigma preserves h-levels
-- ──────────────────────────────────────────────────────────────────

-- If A is a set and each B a is a set, then Σ A B is a set.
-- This is the Z3 oracle result: σ(set, set) = set.

-- isSetΣ : isSet A → ((x : A) → isSet (B x)) → isSet (Σ A B)
-- (imported from BMV.Foundations.HLevels)

-- The type LenVec A is a set when A is a set.
-- Proof strategy: Vec A n ≃ FinVec A n = (Fin n → A), which is a set
-- when A is a set (by isSetΠ). Then transport the set property along
-- the equivalence FinVec≡Vec.

LenVec-isSet : {A : Type ℓ} → isSet A → isSet (LenVec A)
LenVec-isSet {A = A} isSetA =
  isSetΣ isSetℕ isSetVec
  where
    open import BMV.Data.Nat.Properties using (isSetℕ)
    open import BMV.Data.Vec.Properties using (FinVec≡Vec)
    open import BMV.Data.FinData.Base using (Fin)
    -- FinVec A n = Fin n → A, and isSet (Fin n → A) when isSet A
    isSetFinVec : (n : ℕ) → isSet (Fin n → A)
    isSetFinVec n = isSetΠ (λ _ → isSetA)
    -- Vec A n is a set: transport along FinVec≡Vec
    isSetVec : (n : ℕ) → isSet (Vec A n)
    isSetVec n = subst isSet (FinVec≡Vec n) (isSetFinVec n)

{-
  What Cubical Agda demands here:
  - A path in Σ A B is not just an abstract proof of equality, but a concrete
    PAIR of paths: ΣPathP gives (p : fst u ≡ fst v, q : PathP (B ∘ p) (snd u) (snd v))
    → u ≡ v. This reflects the total-space topology: a path in the total space
    is a path in the base plus a path in the fiber above it.
  - PathP (dependent path types) is native: PathP (λ i → B (p i)) b b' is the
    type of paths over p in the fibration B. This is not an axiom but a primitive,
    available because the interval I gives the geometry for free.
  - The Σ-type's h-level arithmetic is computable: isSetΣ shows that the total
    space of a set-valued fibration over a set is a set. This mirrors the
    topological fact that the total space of a "discrete" fibration is discrete.
  - Contrast with Coq: paths in Σ-types require dependent pair lemmas (e.g.
    path_sigma); the dependent path type PathP has no primitive counterpart —
    one must use transport and heterogeneous equality instead.
  - Contrast with Lean 4: Eq in Prop makes all Σ-type paths collapsible;
    the distinction between (3, v) and (3, w) for v ≠ w survives only as
    a Prop, not as structure. The total space loses its geometry.
-}
