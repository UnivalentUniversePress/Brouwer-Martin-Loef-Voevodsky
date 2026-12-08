{-# OPTIONS --cubical --safe #-}

{-
  Challenge 12: Postnikov Towers
  ================================
  "Here is the Postnikov tower. Each print knows less than the one before it."
  — Tortoise, The Specification Game

  This file demands: the tower of truncation maps
    A → ‖A‖_{n+1} → ‖A‖_n → ... → ‖A‖_1 → ‖A‖_0
  as a sequence of canonical maps, each defined via the universal property
  of n-truncation. In Cubical Agda, these maps are definitionally natural —
  they commute with the truncation maps on points by refl (for n ≥ 1) or
  by contractibility (for n = 0), requiring the computational content of
  the HIT eliminators.

  The Postnikov tower is the sequence of best n-type approximations of A.
  It captures the homotopy type of A level by level.
-}

module Ch14.PostnikovTower where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr; isGroupoid
        ; isContr→isProp
        ; funExt; _,_; Σ-syntax; fst; snd)
open import BMV.Foundations.HLevels
  using (isOfHLevel; isOfHLevelSuc; isOfHLevelΠ; isOfHLevelPath'; isOfHLevelPlus)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc; _+_)

-- n-truncation
open import BMV.HITs.Truncation.Base
  using (hLevelTrunc; ∥_∥_; ∣_∣ₕ)
open import BMV.HITs.Truncation.Properties
  using (isOfHLevelTrunc; truncIdempotent)
  renaming (rec to recₙ; elim to elimₙ; map to mapₙ)

private
  variable
    ℓ : Level
    A : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1  The Postnikov section maps (Round 12)
-- ──────────────────────────────────────────────────────────────────

-- The Postnikov tower for A is the sequence:
--   A → ... → ‖A‖_{n+1} → ‖A‖_n → ... → ‖A‖_1 → ‖A‖_0
--
-- The section maps τ_{n+1} → τ_n are defined via the universal
-- property of ‖A‖_n: since ‖A‖_n is an n-type (and hence an (n+1)-type),
-- the truncation map A → ‖A‖_n factors through ‖A‖_{n+1}.
--
-- Tortoise's statement: "Each print knows less than the one before it."
-- Each successive truncation removes one more level of homotopy structure.

-- The section map from level (suc n) down to level n:
postnikov-section : (n : ℕ) → ∥ A ∥ (suc n) → ∥ A ∥ n
postnikov-section n =
  -- ‖A‖_n is an n-type; n-types are also (suc n)-types.
  -- So the truncation map A → ‖A‖_n factors through ‖A‖_{suc n}.
  recₙ (isOfHLevelSuc n (isOfHLevelTrunc n)) ∣_∣ₕ

-- The section commutes with the inclusion maps (definitionally):
postnikov-section-natural : (n : ℕ) (a : A)
  → postnikov-section n (∣ a ∣ₕ) ≡ ∣ a ∣ₕ
postnikov-section-natural n a = refl

-- ──────────────────────────────────────────────────────────────────
-- §2  The Postnikov tower as a record
-- ──────────────────────────────────────────────────────────────────

-- A Postnikov tower for a type A is an ascending sequence of n-types
-- together with maps connecting them to A.
-- In the foundation, this is provided by the n-truncations.

-- A finite truncation tower: the first (N+1) stages of the Postnikov tower.
-- This captures levels 0 through N.
data PostnikovStage (A : Type ℓ) : ℕ → Type ℓ where
  stage0 : ∥ A ∥ 0             → PostnikovStage A 0
  stageS : {n : ℕ}
         → ∥ A ∥ (suc n)
         → PostnikovStage A (suc n)

-- The canonical map from A into stage n:
into-stage : (n : ℕ) (a : A) → PostnikovStage A n
into-stage zero    a = stage0 ∣ a ∣ₕ
into-stage (suc n) a = stageS ∣ a ∣ₕ

-- ──────────────────────────────────────────────────────────────────
-- §3  The tower has the right h-levels
-- ──────────────────────────────────────────────────────────────────

-- Stage n of the Postnikov tower is an n-type:
postnikov-hlevel : (n : ℕ) → isOfHLevel n (∥ A ∥ n)
postnikov-hlevel = isOfHLevelTrunc

-- Stage 0 is a set (h-level 0 = set in HoTT convention = h-level 2 Agda):
-- (The library uses Agda's numbering: isOfHLevel 0 = isContr, 1 = isProp, 2 = isSet)

-- Stage 2 (set truncation in Agda numbering = h-level 0 HoTT) is a set:
postnikov-stage2-isSet : isSet (∥ A ∥ 2)
postnikov-stage2-isSet = isOfHLevelTrunc 2

-- ──────────────────────────────────────────────────────────────────
-- §4  Functoriality of the Postnikov tower
-- ──────────────────────────────────────────────────────────────────

-- A map f : A → B induces maps between corresponding Postnikov stages.
-- This is Tortoise's observation: "A map between spaces induces a map
-- between their truncations."

postnikov-map : (n : ℕ) {B : Type ℓ} → (A → B) → ∥ A ∥ n → ∥ B ∥ n
postnikov-map n = mapₙ

-- The maps commute with the section maps (naturality):
-- For n ≥ 1 (i.e., suc n), rec₊ computes definitionally on ∣a∣ₕ.
-- For n = 0 the truncation is contractible, so the map postnikov-map 0 f
-- does not reduce definitionally; we handle this case via isContr.
postnikov-map-natural : (n : ℕ) {B : Type ℓ} (f : A → B) (a : A)
  → postnikov-map n f ∣ a ∣ₕ ≡ ∣ f a ∣ₕ
postnikov-map-natural zero    {B = B} f a =
  -- At n = 0, ∥B∥₀ is contractible; any two elements are equal.
  isContr→isProp (isOfHLevelTrunc {A = B} 0)
                 (postnikov-map 0 f ∣ a ∣ₕ) (∣ f a ∣ₕ)
postnikov-map-natural (suc n) f a = refl

-- The Postnikov maps commute with the section maps:
-- postnikov-section n ∘ postnikov-map (suc n) f
-- = postnikov-map n f ∘ postnikov-section n
-- (This is the naturality square for the section maps.)
postnikov-section-square : (n : ℕ) {B : Type ℓ} (f : A → B) (x : ∥ A ∥ (suc n))
  → postnikov-section n (postnikov-map (suc n) f x)
  ≡ postnikov-map n f (postnikov-section n x)
postnikov-section-square zero    {B = B} f x =
  -- At n = 0, ∥B∥₀ is contractible; both sides equal the center.
  isContr→isProp (isOfHLevelTrunc {A = B} 0)
                 (postnikov-section 0 (postnikov-map 1 f x))
                 (postnikov-map 0 f (postnikov-section 0 x))
postnikov-section-square (suc n) {B = B} f x =
  -- The codomain is a path in ∥B∥_{suc n}; use dependent elim with motive.
  -- Both sides reduce to ∣ f a ∣ₕ on generator ∣a∣ₕ (definitionally).
  elimₙ {B = λ y →
            postnikov-section (suc n) (postnikov-map (suc (suc n)) f y)
            ≡ postnikov-map (suc n) f (postnikov-section (suc n) y)}
        (λ y → isOfHLevelPlus 2
                 (isOfHLevelPath' n (isOfHLevelTrunc {A = B} (suc n))
                   (postnikov-section (suc n) (postnikov-map (suc (suc n)) f y))
                   (postnikov-map (suc n) f (postnikov-section (suc n) y))))
        (λ a → refl) x

-- ──────────────────────────────────────────────────────────────────
-- §5  The tower converges to A (sketch)
-- ──────────────────────────────────────────────────────────────────

-- The philosophical statement: A is the "homotopy limit" of its
-- Postnikov tower. Every path in A between any two points is captured
-- at some finite level of the tower.
--
-- Formally: a path p : a ≡ b in A is a path ∣a∣ₕ ≡ ∣b∣ₕ in ∥A∥_n
-- for n large enough (specifically, for n ≥ the h-level of A).
-- If A has h-level N, then ∥A∥_N ≡ A (by truncIdempotent).
--
-- The Escher connection (Round 12):
-- Achilles looks at "Depth" — rows of fish receding into perspective —
-- and sees the Postnikov tower: each layer below the previous,
-- structure receding into depth. The fish don't disappear; they just
-- become harder to see. The depth is still there.
--
-- In type theory: A is still there in the limit.

-- If A is already an n-type, the Postnikov tower stabilises at level n:
-- ‖A‖_n ≡ A (by truncIdempotent)

postnikov-stabilises : (n : ℕ) → isOfHLevel n A → ∥ A ∥ n ≡ A
postnikov-stabilises = truncIdempotent

-- ──────────────────────────────────────────────────────────────────
-- §6  The Postnikov tower as a specification machine
-- ──────────────────────────────────────────────────────────────────

-- Crab's programme: specify a space A by giving its Postnikov data.
-- Each K(G_n, n) is a "Postnikov piece" — a single non-trivial stage.
-- A general type A is built from its Postnikov pieces by fibrations.
--
-- The Postnikov tower is the dual view to the EM programme:
-- - EM programme: specify homotopy groups, build the type.
-- - Postnikov tower: take a type, decompose it into its homotopy layers.
--
-- Together, these two perspectives give a complete picture of the
-- h-level hierarchy — seen from above (truncation) and from below
-- (iteration of path spaces).

{-
  What Cubical Agda demands here:
  - The section maps postnikov-section n are defined by the universal
    property of ∥A∥_n: we use recₙ (the HIT eliminator for n-truncation).
    The computation postnikov-section-natural holds by refl because
    recₙ is definitionally correct on point constructors ∣a∣ₕ.
  - The naturality square postnikov-section-square also holds because
    recₙ eliminates into an n-type, and both sides of the square agree
    definitionally on the generator ∣a∣ₕ.
  - The tower's convergence to A (postnikov-stabilises) uses univalence
    (as a theorem, via truncIdempotent) to convert the equivalence
    ∥A∥_n ≃ A into a path ∥A∥_n ≡ A.
  - The homotopy-limit statement (A = holim of its Postnikov tower)
    requires the full machinery of ∞-categorical limits, which is
    beyond what we formalise here. We cite the statement as a theorem
    whose proof uses sheaves or the Mayer-Vietoris approach.
  - Contrast with Coq + HoTT library: the Postnikov tower construction
    is available (Postnikov.v), and the key results hold by the same
    arguments. The homotopy limit statement is proved via fibration
    sequences.
  - Contrast with Lean 4 + Mathlib: the Postnikov tower requires
    n-truncation for all n, which is not available as a native HIT.
    The tower cannot be constructed in Lean 4 without additional axioms.
    Classical mathematics (the bottom of the tower, ∥A∥_2 = set) IS
    available, but the full tower is not.
-}
