{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Dependent Functions (Pi Types)
  ============================================
  "The function is not satisfying the universal statement. The function *is*
   the universal statement — made into something you can run.
   Π(n:ℕ). P(n) is not 'for all n, P(n) is true.' It is 'for all n, here
   is the proof of P(n), handed to you, executable.'"
                                         — Achilles, The Library of Dependent Books

  This file demands: that the Pi type be understood as a genuine type former
  whose terms are computable functions, not mere truth witnesses. Cubical Agda
  realises this through its definitional computation rules: application
  (Π-elimination) computes definitionally, and function extensionality is a
  theorem (not an axiom), provable via the interval primitive.
-}

module Ch2.DependentFunctions where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type; Σ-syntax; _,_; fst; snd)
open import BMV.Foundations.Prelude
  using ( refl; sym; cong; transport; subst
        ; funExt; funExt⁻
        ; J; JRefl
        ; isProp; isSet; isContr)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isoToPath; section; retract)
open import BMV.Foundations.Function
  using (curry; uncurry; idfun; _∘_)
open import BMV.Data.Sigma.Properties
  using (curryIso; ΣPathP)
open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)
open import BMV.Data.Vec.Base
  using (Vec; []; _∷_; lookup)
open import BMV.Data.FinData.Base
  using (Fin) renaming (zero to fzero; suc to fsuc)
open import BMV.Foundations.HLevels
  using (isSetΠ; isSetΠ2)

private
  variable
    ℓ ℓ' ℓ'' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The Pi type: dependent functions as computable witnesses
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda (and in Martin-Löf type theory), the Pi type
-- Π(x : A). B(x) is the type of functions mapping each a : A to
-- an element of B(a). The term is the proof, and the proof is the program.

-- The dialogue's central example: the safe lookup function.
-- Its type is Π(n : ℕ). Π(i : Fin n). Vec n A → A.
-- The universal quantifier ∀ is the Pi type made explicit.

lookup-type : (A : Type ℓ) → Type ℓ
lookup-type A = (n : ℕ) → (i : Fin n) → Vec A n → A

-- The actual lookup function — the ∀ made executable.
-- Achilles: "The ∀ carries the witness. The Π is the ∀ made explicit."
safe-lookup : (A : Type ℓ) → lookup-type A
safe-lookup A n i v = lookup i v

-- ──────────────────────────────────────────────────────────────────
-- §1.2  Three readings of the Pi type
-- ──────────────────────────────────────────────────────────────────

-- Reading 1: Logic — universal statement
-- The Pi type is "for all x : A, B(x) holds."
-- A term f : Π(x:A). B(x) is a proof: for each a, here is a proof of B(a).

-- Reading 2: Topology — section of a fibration
-- B : A → Type is a fibration over base A.
-- f : Π(x:A). B(x) picks one point from each fiber B(a).

-- Reading 3: Computation — polymorphic function
-- f : Π(x:A). B(x) is a generic program whose output type may vary with input.

-- These three readings are not analogies — they are three descriptions of one object.
-- Below we witness the logical reading via proof-relevant behavior:

-- The Mole's claim: "I can prove the element exists."
-- Achilles's point: the proof IS the element, and must be executable.

witness-preserved : (B : ℕ → Type ℓ) → ((n : ℕ) → B n) → (n : ℕ) → B n
witness-preserved B f n = f n   -- the function IS the proof, and IS runnable

-- ──────────────────────────────────────────────────────────────────
-- §1.3  Function extensionality: a theorem, not an axiom
-- ──────────────────────────────────────────────────────────────────

-- In Cubical Agda, function extensionality is provable using the interval:
-- two functions f, g : Π(x:A). B(x) are equal iff they agree pointwise.
-- This is a theorem here, not an axiom as in Coq + HoTT.

-- funExt : ((x : A) → f x ≡ g x) → f ≡ g
-- (imported from BMV.Foundations.Prelude, provable via λ i x → p x i)

-- The inverse: two equal functions agree at every point.
-- funExt⁻ : f ≡ g → (x : A) → f x ≡ g x
-- (imported from BMV.Foundations.Prelude)

-- Round-trip: funExt (funExt⁻ p) ≡ p holds definitionally in Cubical Agda.
-- This shows function extensionality is a genuine equivalence.

funext-roundtrip : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
                 → (p : f ≡ g)
                 → funExt (funExt⁻ p) ≡ p
funext-roundtrip p = refl  -- holds definitionally in Cubical Agda!

-- ──────────────────────────────────────────────────────────────────
-- §1.4  The Currying equivalence for dependent functions
-- ──────────────────────────────────────────────────────────────────

-- The dialogue ends with: "The function IS the universal statement."
-- The currying theorem makes this formal: functions out of Σ-types are
-- equivalent to dependent functions.

-- We exhibit the equivalence manually, showing round-trips are definitional:

-- Forward direction: currying
--   Given: a function that takes a dependent pair as a single argument
--   Yields: a dependent function taking components separately
curry-dep : {A : Type ℓ} {B : A → Type ℓ'} {C : (a : A) → B a → Type ℓ''}
          → ((p : Σ[ a ∈ A ] B a) → C (fst p) (snd p))
          → ((a : A) → (b : B a) → C a b)
curry-dep f a b = f (a , b)

-- Backward direction: uncurrying
--   Given: a dependent function taking components separately
--   Yields: a function that takes a dependent pair
uncurry-dep : {A : Type ℓ} {B : A → Type ℓ'} {C : (a : A) → B a → Type ℓ''}
            → ((a : A) → (b : B a) → C a b)
            → ((p : Σ[ a ∈ A ] B a) → C (fst p) (snd p))
uncurry-dep f p = f (fst p) (snd p)

-- Both round-trips hold definitionally (by η-expansion and Σ-computation):
curry-uncurry-dep : {A : Type ℓ} {B : A → Type ℓ'} {C : (a : A) → B a → Type ℓ''}
                  → (f : (a : A) → (b : B a) → C a b)
                  → curry-dep (uncurry-dep f) ≡ f
curry-uncurry-dep f = refl  -- definitional equality!

uncurry-curry-dep : {A : Type ℓ} {B : A → Type ℓ'} {C : (a : A) → B a → Type ℓ''}
                  → (f : (p : Σ[ a ∈ A ] B a) → C (fst p) (snd p))
                  → uncurry-dep (curry-dep f) ≡ f
uncurry-curry-dep f = refl  -- definitional equality!

-- ──────────────────────────────────────────────────────────────────
-- §1.5  The Mole's limitation: proof relevance vs proof irrelevance
-- ──────────────────────────────────────────────────────────────────

-- The Mole said: "I can confirm: yes, the element exists."
-- But the element-as-proof and the element-as-value are the same object here.

-- To illustrate: two different proofs of "ℕ is non-empty" are different terms:

example-witness-1 : Σ[ n ∈ ℕ ] (n ≡ n)
example-witness-1 = (zero , refl)

example-witness-2 : Σ[ n ∈ ℕ ] (n ≡ n)
example-witness-2 = (suc zero , refl)

-- These are DIFFERENT elements of the same Σ-type.
-- The Mole's world collapses them both to "True." We see them as distinct.
-- This distinction is precisely what proof-relevance means.

-- ──────────────────────────────────────────────────────────────────
-- §1.6  Pi preserves h-levels: sections of set-valued fibrations are sets
-- ──────────────────────────────────────────────────────────────────

-- If B : A → Type is a set-valued fibration, then Π(x:A). B(x) is a set.
-- This mirrors the topological intuition: sections of a "flat" fibration
-- are themselves flat (no interesting homotopy).

-- isSetΠ : ((x : A) → isSet (B x)) → isSet ((x : A) → B x)
-- (imported from BMV.Foundations.HLevels)

-- h-level of lookup-type: if A is a set, the whole space of lookup functions is a set.
lookup-is-set-when-A-is-set : (A : Type ℓ) → isSet A → isSet (lookup-type A)
lookup-is-set-when-A-is-set A isSetA =
  isSetΠ (λ n → isSetΠ (λ i → isSetΠ (λ v → isSetA)))

{-
  What Cubical Agda demands here:
  - The Pi type Π(x:A). B(x) must be understood as a type of computable
    functions, not merely proofs of universal statements. In Cubical Agda,
    β-reduction is definitional: (λ x → t) a = t[a/x] holds without
    a proof term — it is computation, not propositional equality.
  - Function extensionality is a theorem here (provable via the interval I
    as funExt p = λ i x → p x i), not an axiom as in Coq + HoTT. The
    roundtrip funExt (funExt⁻ p) ≡ p holds definitionally, witnessed by refl.
  - The currying isomorphism curry-dep/uncurry-dep holds definitionally (both
    round-trips are refl), giving a genuine definitional isomorphism,
    not merely a propositional one. This is the computational content that
    "the function IS the universal statement" captures.
  - Contrast with Coq: function extensionality is an axiom (funext);
    the currying round-trips require proof terms, not refl; the distinction
    between the universal statement and its proof is blurred at the
    computational level.
  - Contrast with Lean 4: Eq lives in Prop; all path data above floor 0
    collapses; the witness content of Π types is erased at the level of
    equality proofs. The Mole's world and Achilles's world are conflated
    at the propositional level.
-}
