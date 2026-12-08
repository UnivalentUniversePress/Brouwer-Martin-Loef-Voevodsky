{-
  Challenge 6: Contractible Fibers
  ==================================
  "A document passes with a receipt: the receipt records that every possible
   translation of this document would land in the same fiber."
  — Round 6, The Translator's Paradox

  This file demands: the definition isEquiv(f) := ∀ b, isContr(fiber f b) —
  the contractible fibers definition — and the proof that it is a mere
  proposition. The fiber fib(f,b) = Σ a (f a ≡ b) is a Σ-type, and
  contractibility is a proposition (isContr is a proposition, proved in
  BMV.Foundations.Prelude via isPropIsContr). The foundation's
  native isEquiv uses exactly this definition.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.ContractibleFibers where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr
        ; isContr→isProp; isPropIsContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; equivProof; idEquiv; isEquiv
        ; equivCtr; equivCtrPath
        ; isPropIsEquiv; isPropIsEquiv')
open import BMV.Foundations.Equiv.Base
  using (fiber; idIsEquiv)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isPropΠ2)

-- Import from earlier challenges
open import Ch9.QuasiInverse
  using (qinv)
open import Ch9.HomotopyEquiv
  using (_~_; qinv→Iso)
open import Ch9.HalfAdjoint
  using (isHAEquiv→Equiv)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Fibers: the type-theoretic preimage
-- ─────────────────────────────────────────────────────────────────────────────

-- The fiber of f over b: fib(f, b) = Σ (a : A), f a ≡ b
-- This is the "preimage" of b under f: all a's that map to b,
-- together with the paths witnessing this.

-- The foundation defines:
-- fiber f y = Σ[ x ∈ A ] f x ≡ y

-- For a bijection (or equivalence), each fiber should be contractible:
-- there is exactly one a with f(a) = b, and any two such are equal.

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The contractible fibers definition of equivalence
-- ─────────────────────────────────────────────────────────────────────────────

-- isEquiv(f) := ∀ b : B, isContr(fib(f, b))
-- This is Voevodsky's definition — chosen because:
-- (1) It is provably a mere proposition (see §3 below).
-- (2) It is the "right" notion for univalence: ua requires isEquiv.

-- In the foundation:
-- record isEquiv (f : A → B) : Type _ where
--   field
--     equiv-proof : (y : B) → isContr (fiber f y)
--
-- isEquiv f = { equiv-proof : (y : B) → isContr (fiber f y) }
-- This is a record with one field.

-- Note: The Cubical definition is equivalent to:
-- isEquiv f ≡ ∀ b, isContr (Σ a, f a ≡ b)
-- which says: for every b in B, there is a unique preimage in A.

-- The equivalence type A ≃ B is then:
-- A ≃ B = Σ (f : A → B), isEquiv f

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  isEquiv(f) is a mere proposition
-- ─────────────────────────────────────────────────────────────────────────────

-- THE KEY THEOREM: isEquiv f is a proposition.
-- Proof:
-- isEquiv f = (b : B) → isContr (fiber f b)
-- For each fixed b, isContr is a proposition (isPropIsContr).
-- A function type into a proposition is a proposition (isPropΠ).

-- The library provides this directly:
isEquiv-is-prop : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
                → isProp (isEquiv f)
isEquiv-is-prop = isPropIsEquiv

-- Proof breakdown (for understanding):
-- Step 1: isPropIsContr : isProp (isContr X) for any X.
-- Step 2: isPropΠ (λ b → isPropIsContr) : isProp (∀ b, isContr (fiber f b))
-- Step 3: This is definitionally isProp (isEquiv f) by unfolding.

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The identity equivalence
-- ─────────────────────────────────────────────────────────────────────────────

-- The identity function is an equivalence.
-- Proof: the fiber of id over a is Σ (x : A), x ≡ a, which is a singleton,
-- hence contractible.
idEquiv-proof : ∀ {ℓ} (A : Type ℓ) → isEquiv (idfun A)
idEquiv-proof A = idIsEquiv A

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Equivalence in terms of fibers: accessing the contractibility data
-- ─────────────────────────────────────────────────────────────────────────────

-- From an equivalence, we get the canonical element of each fiber.
equiv-center : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (e : A ≃ B) (b : B)
             → fiber (equivFun e) b
equiv-center e b = equivCtr e b

-- From an equivalence, any fiber element equals the center.
equiv-path-to-center : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (e : A ≃ B) (b : B)
                     → (v : fiber (equivFun e) b) → equivCtr e b ≡ v
equiv-path-to-center e b v = equivCtrPath e b v

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Converting qinv to isEquiv
-- ─────────────────────────────────────────────────────────────────────────────

-- A quasi-inverse gives an equivalence (via Iso and isoToEquiv).
-- The resulting isEquiv f is a proposition (isEquiv-is-prop).
qinv→isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → qinv f → isEquiv f
qinv→isEquiv f q = (isoToEquiv (qinv→Iso f q)) .snd

-- Key: although qinv f is NOT a proposition, isEquiv f IS a proposition.
-- The "extra data" in qinv is eliminated when passing to the fiber-based definition.

-- ─────────────────────────────────────────────────────────────────────────────
-- §7  The translator as the chapter's theorem made person
-- ─────────────────────────────────────────────────────────────────────────────

-- The translator has forgotten which language she started in.
-- This is the geometric content of the contractible fibers definition:
-- once f is an equivalence, the fiber over any b is contractible —
-- there is a unique "starting point" in A for every endpoint b in B.
-- The question "which a maps to this b?" has exactly one answer.
-- The translator cannot remember which side she started on because
-- the mapping between the two sides is an equivalence: each b has a
-- unique preimage, but the "memory" of crossing is not stored.

-- The propositional content: given isEquiv f, any two equivalence proofs
-- are equal. This is the translator's amnesia as a theorem.
equiv-proof-unique : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
                   → (e₁ e₂ : isEquiv f) → e₁ ≡ e₂
equiv-proof-unique f = isPropIsEquiv f

{-
  What Cubical Agda demands here:
  - isEquiv f is a RECORD in Cubical Agda with one field:
      equiv-proof : (y : B) → isContr (fiber f y)
    This definition is built into BMV.Foundations.Equiv and is the
    definition used by all library functions (_≃_, ua, isoToEquiv, etc.).
  - isPropIsEquiv follows from isPropΠ + isPropIsContr: a Π-type into a
    proposition is a proposition, and isContr is a proposition.
  - The fiber fib(f, b) = Σ a (f a ≡ b) is a concrete Cubical Agda term
    (a Σ-type with a path component). Its contractibility requires constructing
    a center and a contraction path — both are explicit interval-valued terms.
  - Univalence (used in isoToEquiv) is a THEOREM in Cubical Agda:
    the coercion from Iso to ≃ uses the Glue type, and transporting along
    (ua e) computes as (equivFun e). This is not an axiom; it reduces.
  - Contrast with Coq: isEquiv f is typically defined via "has-section and
    has-retract" or via contractible fibers; the fiber contractibility proof
    uses J (no interval); univalence is an AXIOM, so isoToEquiv has no
    computational content.
  - Contrast with Lean 4: isEquiv is hidden in Equiv.IsEquiv; the fiber is
    defined as {a | f a = b} (a subtype); contractibility is in Prop and
    hence proof-irrelevant from the start. isPropIsEquiv is trivial.
-}
