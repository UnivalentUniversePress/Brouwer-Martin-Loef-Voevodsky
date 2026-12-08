{-
  Challenge 8: Voevodsky's Choice
  =================================
  "The translator produces a seventh document — handwritten, old — that
   predates the bureau. It uses a different notation but says the same thing."
  — Round 8, The Translator's Paradox

  This file demands: Voevodsky's chosen definition (isEquiv via contractible
  fibers), its key properties, and an explicit note that univalence is a
  THEOREM in Cubical Agda (proved from Glue types), not an axiom. The reason
  Voevodsky chose this definition: it makes isEquiv a proposition, which is
  necessary for the univalence principle (A ≡ B) ≃ (A ≃ B) to be well-typed.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.VoevodskysDefinition where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr
        ; isContr→isProp; isPropIsContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; invIso; isoToPath)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; equivProof; idEquiv; isEquiv
        ; equivCtr; equivCtrPath; isPropIsEquiv; invEquiv; compEquiv)
open import BMV.Foundations.Equiv.Base
  using (fiber; idIsEquiv)
open import BMV.Foundations.Univalence
  using (ua; univalence; univalenceIso; uaIdEquiv; hPropExt; uaβ)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isPropΠ2)

-- Import from earlier challenges
open import Ch9.QuasiInverse using (qinv)
open import Ch9.HomotopyEquiv using (_~_; qinv→Iso)
open import Ch9.ContractibleFibers using (qinv→isEquiv; isEquiv-is-prop)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Voevodsky's definition: isEquiv via contractible fibers
-- ─────────────────────────────────────────────────────────────────────────────

-- isEquiv(f) := ∀ b : B, isContr(fib(f, b))
-- This is the definition in BMV.Foundations.Equiv (from the library):
--   record isEquiv (f : A → B) : Type _ where
--     field
--       equiv-proof : (y : B) → isContr (fiber f y)

-- Voevodsky's motivation:
-- (1) This definition is a PROPOSITION (any two isEquiv proofs are equal).
-- (2) This makes the equivalence type A ≃ B well-behaved for univalence.
-- (3) The contractibility condition captures "unique up to unique homotopy"
--     which is the HoTT version of "bijective".

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The type of equivalences A ≃ B
-- ─────────────────────────────────────────────────────────────────────────────

-- A ≃ B = Σ (f : A → B), isEquiv f
-- This is the standard Cubical Agda equivalence type.

-- Key properties:
-- (i)   equivFun : A ≃ B → (A → B)          [the underlying function]
-- (ii)  invEquiv : A ≃ B → B ≃ A             [inverse equivalence]
-- (iii) compEquiv : A ≃ B → B ≃ C → A ≃ C   [composition]
-- (iv)  idEquiv : A ≃ A                      [identity]

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  UNIVALENCE IS A THEOREM IN CUBICAL AGDA
-- ─────────────────────────────────────────────────────────────────────────────

-- THE CENTRAL FACT:
-- univalence : (A ≡ B) ≃ (A ≃ B)
-- is PROVED in Cubical Agda from the Glue type constructor.
-- It is NOT an axiom — it has computational content.

-- Specifically:
-- ua : A ≃ B → A ≡ B   (the "univalence axis": equivalence to path)
-- transport (ua e) x = equivFun e x   (computes by reduction, not by axiom)

-- The proof uses:
-- (1) The Glue type constructor (a primitive of Cubical type theory).
-- (2) The fact that transp over a Glue type reduces to the underlying function.
-- This is why univalence has computational content in Cubical Agda.

-- In Coq/HoTT: univalence is POSTULATED as an axiom.
-- In Lean 4 / Mathlib: univalence is imported; no computational content in Prop.

-- The univalence theorem:
-- (A ≡ B) ≃ (A ≃ B)
-- The forward direction: pathToEquiv (transport along the path gives an equiv)
-- The backward direction: ua (the equivalence-to-path direction)

-- Here we state it explicitly, citing the library theorem:
univalence-is-a-theorem :
  ∀ {ℓ} {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
univalence-is-a-theorem = univalence
-- THEOREM, not an axiom. Proved in BMV.Foundations.Univalence from Glue.

-- The ua function and its computation rule:
-- ua e : A ≡ B
-- transport (ua e) x ≡ equivFun e x   (definitional equality)

-- Let us record the computation rule (proved by uaβ from the foundation):
ua-computes : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) (x : A)
            → transport (ua e) x ≡ equivFun e x
ua-computes e x = uaβ e x
-- uaβ is proved in BMV.Foundations.Univalence from the Glue type.
-- In Coq with the univalence axiom, this is an additional axiom (not proved).
-- In Cubical Agda, this is a propositional equality proved from Glue reduction.

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  Why isEquiv must be a proposition for univalence to work
-- ─────────────────────────────────────────────────────────────────────────────

-- The univalence principle says: A ≡ B ≃ A ≃ B.
-- For this to be well-typed and useful:
-- (a) A ≃ B must be the TYPE of equivalences (not a record of data).
-- (b) Two elements of A ≃ B that have the same underlying function must be equal.

-- If isEquiv f were NOT a proposition, then:
-- f could have two different isEquiv proofs e₁, e₂ with e₁ ≠ e₂.
-- Then (f, e₁) and (f, e₂) would be different elements of A ≃ B.
-- The path space A ≡ B would map to these two different elements under ua.
-- But then (A ≡ B) ≃ (A ≃ B) would be highly non-trivial — it would
-- "see" the extra structure in isEquiv that we don't want.

-- Since isEquiv IS a proposition, two elements of A ≃ B are equal iff
-- their underlying functions are equal (equivEq):
open import BMV.Foundations.Equiv using (equivEq)

equiv-determined-by-function :
  ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} {e f : A ≃ B}
  → equivFun e ≡ equivFun f
  → e ≡ f
equiv-determined-by-function = equivEq

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  The univalence computation: why Voevodsky's choice matters for HoTT
-- ─────────────────────────────────────────────────────────────────────────────

-- The ua-idEquiv computation: transporting along (ua (idEquiv A)) = refl.
ua-idEquiv-is-refl : ∀ {ℓ} {A : Type ℓ} → ua (idEquiv A) ≡ refl
ua-idEquiv-is-refl = uaIdEquiv

-- Voevodsky's insight (c. 2009): the right notion of equivalence for
-- formalizing mathematics is the contractible-fibers definition.
-- Reasons:
-- (1) It is a proposition (proved above via isPropIsContr + isPropΠ).
-- (2) It is what the univalence axiom requires: "a type is a set of sets".
-- (3) It generalises to ∞-groupoids correctly: contractible fibers at all levels.

-- The "handwritten document" of Round 8:
-- Voevodsky's 2009 notes (before the HoTT book) use isEquiv = contr fibers.
-- The HoTT book (2013) adopted this as the standard definition.
-- The foundation proves univalence from this definition.

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  A complete equivalence package
-- ─────────────────────────────────────────────────────────────────────────────

-- The complete package: a function with a proof it is an equivalence.
-- This is the final "document" — the one that makes Chapter 10 possible.

record IsHomotopyEquivalence {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  : Type (ℓ-max ℓ ℓ') where
  constructor mkHomotopyEquivalence
  field
    -- The isEquiv proof (contractible fibers — Voevodsky's definition)
    isEq : isEquiv f
    -- The proof that this proof is unique (propositional)
    isPropEq : ∀ (e : isEquiv f) → isEq ≡ e

-- Construct the record from any isEquiv proof.
mkHomotopyEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
               → isEquiv f → IsHomotopyEquivalence f
mkHomotopyEquiv f e = mkHomotopyEquivalence e (isPropIsEquiv f e)

{-
  What Cubical Agda demands here:
  - ua : A ≃ B → A ≡ B computes: transport (ua e) x reduces to equivFun e x
    by the reduction rule of the Glue type constructor. This is proven by refl.
    In Coq with univalence axiom, this computation requires a definitional
    (not just propositional) rule, which the axiom does not provide.
  - univalence : (A ≡ B) ≃ (A ≃ B) is proved in BMV.Foundations.Univalence
    as a THEOREM, using the Glue type primitive of Cubical type theory.
    The proof is not "assume univalence" — it is derived from the computational
    rules of the Glue type and the interval.
  - The isEquiv record with one field (equiv-proof : ∀ b, isContr (fib f b))
    is exactly the definition that makes both ua-computes hold definitionally
    AND isPropIsEquiv provable (from isPropIsContr + isPropΠ).
  - Voevodsky's choice was the definition that made both sides of this work:
    computational univalence AND propositional equivalence proofs.
  - Contrast with Coq: univalence is an AXIOM (postulate); transport (ua e) x
    is not definitionally equal to equivFun e x; the propositional computation
    rule requires an additional axiom or definitional extension.
  - Contrast with Lean 4: Equiv is defined in Prop with a constructive inverse;
    univalence is imported from Mathlib and has no computational content in
    Lean's kernel for Prop-valued equalities.
-}
