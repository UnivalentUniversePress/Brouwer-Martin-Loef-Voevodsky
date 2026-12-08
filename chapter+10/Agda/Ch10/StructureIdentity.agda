{-# OPTIONS --cubical --safe #-}

{-
  Challenge 7: Isomorphic Structures Are Equal
  =============================================
  "Tortoise draws two triangles with the same angles.
   'Same triangle,' she says.
   Achilles: 'But they could be in different locations!'
   Tortoise: 'Location is not a structure.'"
                                    — Tortoise, The Great Equation

  This file demands: proving a simple case of the Structure Identity
  Principle (SIP): two pointed types (A, a₀) and (B, b₀) are equal if
  and only if there is a basepoint-preserving equivalence between them.
  This uses ua for the underlying type equality and cong/PathP for the
  basepoint condition.
-}

module Ch10.StructureIdentity where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; Type; _≡_; I; i0; i1)
open import BMV.Foundations.Prelude
  using ( refl; transport; subst; cong; sym; _∙_
        ; isProp; isSet; J; funExt; PathP; transp; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using (isEquiv; _≃_; equivFun; idEquiv; invEquiv)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv; ua-pathToEquiv)
open import BMV.Foundations.Pointed.Base
  using (Pointed; pt; ua∙; _≃∙_)
open import BMV.Data.Sigma.Properties
  using (Σ≡Prop)

private
  variable
    ℓ : Level

-- ──────────────────────────────────────────────────────────────────
-- §7.1  Pointed types
-- ──────────────────────────────────────────────────────────────────

-- A pointed type is a pair (A, a₀) where a₀ : A is the basepoint.
-- In Cubical Agda, Pointed ℓ = Σ (Type ℓ) (λ A → A).

PointedType : (ℓ : Level) → Type (ℓ-suc ℓ)
PointedType ℓ = Pointed ℓ

-- The basepoint-preserving equivalence between two pointed types:
-- (A , a₀) ≃∙ (B , b₀) = Σ (A ≃ B) λ e → equivFun e a₀ ≡ b₀

-- ──────────────────────────────────────────────────────────────────
-- §7.2  Pointed type equality from basepoint-preserving equivalence
-- ──────────────────────────────────────────────────────────────────

-- The Structure Identity Principle for pointed types (key direction):
-- A basepoint-preserving equivalence A ≃∙ B gives a path A ≡ B.
-- This uses ua for the carrier and PathP for the basepoint.

-- ua∙ : (e : fst A ≃ fst B) → equivFun e (snd A) ≡ snd B → A ≡ B

SIP-pointed : {A B : Pointed ℓ}
  → A ≃∙ B
  → A ≡ B
SIP-pointed e∙ = ua∙ (fst e∙) (snd e∙)

-- ──────────────────────────────────────────────────────────────────
-- §7.3  Examples: triangles as pointed types
-- ──────────────────────────────────────────────────────────────────

-- Tortoise's example: triangles as pointed types.
-- A "triangle data type" (simplification): a type T of vertex positions
-- together with a designated first vertex.
-- Two triangles with the same shape (an equivalence of vertex types
-- that preserves the first vertex) are equal as pointed types.

-- We abstract: our "shape" is a finite type of vertices.
open import BMV.Data.Fin.Base using (Fin)

open import BMV.Data.Fin.Base using (Fin; fzero; fsuc)

-- Triangle1 and Triangle2: both are (Fin 3, fzero) — two presentations
-- of the same pointed type.
Triangle1 : Pointed ℓ-zero
Triangle1 = Fin 3 , fzero

Triangle2 : Pointed ℓ-zero
Triangle2 = Fin 3 , fzero

-- The trivial pointed equivalence between them:
triangle-equiv : Triangle1 ≃∙ Triangle2
triangle-equiv = idEquiv (Fin 3) , refl

-- By SIP, they are equal:
triangles-equal : Triangle1 ≡ Triangle2
triangles-equal = SIP-pointed triangle-equiv

-- ──────────────────────────────────────────────────────────────────
-- §7.4  The SIP for a richer structure: Sets with a distinguished element
-- ──────────────────────────────────────────────────────────────────

-- A "set with a distinguished element" (pointed set):
-- two such are equal iff there is an equivalence preserving the element.

-- We define the type directly for clarity:
record PointedSet : Type (ℓ-suc ℓ-zero) where
  constructor mkPtSet
  field
    carrier    : Type ℓ-zero
    point      : carrier
    isSetCarrier : isSet carrier

-- Structural equivalence for PointedSets:
record PointedSetEquiv (X Y : PointedSet) : Type ℓ-zero where
  constructor mkPtSetEquiv
  field
    equiv     : PointedSet.carrier X ≃ PointedSet.carrier Y
    pres-pt   : equivFun equiv (PointedSet.point X) ≡ PointedSet.point Y

-- SIP for PointedSets: equivalence implies equality
-- This requires the Cubical SIP framework. We state the key ingredients:
-- 1. ua e : carrier X ≡ carrier Y
-- 2. subst isSet (ua e) ... transfers the isSet condition
-- 3. The point transfers by uaβ: transport (ua e) (point X) ≡ e (point X) ≡ point Y
-- The full record equality follows from these three pieces using
-- a dependent path argument. We record the key step instead:

SIP-PointedSet-carrier : (X Y : PointedSet) → PointedSetEquiv X Y
  → PointedSet.carrier X ≡ PointedSet.carrier Y
SIP-PointedSet-carrier X Y (mkPtSetEquiv e pe) = ua e

SIP-PointedSet-point-transport : (X Y : PointedSet) → (pse : PointedSetEquiv X Y)
  → transport (SIP-PointedSet-carrier X Y pse) (PointedSet.point X)
  ≡ PointedSet.point Y
SIP-PointedSet-point-transport X Y (mkPtSetEquiv e pe) =
  uaβ e (PointedSet.point X) ∙ pe

{-
  What Cubical Agda demands here:
  - ua∙ from BMV.Foundations.Pointed.Base provides the clean way to
    build a path between pointed types from a basepoint-preserving equivalence.
    It uses ua for the underlying types and PathP for the basepoint condition.
  - The full SIP requires the notion of a "standard notion of structure"
    (SNS) from BMV.Foundations.SIP, which gives a general framework
    for proving structured types are equal iff they are isomorphic.
  - Contrast with Coq: the SIP is stated and proved using the univalence
    axiom in the Coq+HoTT library; the structured type equality relies on
    sigma types and dependent paths. The proof proceeds similarly but
    all ua steps are axiom applications, not computations.
  - Contrast with Lean 4: Lean 4 has Equiv.ext for extensional equality
    of functions and PropEq for propositions, but no general SIP for
    arbitrary structured types. Setoid-based equality is the traditional
    approach, which means "equal up to isomorphism" is not literally equal.
-}
