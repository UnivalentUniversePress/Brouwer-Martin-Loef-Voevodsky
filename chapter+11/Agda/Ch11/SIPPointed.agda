{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: SIP for Pointed Types
  ====================================
  "If f : A ≃ B and f(a₀) = b₀, then (A, a₀) = (B, b₀) as pointed types.
   The structure — the choice of distinguished element — is what makes them
   equal or not. Not the name. Not the location. Just: do the structures
   match under equivalence?"
                                           — Tortoise, The Mathematician's Dream

  This file demands: the Structure Identity Principle for pointed types, available
  as pointedSIP in BMV.Structures.Pointed. The SIP says: pointed equivalences
  correspond exactly to paths between pointed types. This is an instance of the
  general SIP machinery applied to the pointed structure.
-}

module Ch11.SIPPointed where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.Foundations.SIP
  using (_≃[_]_; sip; SIP)
open import BMV.Foundations.Pointed.Base
  using (Pointed; pt; _≃∙_; ua∙; idEquiv∙; Equiv∙J)
open import BMV.Structures.Pointed
  using ( PointedStructure; PointedEquivStr; pointedSIP
        ; pointed-sip; pointedUnivalentStr)

private
  variable
    ℓ ℓ' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §5.1  Pointed types: the simplest structured type
-- ──────────────────────────────────────────────────────────────────────────

-- A pointed type is a type together with a distinguished element.
-- In the foundation: Pointed ℓ = Σ (Type ℓ) (λ A → A)
-- We write (A , a₀) for a pointed type with underlying type A and basepoint a₀.

-- The type of all pointed types at universe level ℓ:
PointedType : (ℓ : Level) → Type (ℓ-suc ℓ)
PointedType ℓ = Pointed ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §5.2  Pointed equivalences
-- ──────────────────────────────────────────────────────────────────────────

-- A pointed equivalence from (A, a₀) to (B, b₀) is:
-- - an equivalence e : A ≃ B of the underlying types
-- - a proof that e(a₀) = b₀ (basepoint preservation)

-- In the library, A ≃∙ B is exactly this:
-- _≃∙_ (A B : Pointed ℓ) = Σ (fst A ≃ fst B) (λ e → equivFun e (snd A) ≡ snd B)

-- Extract the underlying equivalence from a pointed equivalence:
pointed-equiv-underlying : {A B : Pointed ℓ} → A ≃∙ B → fst A ≃ fst B
pointed-equiv-underlying e = fst e

-- Extract the basepoint condition:
pointed-equiv-basepoint : {A B : Pointed ℓ} (e : A ≃∙ B)
                        → equivFun (fst e) (snd A) ≡ snd B
pointed-equiv-basepoint e = snd e

-- ──────────────────────────────────────────────────────────────────────────
-- §5.3  The SIP for pointed types: the main theorem
-- ──────────────────────────────────────────────────────────────────────────

-- The Structure Identity Principle for pointed types:
-- (A, a₀) = (B, b₀) in Pointed ℓ  iff  ∃ a pointed equivalence A ≃∙ B.
--
-- More precisely: (A ≃[ PointedEquivStr ] B) ≃ (A ≡ B) in Pointed ℓ.
-- This is pointedSIP from BMV.Structures.Pointed.

-- The "only if" direction: a path gives a pointed equivalence.
-- We use the SIP equivalence and extract its inverse.
path-to-pointed-equiv : {A B : Pointed ℓ} → A ≡ B → A ≃[ PointedEquivStr ] B
path-to-pointed-equiv {A = A} {B} p =
  invEq (pointedSIP A B) p

-- The "if" direction: a pointed equivalence gives a path.
pointed-equiv-to-path : {A B : Pointed ℓ} → A ≃[ PointedEquivStr ] B → A ≡ B
pointed-equiv-to-path {A = A} {B} e = pointed-sip A B e

-- The full equivalence: (A ≃[ PointedEquivStr ] B) ≃ (A ≡ B)
pointed-SIP-equiv : (A B : Pointed ℓ) → (A ≃[ PointedEquivStr ] B) ≃ (A ≡ B)
pointed-SIP-equiv A B = pointedSIP A B

-- ──────────────────────────────────────────────────────────────────────────
-- §5.4  The ua∙ presentation: basepoint-preserving ua
-- ──────────────────────────────────────────────────────────────────────────

-- ua∙ : given an equivalence e : fst A ≃ fst B with e(snd A) = snd B,
-- produce a path A ≡ B in Pointed ℓ.
-- This is the "direct" path into Pointed using univalence.

make-pointed-path : {A B : Pointed ℓ}
                  → (e : fst A ≃ fst B)
                  → equivFun e (snd A) ≡ snd B
                  → A ≡ B
make-pointed-path e preserved = ua∙ e preserved

-- ──────────────────────────────────────────────────────────────────────────
-- §5.5  The two-cube example: indistinguishable pointed types are equal
-- ──────────────────────────────────────────────────────────────────────────

-- The dialogue: two cubes with dots on one face. No test distinguishes them
-- if they are related by a basepoint-preserving equivalence.

module TwoCubes where
  open import BMV.Data.Bool.Base using (Bool; true; false)

  -- "Cube 1": Bool with basepoint true
  Cube₁ : Pointed ℓ-zero
  Cube₁ = (Bool , true)

  -- "Cube 2": Bool with basepoint true (same)
  Cube₂ : Pointed ℓ-zero
  Cube₂ = (Bool , true)

  -- The identity equivalence preserves the basepoint:
  cubes-equal : Cube₁ ≡ Cube₂
  cubes-equal = refl
  -- (They are definitionally equal here; the point is that the argument
  --  works for any two equivalent pointed types, not just definitionally equal ones.)

  -- More interesting: two presentations with a non-trivial equivalence
  -- E.g., Bool with base true vs Bool with base true, via the "flip" equiv
  -- BUT flip sends true → false, so it does NOT preserve the basepoint.
  -- So (Bool, true) ≃∙ (Bool, false) requires basepoint true → false.
  -- And the path (Bool, true) ≡ (Bool, false) DOES exist via that equiv.

  open import BMV.Data.Bool.Properties using (notEquiv)

  -- notEquiv : Bool ≃ Bool, where equivFun = not
  -- not true = false, so notEquiv sends basepoint true to false.
  Cube₁-eq-Cube-false : Cube₁ ≡ (Bool , false)
  Cube₁-eq-Cube-false = ua∙ (fst notEquiv , snd notEquiv) refl
  -- ua∙ requires: equivFun e (snd Cube₁) ≡ snd (Bool, false)
  -- i.e., not true ≡ false, which is refl.

{-
  What Cubical Agda demands here:
  - The general SIP machinery from BMV.Foundations.SIP: UnivalentStr,
    SNS, and the sip function that converts structured equivalences to paths.
  - pointedSIP from BMV.Structures.Pointed: the instantiation of SIP
    for the pointed structure. This requires showing PointedEquivStr is
    univalent (pointedUnivalentStr), which uses uaβ to check that transport
    along ua(e) sends the basepoint correctly.
  - ua∙ : the direct construction of a path in Pointed from a basepoint-
    preserving equivalence. This is the "explicit" form of the SIP for pointed.
  - Contrast with Coq: the SIP for pointed types can be proved but requires
    explicit use of the univalence axiom; transport is not definitional; the
    proof requires showing that the transported basepoint equals the target
    basepoint propositionally (not definitionally via uaβ).
  - Contrast with Lean 4: pointed types in Lean 4 (Mathlib) are defined as
    structures; isomorphism of pointed structures is not the same as equality;
    the SIP fails — two equivalent pointed structures are provably isomorphic
    but NOT provably equal without explicit use of propext + funext axioms,
    which Lean 4 has but which don't give the full SIP.
-}
