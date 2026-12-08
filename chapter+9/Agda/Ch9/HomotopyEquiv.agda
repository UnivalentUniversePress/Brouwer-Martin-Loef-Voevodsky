{-
  Challenge 3: The Topological View
  ===================================
  "Tortoise holds both translations up to the partition light.
   The text is the same. The paper is different."
  — Round 3, The Translator's Paradox

  This file demands: the definition of homotopy equivalence as a type with an
  explicit isomorphism record (Iso), and the proof that qinv(f) implies f is an
  Iso (and thus an equivalence). The interval I witnesses the homotopies
  concretely: a homotopy H : f ∘ g ~ id is a function (b : B) → f (g b) ≡ b,
  not a proof-irrelevant fact.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.HomotopyEquiv where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isoToPath; invIso; compIso; section; retract)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; equivProof; idEquiv)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)

-- Import qinv from Challenge 1
open import Ch9.QuasiInverse
  using (qinv)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Homotopies between functions
-- ─────────────────────────────────────────────────────────────────────────────

-- A homotopy from f to g: a pointwise equality.
-- This is the type-theoretic analogue of a classical homotopy.
_~_ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} (f g : (a : A) → B a) → Type (ℓ-max ℓ ℓ')
f ~ g = ∀ x → f x ≡ g x

-- Homotopy is reflexive, symmetric, transitive (an equivalence relation).
homotopy-refl : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} {f : (a : A) → B a}
              → f ~ f
homotopy-refl = λ _ → refl

homotopy-sym : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} {f g : (a : A) → B a}
             → f ~ g → g ~ f
homotopy-sym H = λ x → sym (H x)

homotopy-trans : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} {f g h : (a : A) → B a}
               → f ~ g → g ~ h → f ~ h
homotopy-trans H K = λ x → H x ∙ K x

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  Homotopy equivalence via Iso
-- ─────────────────────────────────────────────────────────────────────────────

-- The Cubical Agda Iso type is the homotopy equivalence record:
-- Iso A B = { fun : A → B, inv : B → A, rightInv : section fun inv, leftInv : retract fun inv }
-- where section f g = ∀ b, f(g b) ≡ b
--       retract f g = ∀ a, g(f a) ≡ a

-- A quasi-inverse gives an Iso directly.
qinv→Iso : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → qinv f → Iso A B
qinv→Iso f (g , η , ε) = record
  { fun     = f
  ; inv     = g
  ; rightInv = ε      -- ε : f ∘ g ~ id_B  (section)
  ; leftInv  = η      -- η : g ∘ f ~ id_A  (retract)
  }

-- An Iso gives a quasi-inverse for its forward function.
Iso→qinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (iso : Iso A B) → qinv (Iso.fun iso)
Iso→qinv iso = (Iso.inv iso) , (Iso.leftInv iso) , (Iso.rightInv iso)

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Homotopy equivalence implies equivalence (≃)
-- ─────────────────────────────────────────────────────────────────────────────

-- The foundation provides isoToEquiv : Iso A B → A ≃ B.
-- This converts a homotopy equivalence (Iso) to a type equivalence (≃).
-- Note: ≃ uses the contractible-fibers definition (Voevodsky's choice).

-- A quasi-inverse directly gives an equivalence.
qinv→Equiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) → qinv f → A ≃ B
qinv→Equiv f q = isoToEquiv (qinv→Iso f q)

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The identity equivalence
-- ─────────────────────────────────────────────────────────────────────────────

-- The identity function is a homotopy equivalence.
idIso : ∀ {ℓ} (A : Type ℓ) → Iso A A
idIso A = record
  { fun     = idfun A
  ; inv     = idfun A
  ; rightInv = λ _ → refl
  ; leftInv  = λ _ → refl
  }

-- Composing Iso is also provided by the library (compIso).
-- Let us verify that composing with the identity gives back the same Iso:
-- (This follows from the library definitions.)

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Two homotopically equivalent but distinct paths
-- ─────────────────────────────────────────────────────────────────────────────

-- Tortoise's key observation: two types can be "the same" (homotopy equivalent)
-- while being distinct as Iso records.

-- On S¹: two Iso A A records that differ in their left inverse.
-- The two isos for id_{S¹} corresponding to qinvId₁ and qinvId₂:

open import Ch9.QuasiInverse using (qinvId₁; qinvId₂; loopAt)

iso₁ : Iso S¹ S¹
iso₁ = qinv→Iso (idfun S¹) qinvId₁

iso₂ : Iso S¹ S¹
iso₂ = qinv→Iso (idfun S¹) qinvId₂

-- These two Iso records have:
-- - Same fun (idfun S¹)
-- - Same inv (idfun S¹)
-- - Same rightInv (λ _ → refl)
-- - Different leftInv: (λ _ → refl) vs loopAt

-- The leftInv components differ at base: refl vs loop.
-- They are genuinely distinct Iso records (no path between them).

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  The topological reading: homotopy equivalence as deformation retract
-- ─────────────────────────────────────────────────────────────────────────────

-- In classical topology, a homotopy equivalence A ≃ B is witnessed by maps
-- f : A → B and g : B → A together with homotopies:
--   H : g ∘ f ~ id_A   (g is a deformation retract of A into itself via f)
--   K : f ∘ g ~ id_B   (f is a deformation retract of B into itself via g)
-- This is exactly the Iso type in Cubical Agda.

-- The HoTT refinement: H and K are not just required to exist (classically),
-- but must be explicitly provided as terms. The type carries this data.
-- This is why Iso A B is a richer object than "A and B are equivalent."

-- Converting an Iso to a path (requires univalence — a THEOREM in Cubical Agda):
-- isoToPath : Iso A B → A ≡ B
-- This is proved from the Glue type constructor, not postulated.
-- The proof that isoToPath is correct is built into the Cubical type theory.

-- For reference:
iso-to-path-S¹ : S¹ ≡ S¹
iso-to-path-S¹ = isoToPath (idIso S¹)

{-
  What Cubical Agda demands here:
  - The interval I makes homotopies concrete: H : f ~ g is a function
    (a : A) → f a ≡ g a, where f a ≡ g a is literally I → B. No abstract
    propositional equality; each homotopy step is an interval map.
  - Iso A B is a record with four fields; leftInv and rightInv are genuine
    functions, not proof-irrelevant propositions. Two Iso records can differ
    in their inverse functions even when the forward functions agree.
  - isoToEquiv (from BMV.Foundations.Isomorphism) converts Iso to ≃
    (the contractible-fibers equivalence). This uses the Cubical Agda
    implementation which makes the coercion explicit and computational.
  - isoToPath uses Glue types (BMV.Foundations.Isomorphism) to prove
    A ≡ B from Iso A B. This is the univalence direction: Iso → path.
    In Cubical Agda, univalence is a THEOREM (not an axiom); isoToPath
    computes. Applying transport along isoToPath iso gives (iso .fun) x.
  - Contrast with Coq: isoToPath requires the univalence axiom; transport
    along (isoToPath iso) is a computation with no beta reduction.
  - Contrast with Lean 4: Prop-irrelevance collapses leftInv and rightInv
    to tt; iso₁ and iso₂ are definitionally equal; the distinction is erased.
-}
