{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: HomotopyRelation
  ================================
  "The homotopy is not merely evidence that f ≃ g. You are saying it is a
   path in a higher space."
                                    — Mole, Escher's Labyrinth (The Second Gate)

  This file demands: that homotopy be shown to be a reflexive, symmetric,
  transitive relation — but crucially, that the deformation H itself remains
  a genuine term throughout. The Mole's position (proof irrelevance, collapse
  to equivalence classes) is stated formally and shown to lose information.
  In Cubical Agda the type of homotopies f ~ g has structure beyond being
  a mere proposition: two homotopies can be non-equal, requiring a 2-homotopy
  to witness their agreement.
-}

module Ch4.HomotopyRelation where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isGroupoid
        ; funExt; funExt⁻
        ; isProp→isSet
        ; _,_; fst; snd)
open import BMV.Foundations.HLevels
  using (isSetΠ; isGroupoidΠ; isPropΠ; isPropΠ2; isOfHLevelΠ)

open import Ch4.TopologicalSpaces
  using (_~_; _~~_; homotopy-refl; homotopy-sym; homotopy-trans)

private
  variable
    ℓ ℓ' : Level
    X Y Z : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §2.1  Homotopy as an equivalence relation
-- ──────────────────────────────────────────────────────────────────────────

-- The Mole's observation is correct: homotopy is reflexive, symmetric, and
-- transitive. It is an equivalence relation. We prove this formally.

-- Already in Ch4.TopologicalSpaces, but we record the structure here.
homotopy-is-reflexive : (f : X → Y) → f ~ f
homotopy-is-reflexive = homotopy-refl

homotopy-is-symmetric : {f g : X → Y} → f ~ g → g ~ f
homotopy-is-symmetric = homotopy-sym

homotopy-is-transitive : {f g h : X → Y} → f ~ g → g ~ h → f ~ h
homotopy-is-transitive = homotopy-trans

-- ──────────────────────────────────────────────────────────────────────────
-- §2.2  The Mole's position: proof irrelevance for homotopy
-- ──────────────────────────────────────────────────────────────────────────

-- The Mole claims: "I do not need the witness anymore. The class [f] = [g]
-- is what matters." His position is that f ~ g is a mere proposition:
-- all homotopies H₁ H₂ : f ~ g are automatically equal.

-- We state this as an axiom (the Mole's axiom) and show what it implies.
MolePropHomotopy : (ℓ : Level) → Type (ℓ-suc ℓ)
MolePropHomotopy ℓ = {A B : Type ℓ} (f g : A → B) → isProp (f ~ g)

-- Under the Mole's axiom, two specific homotopies H₁ H₂ : f ~ g are equal:
mole-collapses-homotopies : ∀ {ℓ₀} {A B : Type ℓ₀} (mole : MolePropHomotopy ℓ₀)
  → {f g : A → B} (H₁ H₂ : f ~ g) → H₁ ≡ H₂
mole-collapses-homotopies mole {f = f} {g = g} H₁ H₂ = mole f g H₁ H₂

-- This axiom is NOT provable in Cubical Agda without further assumptions.
-- It is analogous to UIP (Uniqueness of Identity Proofs) one level higher.
-- The deformation has structure that the Mole's ledger cannot record.

-- ──────────────────────────────────────────────────────────────────────────
-- §2.3  Two specific homotopies as distinct inhabitants
-- ──────────────────────────────────────────────────────────────────────────

-- Tortoise's example: H₁(x,t) = (1-t)·f(x) + t·g(x)
-- and H₂(x,t) = f(x)·(1-t²) + g(x)·t²
-- In type theory, working with paths in I → Y rather than real-number
-- interpolation, we see two homotopies that may be constructively distinct.

-- The key point: the type f ~ g is in general NOT a proposition.
-- We illustrate with the identity type structure.

-- For the identity function and refl:
-- homotopy-refl id : id ~ id is one inhabitant.
-- There can be others when the type Y has non-trivial paths.

-- The 2-homotopy type _~~_ captures when two homotopies agree:
module TwoHomotopies
    {f g : X → Y}
    (H₁ H₂ : f ~ g) where

  -- A 2-homotopy between H₁ and H₂ assigns to each x a path H₁ x ≡ H₂ x.
  TwoHomotopy : Type _
  TwoHomotopy = ∀ x → H₁ x ≡ H₂ x

  -- Reflexivity of 2-homotopy: every homotopy is 2-homotopic to itself.
  two-homotopy-refl : H₁ ~~ H₁
  two-homotopy-refl x = refl

  -- To assert H₁ = H₂ as functions requires funext applied to a 2-homotopy.
  from-two-homotopy : H₁ ~~ H₂ → H₁ ≡ H₂
  from-two-homotopy α = funExt α

  to-two-homotopy : H₁ ≡ H₂ → H₁ ~~ H₂
  to-two-homotopy p = funExt⁻ p

-- ──────────────────────────────────────────────────────────────────────────
-- §2.4  The h-level of the homotopy type
-- ──────────────────────────────────────────────────────────────────────────

-- If Y is a set (isSet Y), then f ~ g = ∀ x, f x ≡ g x is a proposition:
-- all proofs of f x ≡ g x are equal (since Y is a set), so all homotopies
-- are equal. This is the Mole's world for set-valued functions.

-- Proof strategy: isProp (f ~ g) follows from isSet Y by isPropΠ + isSet.
homotopy-is-prop-if-codomain-is-set :
    isSet Y → (f g : X → Y) → isProp (f ~ g)
homotopy-is-prop-if-codomain-is-set setY f g =
  isPropΠ (λ x → setY (f x) (g x))

-- If Y is a groupoid (isGroupoid Y), then f ~ g is a set:
-- any two 2-homotopies between H₁ H₂ : f ~ g are equal.

homotopy-is-set-if-codomain-is-groupoid :
    isGroupoid Y → (f g : X → Y) → isSet (f ~ g)
homotopy-is-set-if-codomain-is-groupoid grpY f g =
  isSetΠ (λ x → grpY (f x) (g x))

-- The tower continues: if Y has n-th order structure, f ~ g has (n-1)-th order.
-- This is the Mole's ledger failing: it records only level 0 (set quotient),
-- missing all higher structure.

-- ──────────────────────────────────────────────────────────────────────────
-- §2.5  Groupoid laws for homotopy composition
-- ──────────────────────────────────────────────────────────────────────────

-- Homotopies compose (homotopy-trans). The groupoid laws hold because
-- they hold pointwise, and pointwise equality is homotopy (funExt).

-- Left unit: refl · H ≡ H (pointwise, then funExt)
-- lUnit p : p ≡ refl ∙ p, so we need sym (lUnit (H x)) : refl ∙ H x ≡ H x
homotopy-left-unit : {f g : X → Y} (H : f ~ g) → homotopy-trans (homotopy-refl f) H ≡ H
homotopy-left-unit H = funExt (λ x → sym (lUnit (H x)))
  where open import BMV.Foundations.GroupoidLaws using (lUnit)

-- Right unit: H · refl ≡ H
-- rUnit p : p ≡ p ∙ refl, so we need sym (rUnit (H x)) : H x ∙ refl ≡ H x
homotopy-right-unit : {f g : X → Y} (H : f ~ g) → homotopy-trans H (homotopy-refl g) ≡ H
homotopy-right-unit H = funExt (λ x → sym (rUnit (H x)))
  where open import BMV.Foundations.GroupoidLaws using (rUnit)

-- ──────────────────────────────────────────────────────────────────────────
-- §2.6  The Mole's departure: conceding the 2-path exists
-- ──────────────────────────────────────────────────────────────────────────

-- Mole: "I concede that the object exists. I choose not to carry it."
-- In Cubical Agda, the object exists whether or not we carry it.
-- The type f ~ g is not collapsed unless Y is a set.

-- Formalising the Mole's choice: a truncated homotopy (propositional truncation)
-- This is what the Mole's ledger records.
open import BMV.HITs.PropositionalTruncation
  using (∥_∥₁; ∣_∣₁; isPropPropTrunc; rec)

-- The Mole's entry: mere existence of a homotopy
MerlyHomotopic : {A : Type ℓ} {B : Type ℓ'} (f g : A → B) → Type (ℓ-max ℓ ℓ')
MerlyHomotopic f g = ∥ f ~ g ∥₁

-- MerelyHomotopic is always a proposition (that is the point of truncation):
moleEntry-isProp : {f g : X → Y} → isProp (MerlyHomotopic f g)
moleEntry-isProp = isPropPropTrunc

-- We can forget the deformation (project into the ledger):
forgetDeformation : {f g : X → Y} → f ~ g → MerlyHomotopic f g
forgetDeformation H = ∣ H ∣₁

-- But we cannot recover it: there is no map MerlyHomotopic f g → f ~ g
-- in general (the deformation may have been genuinely discarded).

{-
  What Cubical Agda demands here:
  - The homotopy type f ~ g is NOT automatically a proposition; its
    h-level depends on the h-level of the codomain Y. If Y is a set,
    f ~ g is a proposition (the Mole's world). If Y is a groupoid,
    f ~ g is a set. The tower continues.
  - The Mole's position (all homotopies are equal) corresponds to
    propositional truncation ∥ f ~ g ∥₁, which erases the deformation.
  - Groupoid laws for homotopy composition are proved by funExt applied
    to the pointwise groupoid laws in Y — this requires funExt to be a
    theorem (the interval), not an axiom.
  - Contrast with Coq + HoTT: homotopies are proof-relevant terms of
    type ∀ x, f x = g x; h-level analysis requires explicit lemmas.
  - Contrast with Lean 4: f ~ g lives in Prop (since = lives in Prop),
    so the Mole's position is definitional — all homotopies are equal
    by proof irrelevance. The Mole is built into the type system.
-}
