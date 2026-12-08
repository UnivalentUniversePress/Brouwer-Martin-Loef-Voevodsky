{-# OPTIONS --cubical --safe #-}

{-
  Challenge 3: NaturalTransformations
  =====================================
  "The naturality condition says that this local assignment is coherent: for
   every morphism f : A → B in C, the square η_B ∘ F(f) = G(f) ∘ η_A commutes.
   The two paths around the square give the same result."
                                    — Tortoise, Escher's Labyrinth (The Third Gate)

  This file demands: the categorical structure to be built from the library's
  Category and Functor types; natural transformations to be defined as the
  library's NatTrans record; and the interchange law to be proved as a genuine
  equality of natural transformations — a 2-cell in the 2-category sense —
  using makeNatTransPath and funExt rather than mere propositional assertion.
  The Mole's observation that proofs of naturality squares "can be forgotten"
  is shown to be the choice that loses the 2-cell structure.
-}

module Ch4.NaturalTransformations where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; Type)
open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; funExt; isProp; isSet)

open import BMV.Categories.Category.Base
  using (Category; _[_,_]; isUnivalent)
open import BMV.Categories.Functor.Base
  using (Functor; _∘F_)
open BMV.Categories.Functor.Base.Functor
  using (F-ob; F-hom; F-id; F-seq)
open import BMV.Categories.NaturalTransformation.Base
  using ( NatTrans; _⇒_; _⟦_⟧
        ; idTrans; seqTrans; compTrans
        ; _●ᵛ_; whiskerTrans; _∘ˡ_; _∘ʳ_
        ; makeNatTransPath)

private
  variable
    ℓC ℓC' ℓD ℓD' ℓE ℓE' ℓB ℓB' : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §3.1  Categories and functors: the categorical face of topology
-- ──────────────────────────────────────────────────────────────────────────

-- A category C has objects (C .ob) and morphisms (C [ x , y ]).
-- A functor F : C → D sends objects and morphisms, preserving composition.
-- These live in the library; we use them directly.

-- ──────────────────────────────────────────────────────────────────────────
-- §3.2  Natural transformations: the categorical homotopy
-- ──────────────────────────────────────────────────────────────────────────

-- A natural transformation η : F ⇒ G assigns to each object A a morphism
-- η ⟦ A ⟧ : F .F-ob A → G .F-ob A, satisfying the naturality square.

-- The Mole's position: NatTrans is just a morphism in the functor category.
-- He is right — but the morphism is a record with structure.

-- ──────────────────────────────────────────────────────────────────────────
-- §3.3  Vertical composition
-- ──────────────────────────────────────────────────────────────────────────

-- _●ᵛ_ : F ⇒ G → G ⇒ H → F ⇒ H  (seqTrans order)
-- Component: (η ●ᵛ μ) ⟦ x ⟧ = (η ⟦ x ⟧) ⋆ (μ ⟦ x ⟧) in D

vcomp : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
        {F G H : Functor C D}
        → F ⇒ G → G ⇒ H → F ⇒ H
vcomp η μ = η ●ᵛ μ

-- ──────────────────────────────────────────────────────────────────────────
-- §3.4  Horizontal composition (Godement product / whiskerTrans)
-- ──────────────────────────────────────────────────────────────────────────

-- whiskerTrans β α : G ∘F F ⇒ G' ∘F F'
-- where β : G ⇒ G' (outer) and α : F ⇒ F' (inner).
-- Component: (whiskerTrans β α) ⟦ x ⟧ = (β ⟦ F' .F-ob x ⟧) ⋆ (G .F-hom (α ⟦ x ⟧))
-- (or equivalently with the other factoring — they are equal by naturality).

-- ──────────────────────────────────────────────────────────────────────────
-- §3.5  Left and right whiskering and their interaction
-- ──────────────────────────────────────────────────────────────────────────

-- Left whiskering: (α ∘ˡ F) ⟦ x ⟧ = α ⟦ F .F-ob x ⟧
-- Right whiskering: (K ∘ʳ α) ⟦ x ⟧ = K .F-hom (α ⟦ x ⟧)

-- Both are definable from whiskerTrans.
-- The interchange law states that vertical and horizontal composition commute.

-- Left whiskering respects vertical composition (definitionally):
lwhisker-vcomp :
    {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
    {F : Functor B C}
    {G G' G'' : Functor C D}
    (α : G ⇒ G') (β : G' ⇒ G'')
    → (α ●ᵛ β) ∘ˡ F ≡ (α ∘ˡ F) ●ᵛ (β ∘ˡ F)
lwhisker-vcomp α β = makeNatTransPath refl

-- Right whiskering respects vertical composition (via F-seq):
rwhisker-vcomp :
    {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
    {F F' F'' : Functor B C}
    (K : Functor C D)
    (α : F ⇒ F') (β : F' ⇒ F'')
    → K ∘ʳ (α ●ᵛ β) ≡ (K ∘ʳ α) ●ᵛ (K ∘ʳ β)
rwhisker-vcomp K α β =
  -- Component: K .F-hom ((α ⟦ x ⟧) ⋆ (β ⟦ x ⟧))
  --            = (K .F-hom (α ⟦ x ⟧)) ⋆ (K .F-hom (β ⟦ x ⟧))
  -- by F-seq. Then makeNatTransPath finishes.
  makeNatTransPath (funExt (λ x → K .F-seq (α ⟦ x ⟧) (β ⟦ x ⟧)))

-- ──────────────────────────────────────────────────────────────────────────
-- §3.6  The 2-cell is a genuine term
-- ──────────────────────────────────────────────────────────────────────────

-- The Mole writes "2-path?" in his ledger with a question mark.
-- The proofs lwhisker-vcomp and rwhisker-vcomp are concrete terms
-- of type (some NatTrans) ≡ (some NatTrans).
-- They are 2-cells: paths between natural transformations.

-- Two different proofs of rwhisker-vcomp would both have the same type.
-- Whether they are equal requires a 3-path.
-- The Mole's ledger records only "rwhisker-vcomp holds" — not the proof.

-- ──────────────────────────────────────────────────────────────────────────
-- §3.7  Equality of natural transformations reduces to component equality
-- ──────────────────────────────────────────────────────────────────────────

-- The Tortoise: "The collection step — assembling pointwise equalities into
-- a global equality — is function extensionality."
-- makeNatTransPath handles this: from (N-ob α ≡ N-ob β) deduce α ≡ β.

natTransEq : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
             {F G : Functor C D}
             (α β : F ⇒ G)
             → ((x : _) → α ⟦ x ⟧ ≡ β ⟦ x ⟧)
             → α ≡ β
natTransEq α β h = makeNatTransPath (funExt h)

natTransEq⁻ : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
              {F G : Functor C D}
              (α β : F ⇒ G)
              → α ≡ β
              → (x : _) → α ⟦ x ⟧ ≡ β ⟦ x ⟧
natTransEq⁻ α β p x = cong (_⟦ x ⟧) p

-- ──────────────────────────────────────────────────────────────────────────
-- §3.8  The Mole's departure formalised
-- ──────────────────────────────────────────────────────────────────────────

-- The Mole concedes "the object exists" — the 2-cell (lwhisker-vcomp etc.)
-- are genuine terms — but "chooses not to carry it."
-- In the categorical language: he records only the nat-trans equality as
-- a proposition, not its proof.

-- Propositional truncation of the path between natural transformations:
open import BMV.HITs.PropositionalTruncation
  using (∥_∥₁; ∣_∣₁; isPropPropTrunc)

-- The Mole's ledger entry for rwhisker-vcomp:
MoleLedger : {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
             {F F' F'' : Functor B C}
             (K : Functor C D) (α : F ⇒ F') (β : F' ⇒ F'')
             → ∥ K ∘ʳ (α ●ᵛ β) ≡ (K ∘ʳ α) ●ᵛ (K ∘ʳ β) ∥₁
MoleLedger K α β = ∣ rwhisker-vcomp K α β ∣₁

-- The ledger entry is a proposition (by the design of truncation):
mole-ledger-isProp : {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
                     {F F' F'' : Functor B C}
                     (K : Functor C D) (α : F ⇒ F') (β : F' ⇒ F'')
                     → isProp (∥ K ∘ʳ (α ●ᵛ β) ≡ (K ∘ʳ α) ●ᵛ (K ∘ʳ β) ∥₁)
mole-ledger-isProp K α β = isPropPropTrunc

{-
  What Cubical Agda demands here:
  - Natural transformations are records; makeNatTransPath reduces equality
    to equality of the N-ob component, which then uses funExt on the
    component function. This is proof-relevant: the proof IS the funExt term.
  - lwhisker-vcomp holds definitionally (makeNatTransPath refl) because
    left whiskering distributes over vertical composition by construction.
  - rwhisker-vcomp requires F-seq (functor composition law), producing a
    genuine non-trivial path term at each component.
  - Both proofs are genuine 2-cells: paths between natural transformations.
    Two proofs of the same equality statement would be two elements of the
    same type; their equality requires a 3-path (a path between paths).
  - Contrast with Coq + HoTT: naturality proofs are proof-relevant terms;
    the interchange law requires explicit tactic rewrites on the naturality
    squares. The proof exists as a term but computation requires more axioms.
  - Contrast with Lean 4: Eq lives in Prop; makeNatTransPath and all
    equality proofs are trivially equal by proof irrelevance. The Mole's
    truncation is automatic: all 2-cells are erased. The tower is flat.
-}
