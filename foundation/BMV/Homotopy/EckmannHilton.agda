{-# OPTIONS --cubical --safe #-}
{-
  The Eckmann–Hilton argument: 2-loops commute. Being able to slide two
  2-loops past one another needs only the unit laws one level down.

  Written for this book, on top of definitions derived from the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Homotopy.EckmannHilton where

open import BMV.Foundations.Prelude
open import BMV.Foundations.GroupoidLaws

private
  variable
    ℓ : Level
    A : Type ℓ

-- Pad α with a constant path on the right and β with one on the left. The
-- padded loops live over refl ∙ refl, and there they slide past one another.
EckmannHilton : {a : A} (α β : refl {x = a} ≡ refl) → α ∙ β ≡ β ∙ α
EckmannHilton α β i =
  comp (λ k → pad (~ k) ≡ pad (~ k))
       (λ k → λ { (i = i0) → (λ j → rUnit (α j) (~ k)) ∙ (λ j → lUnit (β j) (~ k))
                ; (i = i1) → (λ j → lUnit (β j) (~ k)) ∙ (λ j → rUnit (α j) (~ k)) })
       ((λ j → α (j ∧ ~ i) ∙ β (j ∧ i)) ∙ (λ j → α (~ i ∨ j) ∙ β (i ∨ j)))
  where
  -- the path from refl to refl ∙ refl along which everything is padded
  pad : refl ≡ refl ∙ refl
  pad = rUnit refl
