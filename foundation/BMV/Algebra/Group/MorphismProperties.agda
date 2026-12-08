{-# OPTIONS --cubical --safe #-}
{-
  Preserving the product is enough; identities and composites.

  Derived from Cubical.Algebra.Group.MorphismProperties in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Algebra.Group.MorphismProperties where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Function
open import BMV.Foundations.Equiv
open import BMV.Foundations.Structure
open import BMV.Algebra.Group.Base
open import BMV.Algebra.Group.Morphisms

private
  variable
    ℓ ℓ' : Level
    F G H : Group ℓ

open GroupStr
open IsGroupHom

-- The target of a homomorphism is a set, so being one is a property.
isPropIsGroupHom : (G : Group ℓ) (H : Group ℓ') {f : ⟨ G ⟩ → ⟨ H ⟩}
                 → isProp (IsGroupHom (G .snd) f (H .snd))
isPropIsGroupHom G H p q i .pres· x y =
  GroupStr.is-set (snd H) _ _ (p .pres· x y) (q .pres· x y) i
isPropIsGroupHom G H p q i .pres1 =
  GroupStr.is-set (snd H) _ _ (p .pres1) (q .pres1) i
isPropIsGroupHom G H p q i .presinv x =
  GroupStr.is-set (snd H) _ _ (p .presinv x) (q .presinv x) i

-- Preserving the product is enough: the unit and the inverses follow.
module _ {A : Type ℓ} {B : Type ℓ'} {G : GroupStr A} {f : A → B} {H : GroupStr B}
  (pres : (x y : A) → f (G ._·_ x y) ≡ H ._·_ (f x) (f y))
  where

  private
    module G = GroupStr G
    module H = GroupStr H

    -- f 1 is idempotent, and the only idempotent of a group is its unit
    f1 : f G.1g ≡ H.1g
    f1 =
      f G.1g                                        ≡⟨ sym (H.·IdR _) ⟩
      f G.1g H.· H.1g                               ≡⟨ cong (f G.1g H.·_) (sym (H.·InvR (f G.1g))) ⟩
      f G.1g H.· (f G.1g H.· H.inv (f G.1g))        ≡⟨ H.·Assoc _ _ _ ⟩
      (f G.1g H.· f G.1g) H.· H.inv (f G.1g)        ≡⟨ cong (H._· H.inv (f G.1g)) (sym (pres G.1g G.1g)) ⟩
      f (G.1g G.· G.1g) H.· H.inv (f G.1g)          ≡⟨ cong (λ a → f a H.· H.inv (f G.1g)) (G.·IdR G.1g) ⟩
      f G.1g H.· H.inv (f G.1g)                     ≡⟨ H.·InvR (f G.1g) ⟩
      H.1g                                          ∎

    -- f (inv x) is a left inverse of f x, hence the inverse
    finv : (x : A) → f (G.inv x) ≡ H.inv (f x)
    finv x =
      f (G.inv x)                                   ≡⟨ sym (H.·IdR _) ⟩
      f (G.inv x) H.· H.1g                          ≡⟨ cong (f (G.inv x) H.·_) (sym (H.·InvR (f x))) ⟩
      f (G.inv x) H.· (f x H.· H.inv (f x))         ≡⟨ H.·Assoc _ _ _ ⟩
      (f (G.inv x) H.· f x) H.· H.inv (f x)         ≡⟨ cong (H._· H.inv (f x)) (sym (pres (G.inv x) x)) ⟩
      f (G.inv x G.· x) H.· H.inv (f x)             ≡⟨ cong (λ a → f a H.· H.inv (f x)) (G.·InvL x) ⟩
      f G.1g H.· H.inv (f x)                        ≡⟨ cong (H._· H.inv (f x)) f1 ⟩
      H.1g H.· H.inv (f x)                          ≡⟨ H.·IdL _ ⟩
      H.inv (f x)                                   ∎

  makeIsGroupHom : IsGroupHom G f H
  makeIsGroupHom .pres· = pres
  makeIsGroupHom .pres1 = f1
  makeIsGroupHom .presinv = finv

isGroupHomComp : (f : GroupHom F G) → (g : GroupHom G H) → IsGroupHom (F .snd) (fst g ∘ fst f) (H .snd)
isGroupHomComp f g = makeIsGroupHom λ _ _ → cong (fst g) (f .snd .pres· _ _) ∙ (g .snd .pres· _ _)

compGroupHom : GroupHom F G → GroupHom G H → GroupHom F H
fst (compGroupHom f g) = fst g ∘ fst f
snd (compGroupHom f g) = isGroupHomComp f g

idGroupEquiv : GroupEquiv G G
fst (idGroupEquiv {G = G}) = idEquiv ⟨ G ⟩
snd idGroupEquiv = makeIsGroupHom λ _ _ → refl

compGroupEquiv : GroupEquiv F G → GroupEquiv G H → GroupEquiv F H
fst (compGroupEquiv f g) = compEquiv (fst f) (fst g)
snd (compGroupEquiv f g) = isGroupHomComp (_ , f .snd) (_ , g .snd)
