{-# OPTIONS --cubical --safe #-}
{-
  Isomorphic groups are equal: the structure identity principle for groups,
  derived directly from the general principle in BMV.Foundations.SIP.

  Adapted from Cubical.Algebra.Group.GroupPath in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
  The proof is new: the original builds it with reflection.
-}
module BMV.Algebra.Group.GroupPath where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Equiv
open import BMV.Foundations.HLevels
open import BMV.Foundations.Isomorphism
open import BMV.Foundations.Path
open import BMV.Foundations.SIP
open import BMV.Algebra.Group.Base
open import BMV.Algebra.Group.Morphisms
open import BMV.Algebra.Group.MorphismProperties

private
  variable
    ℓ : Level

open GroupStr
open IsGroupHom

-- What an equivalence of groups must do besides being an equivalence:
-- preserve the structure.
GroupEquivStr : StrEquiv (GroupStr {ℓ}) ℓ
GroupEquivStr A B e = IsGroupEquiv (str A) e (str B)

-- Two group structures on the *same* type are equal exactly when the identity
-- is a homomorphism between them. The equations of a group need no attention:
-- they are propositions.
module _ {X : Type ℓ} (s t : GroupStr X) where
  private
    to : IsGroupEquiv s (idEquiv X) t → s ≡ t
    to h i .1g = h .pres1 i
    to h i ._·_ x y = h .pres· x y i
    to h i .inv x = h .presinv x i
    to h i .isGroup =
      isProp→PathP (λ i → isPropIsGroup (h .pres1 i) (λ x y → h .pres· x y i) (λ x → h .presinv x i))
                   (s .isGroup) (t .isGroup) i

    from : s ≡ t → IsGroupEquiv s (idEquiv X) t
    from p .pres· x y i = p i ._·_ x y
    from p .pres1 i = p i .1g
    from p .presinv x i = p i .inv x

    to-from : (p : s ≡ t) → to (from p) ≡ p
    to-from p j i .1g = p i .1g
    to-from p j i ._·_ = p i ._·_
    to-from p j i .inv = p i .inv
    to-from p j i .isGroup =
      isProp→SquareP (λ j i → isPropIsGroup (p i .1g) (p i ._·_) (p i .inv))
                     (λ _ → s .isGroup) (λ _ → t .isGroup)
                     (λ i → to (from p) i .isGroup) (λ i → p i .isGroup) j i

    from-to : (h : IsGroupEquiv s (idEquiv X) t) → from (to h) ≡ h
    from-to h = isPropIsGroupHom (X , s) (X , t) (from (to h)) h

  groupSNS : IsGroupEquiv s (idEquiv X) t ≃ (s ≡ t)
  groupSNS = isoToEquiv (iso to from to-from from-to)

-- Hence group structures satisfy the hypothesis of the structure identity principle...
groupUnivalentStr : UnivalentStr {ℓ} GroupStr GroupEquivStr
groupUnivalentStr = SNS→UnivalentStr GroupEquivStr groupSNS

-- ...and paths between groups are the same as isomorphisms of groups.
GroupPath : (G H : Group ℓ) → GroupEquiv G H ≃ (G ≡ H)
GroupPath = SIP groupUnivalentStr

uaGroup : {G H : Group ℓ} → GroupEquiv G H → G ≡ H
uaGroup {G = G} {H = H} = equivFun (GroupPath G H)
