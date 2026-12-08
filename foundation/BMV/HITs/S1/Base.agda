{-# OPTIONS --cubical --safe #-}
{-
  The circle, its universal cover, and ΩS¹ ≡ ℤ by encode–decode.

  Derived from Cubical.HITs.S1.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.HITs.S1.Base where

open import BMV.Foundations.Prelude
open import BMV.Foundations.GroupoidLaws
open import BMV.Foundations.HLevels
open import BMV.Foundations.Path
open import BMV.Foundations.Equiv
open import BMV.Foundations.Function
open import BMV.Foundations.Isomorphism
open import BMV.Foundations.Transport
open import BMV.Foundations.Univalence
open import BMV.Data.Nat using (ℕ ; zero ; suc)
open import BMV.Data.Int hiding (_·_)

data S¹ : Type₀ where
  base : S¹
  loop : base ≡ base

-- ΩS¹ ≡ ℤ
helix : S¹ → Type₀
helix base     = ℤ
helix (loop i) = sucPathℤ i

ΩS¹ : Type₀
ΩS¹ = base ≡ base

encode : ∀ x → base ≡ x → helix x
encode x p = subst helix p (pos zero)

winding : ΩS¹ → ℤ
winding = encode base

intLoop : ℤ → ΩS¹
intLoop (pos zero)       = refl
intLoop (pos (suc n))    = intLoop (pos n) ∙ loop
intLoop (negsuc zero)    = sym loop
intLoop (negsuc (suc n)) = intLoop (negsuc n) ∙ sym loop

decodeSquare : (n : ℤ) → PathP (λ i → base ≡ loop i) (intLoop (predℤ n)) (intLoop n)
decodeSquare (pos zero) i j    = loop (i ∨ ~ j)
decodeSquare (pos (suc n)) i j = hfill (λ k → λ { (j = i0) → base
                                                ; (j = i1) → loop k } )
                                       (inS (intLoop (pos n) j)) i
decodeSquare (negsuc n) i j = hfill (λ k → λ { (j = i0) → base
                                             ; (j = i1) → loop (~ k) })
                                    (inS (intLoop (negsuc n) j)) (~ i)

decode : (x : S¹) → helix x → base ≡ x
decode base         = intLoop
decode (loop i) y j =
  let n : ℤ
      n = unglue (i ∨ ~ i) y
  in hcomp (λ k → λ { (i = i0) → intLoop (predSuc y k) j
                    ; (i = i1) → intLoop y j
                    ; (j = i0) → base
                    ; (j = i1) → loop i })
           (decodeSquare n i j)

decodeEncode : (x : S¹) (p : base ≡ x) → decode x (encode x p) ≡ p
decodeEncode x p = J (λ y q → decode y (encode y q) ≡ q) (λ _ → refl) p

isSetΩS¹ : isSet ΩS¹
isSetΩS¹ p q r s j i =
  hcomp (λ k → λ { (i = i0) → decodeEncode base p k
                 ; (i = i1) → decodeEncode base q k
                 ; (j = i0) → decodeEncode base (r i) k
                 ; (j = i1) → decodeEncode base (s i) k })
        (decode base (isSetℤ (winding p) (winding q) (cong winding r) (cong winding s) j i))

-- This proof does not rely on rewriting hcomp with empty systems in
-- ℤ as ghcomp has been implemented!
windingℤLoop : (n : ℤ) → winding (intLoop n) ≡ n
windingℤLoop (pos zero)       = refl
windingℤLoop (pos (suc n))    = cong sucℤ (windingℤLoop (pos n))
windingℤLoop (negsuc zero)    = refl
windingℤLoop (negsuc (suc n)) = cong predℤ (windingℤLoop (negsuc n))

ΩS¹Isoℤ : Iso ΩS¹ ℤ
Iso.fun ΩS¹Isoℤ      = winding
Iso.inv ΩS¹Isoℤ      = intLoop
Iso.rightInv ΩS¹Isoℤ = windingℤLoop
Iso.leftInv ΩS¹Isoℤ  = decodeEncode base

ΩS¹≡ℤ : ΩS¹ ≡ ℤ
ΩS¹≡ℤ = isoToPath ΩS¹Isoℤ

-- intLoop and winding are group homomorphisms
private
  intLoop-sucℤ : (z : ℤ) → intLoop (sucℤ z) ≡ intLoop z ∙ loop
  intLoop-sucℤ (pos n)          = refl
  intLoop-sucℤ (negsuc zero)    = sym (lCancel loop)
  intLoop-sucℤ (negsuc (suc n)) =
      rUnit (intLoop (negsuc n))
    ∙ (λ i → intLoop (negsuc n) ∙ lCancel loop (~ i))
    ∙ assoc (intLoop (negsuc n)) (sym loop) loop

  intLoop-predℤ : (z : ℤ) → intLoop (predℤ z) ≡ intLoop z ∙ sym loop
  intLoop-predℤ (pos zero)    = lUnit (sym loop)
  intLoop-predℤ (pos (suc n)) =
      rUnit (intLoop (pos n))
    ∙ (λ i → intLoop (pos n) ∙ (rCancel loop (~ i)))
    ∙ assoc (intLoop (pos n)) loop (sym loop)
  intLoop-predℤ (negsuc n)    = refl

intLoop-hom : (a b : ℤ) → (intLoop a) ∙ (intLoop b) ≡ intLoop (a + b)
intLoop-hom a (pos zero)       = sym (rUnit (intLoop a))
intLoop-hom a (pos (suc n))    =
    assoc (intLoop a) (intLoop (pos n)) loop
  ∙ (λ i → (intLoop-hom a (pos n) i) ∙ loop)
  ∙ sym (intLoop-sucℤ (a + pos n))
intLoop-hom a (negsuc zero)    = sym (intLoop-predℤ a)
intLoop-hom a (negsuc (suc n)) =
    assoc (intLoop a) (intLoop (negsuc n)) (sym loop)
  ∙ (λ i → (intLoop-hom a (negsuc n) i) ∙ (sym loop))
  ∙ sym (intLoop-predℤ (a + negsuc n))

winding-hom : (a b : ΩS¹) → winding (a ∙ b) ≡ (winding a) + (winding b)
winding-hom a b i =
  hcomp (λ t → λ { (i = i0) → winding (decodeEncode base a t ∙ decodeEncode base b t)
                 ; (i = i1) → windingℤLoop (winding a + winding b) t })
        (winding (intLoop-hom (winding a) (winding b) i))

-- Commutativity
comm-ΩS¹ : (p q : ΩS¹) → p ∙ q ≡ q ∙ p
comm-ΩS¹ p q = sym (cong₂ (_∙_) (decodeEncode base p) (decodeEncode base q))
             ∙ intLoop-hom (winding p) (winding q)
             ∙ cong intLoop (+Comm (winding p) (winding q))
             ∙ sym (intLoop-hom (winding q) (winding p))
             ∙ (cong₂ (_∙_) (decodeEncode base q) (decodeEncode base p))

-- To prove a proposition about every point of the circle, check the base point
toPropElim : ∀ {ℓ} {B : S¹ → Type ℓ}
             → ((s : S¹) → isProp (B s))
             → B base
             → (s : S¹) → B s
toPropElim isprop b base = b
toPropElim isprop b (loop i) =
  isOfHLevel→isOfHLevelDep 1 isprop b b loop i

isSetΩx : (x : S¹) → isSet (x ≡ x)
isSetΩx = toPropElim (λ _ → isPropIsSet) isSetΩS¹

-- rotate every point of the circle once around
rotLoop : (a : S¹) → a ≡ a
rotLoop base       = loop
rotLoop (loop i) j =
  hcomp (λ k → λ { (i = i0) → loop (j ∨ ~ k)
                 ; (i = i1) → loop (j ∧ k)
                 ; (j = i0) → loop (i ∨ ~ k)
                 ; (j = i1) → loop (i ∧ k)}) base
