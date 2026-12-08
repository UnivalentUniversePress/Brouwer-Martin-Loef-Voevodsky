{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: Suspension
  =======================
  "The suspension of S¹ is S². The suspension of S⁰ is S¹.
   Every sphere is a HIT."
                                     — Crab, Building the Circle

  This file demands: the suspension HIT with constructors north, south,
  and merid — where merid provides a family of paths north ≡ south
  indexed by elements of A. The path constructor merid is genuinely
  1-dimensional: to map out of Susp A into B, one must provide a
  family of paths in B, not merely a set-level relation. Cubical Agda
  provides Susp natively in BMV.HITs.Susp.Base.
-}

module Ch12.Suspension where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; _,_; Σ-syntax)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso; section; retract)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.HITs.S1.Base
  using (S¹; base; loop)
open import BMV.HITs.Susp.Base
  using ( Susp; north; south; merid
        ; S¹IsoSuspBool; S¹≃SuspBool; S¹≡SuspBool)
open import BMV.Data.Bool.Base
  using (Bool)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The suspension HIT
-- ──────────────────────────────────────────────────────────────────

{-
  The suspension Susp A is specified by:
    data Susp (A : Type ℓ) : Type ℓ where
      north : Susp A                      -- north pole
      south : Susp A                      -- south pole
      merid : (a : A) → north ≡ south    -- meridians

  For each element a : A, merid a is a PATH from north to south.
  The sphere S¹ arises as Susp Bool (two meridians, looped together).
  The sphere S² arises as Susp S¹.

  The key feature: merid is a FAMILY of path constructors, indexed
  by A. Every element of A gives a separate meridian.
-}

-- ──────────────────────────────────────────────────────────────────
-- §4.2  The recursion principle
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: to map Susp A → B, give images of north and south,
-- and for each a : A a path between those images.
Susp-rec : (n s : B) → (A → n ≡ s) → Susp A → B
Susp-rec n s m north     = n
Susp-rec n s m south     = s
Susp-rec n s m (merid a i) = m a i

-- ──────────────────────────────────────────────────────────────────
-- §4.3  merid is the path constructor
-- ──────────────────────────────────────────────────────────────────

-- The path constructor merid provides a genuine family of paths:
merid-is-path-constructor : (a : A) → north {A = A} ≡ south
merid-is-path-constructor a = merid a

-- Exhibiting the dependent eliminator signature:
-- To define a section of a type family P over Susp A, one must
-- provide: a value at north, a value at south, and for each a : A
-- a PathP over (merid a) connecting the two values.
Susp-elim-sig : (P : Susp A → Type ℓ')
              → (n : P north)
              → (s : P south)
              → ((a : A) → PathP (λ i → P (merid a i)) n s)
              → (x : Susp A) → P x
Susp-elim-sig P n s m north       = n
Susp-elim-sig P n s m south       = s
Susp-elim-sig P n s m (merid a i) = m a i

-- ──────────────────────────────────────────────────────────────────
-- §4.4  The universal property of Susp A
-- ──────────────────────────────────────────────────────────────────

-- Maps Susp A → B are equivalent to a north image, south image,
-- and a family of paths in B connecting them.
-- Proof strategy: construct the iso explicitly.

Susp-universal-property : Iso (Susp A → B)
                              (Σ[ n ∈ B ] Σ[ s ∈ B ] (A → n ≡ s))
Susp-universal-property = iso to from sec ret
  where
    to : (Susp A → B) → Σ[ n ∈ B ] Σ[ s ∈ B ] (A → n ≡ s)
    to f = f north , f south , λ a → cong f (merid a)

    from : (Σ[ n ∈ B ] Σ[ s ∈ B ] (A → n ≡ s)) → Susp A → B
    from (n , s , m) = Susp-rec n s m

    sec : section to from
    sec (n , s , m) = refl

    ret : retract to from
    ret f = funExt (λ { north → refl ; south → refl
                      ; (merid a i) → refl })

-- ──────────────────────────────────────────────────────────────────
-- §4.5  S¹ ≃ Susp Bool
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: the library provides S¹IsoSuspBool directly.
-- Susp Bool has north and south poles with two meridians
-- (one for true, one for false); these assemble into a circle.

S¹-is-SuspBool : Iso S¹ (Susp Bool)
S¹-is-SuspBool = S¹IsoSuspBool

S¹≃SuspBool-witness : S¹ ≃ Susp Bool
S¹≃SuspBool-witness = S¹≃SuspBool

{-
  What Cubical Agda demands here:
  - merid is a path constructor: each merid a is a genuine north ≡ south
    in Cubical Agda's path type, so mapping out of Susp A requires
    constructing a path (or PathP for the dependent case) in the target
    for each a : A. This is a family of 1-dimensional witnesses.
  - The dependent eliminator Susp-elim-sig requires PathP over merid a
    for each a: the PathP lives over a specific meridian and cannot be
    reduced to an ordinary path in the fibre.
  - The computation rules for Susp-rec are definitional at north, south,
    and merid a i — no propositional computation lemmas needed.
  - S¹IsoSuspBool is a genuine Iso with definitional computation on
    each constructor, exploiting the fact that S¹'s loop is the
    concatenation of the two meridians true and false.
  - Contrast with Coq: Coq's HoTT library provides Suspension via
    axioms; computation at merid is propositional; the iso S¹ ≃ Susp 2
    requires explicit propositional rewrites at each step.
  - Contrast with Lean 4: Lean 4 lacks native HITs; Susp cannot be
    defined with the path constructor merid; the universal property
    in its full form is unavailable.
-}
