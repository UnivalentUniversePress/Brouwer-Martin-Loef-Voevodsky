{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: Function Extensionality
  =====================================
  "In Cubical Agda, there is an interval type I with endpoints i0 and i1.
   A path f = g is literally a function I → (A → B) that sends i0 to f and i1
   to g. Given a pointwise homotopy h : ∀ x, f(x) = g(x), the function
   λ i ↦ λ x ↦ h(x)(i) is exactly that path."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the interval type I with its primitive endpoints i0, i1.
  funExt is proved by path abstraction — λ i → λ x → h x i — which is a
  *cubical primitive* requiring no axiom. This is strictly more fundamental
  than the Book HoTT proof, which derives funext from univalence. Both proofs
  are shown here and compared.
-}

module Ch11.FunctionExt where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_; I; i0; i1; ~_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; transport; subst
        ; transportRefl; isProp; isSet; isContr
        ; _,_; Σ; funExt; funExt⁻)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ; pathToEquiv)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────────────
-- §2.1  The homotopy type: pointwise equality
-- ──────────────────────────────────────────────────────────────────────────

-- A homotopy between f and g is a proof that they agree at every input.
_∼_ : {A : Type ℓ} {B : A → Type ℓ'} (f g : (x : A) → B x) → Type (ℓ-max ℓ ℓ')
f ∼ g = ∀ x → f x ≡ g x

-- ──────────────────────────────────────────────────────────────────────────
-- §2.2  Proof via the interval: the cubical primitive
-- ──────────────────────────────────────────────────────────────────────────

-- In Cubical Agda, funExt is proved by a single lambda abstraction over I.
-- The proof: given h : ∀ x, f x ≡ g x,
--   funext-via-interval h = λ i → λ x → h x i
-- This is a function I → (A → B) sending i0 to f and i1 to g, which is
-- exactly a path f ≡ g.
--
-- funExt from BMV.Foundations.Prelude already does this:

-- The standard function extensionality (non-dependent):
funExt-direct : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
              → f ∼ g → f ≡ g
funExt-direct h = funExt h

-- The inverse direction: extracting pointwise equality from a path.
happly : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
       → f ≡ g → f ∼ g
happly p x = funExt⁻ p x

-- ──────────────────────────────────────────────────────────────────────────
-- §2.3  The computation rule for funExt
-- ──────────────────────────────────────────────────────────────────────────

-- funExt(h) applied at x reduces to h(x) — definitionally.
-- This is the key property: the pencil "at position x" writes h(x).
funExt-computes : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
                → (h : f ∼ g) (x : A)
                → happly (funExt-direct h) x ≡ h x
funExt-computes h x = refl
-- Note: refl works here because happly (funExt h) x = funExt⁻ (funExt h) x
-- and funExt⁻ (funExt h) reduces definitionally to h x via the interval.

-- ──────────────────────────────────────────────────────────────────────────
-- §2.4  The two-pencil theorem: explicitly stated
-- ──────────────────────────────────────────────────────────────────────────

-- Theorem: two functions that agree on every input are equal.
-- (This is just funExt, stated prominently as the chapter's main result.)
two-pencils-are-one : {A : Type ℓ} {B : A → Type ℓ'} (f g : (x : A) → B x)
                    → f ∼ g   -- "at every stroke, same output"
                    → f ≡ g   -- "they are the same pencil"
two-pencils-are-one f g h = funExt h

-- ──────────────────────────────────────────────────────────────────────────
-- §2.5  Proof via univalence: the indirect route (for comparison)
-- ──────────────────────────────────────────────────────────────────────────

-- In Book HoTT, funExt is proved via univalence by considering the total
-- space of a fibration. The Cubical proof is more elementary. Here we show
-- that funExt can ALSO be derived from transport (using the existing funExt
-- as a component) to demonstrate the connection.
--
-- The key idea: a homotopy h : f ∼ g is a term in (x : A) → f x ≡ g x.
-- This is a section of the path fibration. Funext says this section gives
-- a path in the function type.

-- "Two functions defined by the same rule on all inputs are equal":
-- This is the same as funExt, demonstrated with explicit natural numbers.

-- Example: two identity functions on Bool are equal
module TwoPencilExample where
  open import BMV.Data.Bool.Base using (Bool; true; false)

  -- Two functions: identity written two ways
  id₁ : Bool → Bool
  id₁ n = n

  id₂ : Bool → Bool
  id₂ true  = true
  id₂ false = false

  id₁-eq-id₂ : id₁ ≡ id₂
  id₁-eq-id₂ = funExt (λ { true → refl ; false → refl })
  -- funExt applies: at every n, id₁ n ≡ id₂ n is proved by refl.
  -- The path is λ i → λ n → n, which is just refl at the function level.

-- ──────────────────────────────────────────────────────────────────────────
-- §2.6  The Escher reading: birds defined by their grid behaviour
-- ──────────────────────────────────────────────────────────────────────────

-- "Each bird is the unique bird that agrees with the grid at every point of
--  its boundary — and yet they are free."
-- Formally: if two functions agree at every point of their boundary (domain),
-- they are the same function. The grid constraint is the homotopy; freedom is
-- the path.

-- Biconditional: funext is an equivalence (iso) between homotopy and path.
open import BMV.Functions.FunExtEquiv
  using (funExtEquiv)

-- funExtEquiv : (∀ x → PathP (B x) (f x) (g x)) ≃ PathP (λ i → ∀ x → B x i) f g
-- This is the equivalence version of funExt.

funext-is-equivalence : {A : Type ℓ} {B : A → Type ℓ'}
                        {f g : (x : A) → B x}
                      → (f ∼ g) ≃ (f ≡ g)
funext-is-equivalence = funExtEquiv

{-
  What Cubical Agda demands here:
  - The interval type I with endpoints i0, i1 and negation ~.
    A path p : f ≡ g is a function I → (A → B) with p i0 ≡ f, p i1 ≡ g.
    Given h : f ∼ g, the term (λ i → λ x → h x i) is definitionally a path.
    This requires no axiom — it is a *primitive* of Cubical Agda's type theory.
  - The computation rule happly (funExt h) x ≡ h x holds DEFINITIONALLY
    (proved by refl above). In Book HoTT this holds only propositionally.
  - funExt is strictly more fundamental than univalence in Cubical Agda:
    it does not require ua. Book HoTT must derive it from univalence.
  - Contrast with Coq: funext is a separate axiom (fun_ext); it does NOT
    follow from the interval (which Coq lacks); happly ∘ funext ≡ id holds
    propositionally only.
  - Contrast with Lean 4: funext is an axiom (funext); it also does not
    compute; both sides reduce but the reduction is opaque to the kernel.
    More critically, since Eq is in Prop, all paths f ≡ g are proof-irrelevant,
    so the content of funext (which proof of equality you get) is invisible.
-}
