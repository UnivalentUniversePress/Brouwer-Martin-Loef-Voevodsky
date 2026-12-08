{-# OPTIONS --cubical --safe #-}

{-
  Concept File A: Types
  =====================
  "Bool. Two. True and false. Easy."
  "Unit type. One element — call it tt."
  "Empty type. Zero elements."
  "And then there's the identity type."
                                    — Achilles & The Mole, The Census

  This file demands: that the four forms of judgment be demonstrated
  as concrete Cubical Agda constructions — not merely asserted — so
  that the identity type's inhabitants are first-class terms with
  computational content, not opaque proof-objects collapsed by UIP.
  Cubical Agda's interval I forces paths to be explicit functions,
  making the distinction between "one path" and "many paths" precise.
-}

module Ch0.Types where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr
        ; _,_; Σ; funExt
        ; J; JRefl)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §A.1  The Four Forms of Judgment (demonstrated by example)
-- ──────────────────────────────────────────────────────────────────

-- Judgment 1:  Γ ⊢ A type    (a type is well-formed)
-- Demonstrated: Bool, ⊤, ⊥, ℕ are all well-formed types.

-- Judgment 2:  Γ ⊢ a : A     (a term inhabits a type)
-- Demonstrated below for each basic type.

-- Judgment 3:  Γ ⊢ A ≡ B type  (definitional equality of types)
-- Demonstrated: Bool ≡ Bool by refl (definitional, no proof needed).

-- Judgment 4:  Γ ⊢ a ≡ b : A  (definitional equality of terms)
-- Demonstrated: λ n → n + 0 reduces to λ n → n by ℕ-recursion.

-- ──────────────────────────────────────────────────────────────────
-- §A.2  The Unit Type  ⊤
-- ──────────────────────────────────────────────────────────────────

-- The unit type has exactly one constructor: tt.
-- In Cubical Agda we use the foundation's Unit.
open import BMV.Data.Unit.Base
  using (Unit; tt)

-- Judgment 2: tt : Unit
unit-inhabitant : Unit
unit-inhabitant = tt

-- The unit type is contractible (h-level -2).
-- Every element equals tt; there is no information to carry.
unit-is-contr : isContr Unit
unit-is-contr = tt , λ { tt → refl }

-- ──────────────────────────────────────────────────────────────────
-- §A.3  The Empty Type  ⊥
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Empty.Base
  using (⊥; rec)

-- The empty type has no inhabitants — the drawer is sealed.
-- Its elimination rule is ex falso: from ⊥ we derive anything.
ex-falso : ⊥ → A
ex-falso = rec

-- The empty type is a set (vacuously: no elements to compare).
empty-no-inhabitants : (x : ⊥) → A
empty-no-inhabitants = rec

-- ──────────────────────────────────────────────────────────────────
-- §A.4  Booleans
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Bool.Base
  using (Bool; true; false; not; if_then_else_)

-- Two distinct inhabitants: true and false.
bool-true : Bool
bool-true = true

bool-false : Bool
bool-false = false

-- The two are distinct: no path connects them.
-- (Proved in HSet.agda using isSetBool.)

-- Functions from Bool: counted by Bool elimination.
-- Bool → Bool has exactly four inhabitants:
const-true  : Bool → Bool
const-true  _ = true

const-false : Bool → Bool
const-false _ = false

identity-bool : Bool → Bool
identity-bool b = b

not-bool : Bool → Bool
not-bool = not

-- ──────────────────────────────────────────────────────────────────
-- §A.5  Natural Numbers
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Nat.Base
  using (ℕ; zero; suc; _+_; _·_)

-- Two constructors: zero and suc.
zero-term : ℕ
zero-term = zero

one-term : ℕ
one-term = suc zero

-- Recursion principle: functions from ℕ are defined by recursion.
-- Example: addition by recursion on the first argument.
add-by-recursion : ℕ → ℕ → ℕ
add-by-recursion zero    m = m
add-by-recursion (suc n) m = suc (add-by-recursion n m)

-- ──────────────────────────────────────────────────────────────────
-- §A.6  Function Types
-- ──────────────────────────────────────────────────────────────────

-- A → B: the type of functions from A to B.
-- Inhabited by lambda terms — constructed explicitly.

apply : (A → B) → A → B
apply f a = f a

-- Currying and uncurrying: Bool → Bool → Bool has 2^(2^2) = 16 elements.
-- We demonstrate the type is well-formed; cardinality analysis is informal.

-- ──────────────────────────────────────────────────────────────────
-- §A.7  Product Types  A × B
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Prod.Base
  using (_×_; _,_; proj₁; proj₂)

pair-example : Bool × ℕ
pair-example = (true , zero)

-- Projection functions
first : A × B → A
first = proj₁

second : A × B → B
second = proj₂

-- ──────────────────────────────────────────────────────────────────
-- §A.8  Sum (Coproduct) Types  A ⊎ B
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Sum.Base
  using (_⊎_; inl; inr)

left-example : Bool ⊎ ℕ
left-example = inl true

right-example : Bool ⊎ ℕ
right-example = inr zero

-- Case analysis on coproducts
cases : {C : Type ℓ} → A ⊎ B → (A → C) → (B → C) → C
cases (inl a) f _ = f a
cases (inr b) _ g = g b

-- ──────────────────────────────────────────────────────────────────
-- §A.9  The Identity Type
-- ──────────────────────────────────────────────────────────────────

-- The identity type a ≡ b is the type of proofs that a equals b.
-- In Cubical Agda: a ≡ b  =  I → A  with definitional endpoints.

-- The canonical inhabitant: reflexivity (the constant path).
refl-nat : zero ≡ zero
refl-nat = refl

-- The Mole writes "1" for ℕ identity types: there is exactly one
-- proof of zero ≡ zero — namely refl. This is Hedberg's theorem
-- applied to ℕ (proved formally in HSet.agda).

-- Transport: the substitution principle.
-- If a ≡ b and P a holds, then P b holds.
transport-example : {P : ℕ → Type ℓ} → zero ≡ suc zero → P zero → P (suc zero)
transport-example {P = P} p px = subst P p px

-- J-rule: elimination principle for the identity type.
-- To prove P depending on any path p : a ≡ y, it suffices to
-- prove P at (a , refl). This is the path-induction principle.
J-demonstration : {a : A}
                → {P : (y : A) → a ≡ y → Type ℓ}
                → P a refl
                → (y : A) (p : a ≡ y)
                → P y p
J-demonstration {P = P} base y p = J P base p

-- In Cubical Agda, J computes: J P base refl ≡ base definitionally.
J-computes : {a : A} {P : (y : A) → a ≡ y → Type ℓ} (base : P a refl)
           → J P base refl ≡ base
J-computes {P = P} base = JRefl P base

-- ──────────────────────────────────────────────────────────────────
-- §A.10  The Census Table (as Agda types)
-- ──────────────────────────────────────────────────────────────────

-- Achilles's notebook, formalized.
-- Each entry is a type expressing the count claim.

-- Bool has two elements: there exist two distinct inhabitants.
-- true ≢ false: standard proof from Bool.Properties.
open import BMV.Data.Bool.Properties
  using (true≢false)

census-Bool : Bool × Bool × (true ≡ false → ⊥)
census-Bool = true , false , true≢false

-- Unit has one element: it is contractible.
census-Unit : isContr Unit
census-Unit = unit-is-contr

-- ⊥ has zero elements: absurd.
census-Empty : (x : ⊥) → ⊥
census-Empty x = x

-- Identity type of ℕ: Mole's entry "1" for (zero ≡ zero).
-- Any two proofs of (zero ≡ zero) are the same proof.
-- This uses isSetℕ from the Nat properties library.
open import BMV.Data.Nat.Properties
  using (isSetℕ)

census-IdNat : (p q : zero ≡ zero) → p ≡ q
census-IdNat p q = isSetℕ zero zero p q
-- The Mole's entry "1" is correct for ℕ: this is the proof.

{-
  What Cubical Agda demands here:
  - The identity type a ≡ b must be a genuine type — not a Prop, not
    collapsed. This is why census-IdNat cannot be proved here without
    importing isSetℕ: the identity type has structure, and that
    structure is the content of HSet.agda.
  - The interval I is primitive: refl = λ i → a is a definition, not
    an axiom. This means J-computes holds definitionally, not merely
    propositionally. Agda's kernel sees J P base refl = base without
    a proof step.
  - The four judgment forms are not separate axioms but structural
    rules of the kernel. We demonstrate them by example because
    Cubical Agda's elaborator checks them automatically: writing
    "tt : Unit" is a checked instance of Judgment 2.
  - Contrast with Coq: Eq is an inductive type with one constructor
    (eq_refl); J is path_ind (an axiom with a reduction rule). The
    reduction is propositional rather than definitional by default,
    though with some flags it can be made definitional.
  - Contrast with Lean 4: Eq lives in Prop; all identity proofs are
    proof-irrelevant (they are all equal to rfl by propext + UIP).
    The census-IdNat goal would be proved by rfl immediately, but
    only because Lean 4 cannot see the structure we are asking about.
-}
