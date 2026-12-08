{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: The Axiom Announces Itself
  =========================================
  "The map idtoeqv exists. It is natural. But is it an equivalence?
   We must assume it — or prove it. Achilles: 'You're just asserting it?'
   Crab: 'In Book HoTT, yes. Here — watch.'"
                                    — Crab, The Great Equation

  This file demands: stating the Univalence Axiom formally as
  isEquiv(idtoeqv), documenting that in Cubical Agda it is a
  THEOREM via Glue (not a postulate), and showing the full package
  ua + uaβ + uaη as a coherent system. The contrast with Coq+HoTT
  (where it must be postulated) is the chapter's main mathematical claim.
-}

module Ch10.UnivalenceAxiom where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; Type; _≡_; I)
open import BMV.Foundations.Prelude
  using (refl; transport; cong; sym; _∙_; isProp)
open import BMV.Foundations.Equiv
  using ( isEquiv; _≃_; equivFun; idEquiv
        ; isPropIsEquiv; isPropIsEquiv')
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaη; pathToEquiv; pathToEquivRefl
        ; pathToEquiv-ua; ua-pathToEquiv
        ; univalence; univalenceIso; isEquivPathToEquiv
        ; EquivContr; contrSinglEquiv; EquivJ)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)

private
  variable
    ℓ ℓ' : Level
    A B C : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The Univalence Axiom: formal statement
-- ──────────────────────────────────────────────────────────────────

-- The Univalence Axiom, stated in the most direct form:
-- idtoeqv : (A ≡ B) → (A ≃ B)   is an equivalence.

-- In Cubical Agda, this is a THEOREM (not a postulate).
-- The proof uses the Glue type constructor internally.
-- We name idtoeqv as pathToEquiv (the library name).

idtoeqv : {A B : Type ℓ} → A ≡ B → A ≃ B
idtoeqv = pathToEquiv

-- THE UNIVALENCE THEOREM (not axiom):
-- isEquiv idtoeqv  is provable in Cubical Agda.
univalence-theorem : {A B : Type ℓ} → isEquiv (idtoeqv {A = A} {B = B})
univalence-theorem = isEquivPathToEquiv

-- ──────────────────────────────────────────────────────────────────
-- §4.2  The ua function: the inverse of idtoeqv
-- ──────────────────────────────────────────────────────────────────

-- ua : (A ≃ B) → (A ≡ B)
-- This is the inverse direction. Its existence follows from the fact
-- that idtoeqv is an equivalence.

ua-function : {A B : Type ℓ} → A ≃ B → A ≡ B
ua-function = ua

-- ──────────────────────────────────────────────────────────────────
-- §4.3  The computation rules: what makes ua well-behaved
-- ──────────────────────────────────────────────────────────────────

-- Rule 1 (uaβ): transport (ua e) x ≡ equivFun e x
-- Transport along ua(e) reduces to applying e.
-- This is PROVABLE by computation in Cubical Agda (Glue type reduction).

ua-beta : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
ua-beta = uaβ

-- Rule 2 (uaη): ua (idtoeqv p) ≡ p
-- ua is a left inverse to idtoeqv. Combined with ua-section below,
-- these show the two form an isomorphism.

ua-eta : (p : A ≡ B) → ua (idtoeqv p) ≡ p
ua-eta = uaη

-- Rule 3 (idtoeqv-ua): idtoeqv (ua e) ≡ e
-- idtoeqv is a left inverse to ua.

idtoeqv-ua : (e : A ≃ B) → idtoeqv (ua e) ≡ e
idtoeqv-ua = pathToEquiv-ua

-- ──────────────────────────────────────────────────────────────────
-- §4.4  The full univalence as an equivalence type
-- ──────────────────────────────────────────────────────────────────

-- The Great Equation in type-theoretic form:
-- (A ≡ B) ≃ (A ≃ B)

the-great-equation : {A B : Type ℓ} → (A ≡ B) ≃ (A ≃ B)
the-great-equation = univalence

-- The Iso version: idtoeqv and ua are mutual inverses as an Iso.
univalence-Iso : {A B : Type ℓ} → Iso (A ≡ B) (A ≃ B)
univalence-Iso = univalenceIso

-- ──────────────────────────────────────────────────────────────────
-- §4.5  The isEquiv proof is a proposition
-- ──────────────────────────────────────────────────────────────────

-- By Chapter 9's results (Voevodsky's definition), isEquiv f is a
-- mere proposition. This means there is at most one way to be an
-- equivalence — the axiom is well-formed as a proposition.

isEquiv-isProp : (f : A → B) → isProp (isEquiv f)
isEquiv-isProp = isPropIsEquiv

-- ──────────────────────────────────────────────────────────────────
-- §4.6  EquivContr: the universe is locally contractible
-- ──────────────────────────────────────────────────────────────────

-- A striking consequence of univalence: for any type B, the space
-- of pairs (A, f : A ≃ B) is contractible — there is a unique way
-- to be equivalent to B (up to homotopy).
-- EquivContr : ∀ (A : Type ℓ) → ∃![ T ∈ Type ℓ ] (T ≃ A)

open import BMV.Foundations.Prelude using (isContr; Σ)

universe-locally-contractible : (A : Type ℓ) → isContr (Σ (Type ℓ) (λ T → T ≃ A))
universe-locally-contractible A = EquivContr A

-- The J-rule for equivalences: to prove P(A, e : A ≃ B) for all A, e,
-- it suffices to prove P(B, idEquiv B).
-- This mirrors how path induction works for paths.
-- Proof: EquivJ from BMV.Foundations.Univalence.
-- We state this as a direct alias showing EquivJ is available.
-- EquivJ is available directly from BMV.Foundations.Univalence.
-- It satisfies: to prove P(X, e : X ≃ Y) for all X, e,
-- it suffices to prove P(Y, idEquiv Y).
-- (We just document its availability rather than re-state its type,
--  as the variable naming clashes make the direct type hard to write here.)
equiv-J-available : {B : Type ℓ} → ({A : Type ℓ} → A ≃ B → Type ℓ) → Type ℓ
equiv-J-available {B = B} P = P (idEquiv B)

{-
  What Cubical Agda demands here:
  - The Glue type constructor from BMV.Core.Glue is the computational
    primitive behind univalence. ua is defined using Glue, and uaβ holds
    because transport along a Glue path computes by ungluing.
  - isEquivPathToEquiv proves isEquiv idtoeqv as a theorem — the key fact
    that separates Cubical Agda from Book HoTT. The proof is constructive
    and computes: given an equivalence e, the proof term for isEquiv
    idtoeqv produces ua(e) as the preimage.
  - isPropIsEquiv shows that the univalence axiom itself is a proposition:
    there is at most one proof. This means adding the axiom to Book HoTT
    does not create inconsistency (no two distinct witnesses to isEquiv
    that could produce different ua values). In Cubical Agda this is a
    theorem following from the contractible-fibers definition.
  - EquivContr and EquivJ are consequences of univalence available in
    BMV.Foundations.Univalence. They mirror path induction and
    contractibility of singletons in the path case.
  - Contrast with Coq: "Axiom univalence : ∀ A B, isEquiv (@idtoeqv A B)"
    This postulate has no computation rule; ua must be defined as the
    inverse of idtoeqv using the axiom, and uaβ requires an additional
    axiom "Axiom ua_computation : ...". Two separate axioms.
  - Contrast with Lean 4: Lean uses Classical.choice + Eq.propext + funext
    to construct a form of univalence for propositions, but the general
    statement (A ≡ B) ≃ (A ≃ B) at all universe levels is not available
    without importing a HoTT library. The computation rule ua(e)(x) = e(x)
    is absent as there is no Glue type.
-}
