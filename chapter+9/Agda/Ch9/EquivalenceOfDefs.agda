{-
  Challenge 7: All Nine Are One
  ==============================
  "All six previous documents are arranged on the counter. Achilles sees
   they all say the same thing."
  — Round 7, The Translator's Paradox

  This file demands: the logical equivalence between all six definitions of
  equivalence developed in Challenges 1–6. Each definition implies the next
  in a chain; the chain forms a cycle, so all are logically equivalent.
  Achilles's "...Oh." moment: the nine documents say the same thing — but
  they are not the same document. Sameness and difference co-exist.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.EquivalenceOfDefs where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-max; Type; I; i0; i1; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; subst; isProp; isSet; funExt; funExt⁻
        ; transport; fromPathP; Σ; _,_; fst; snd; isContr
        ; isContr→isProp; isPropIsContr)
open import BMV.Foundations.Function
  using (idfun; _∘_)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; invIso; compIso)
open import BMV.Foundations.Equiv
  using ( _≃_; equivFun; equivProof; idEquiv; isEquiv
        ; equivCtr; equivCtrPath; isPropIsEquiv)
open import BMV.Foundations.Equiv.Base
  using (fiber; idIsEquiv)
open import BMV.Foundations.Equiv.HalfAdjoint
  using (isHAEquiv; HAEquiv; iso→HAEquiv; equiv→HAEquiv)
open import BMV.Foundations.Equiv.Properties
  using ( isPropIsHAEquiv
        ; hasSection; hasRetract
        ; isEquiv→isContrHasSection; isEquiv→isContrHasRetract)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isPropΠ2)

-- Import all prior challenge definitions
open import Ch9.QuasiInverse
  using (qinv; qinvId₁; qinvId₂)
open import Ch9.HomotopyEquiv
  using (_~_; qinv→Iso; Iso→qinv)
open import Ch9.HalfAdjoint
  using (qinv→HAEquiv; ishae-is-prop; idHAE; isHAEquiv→Equiv)
open import Ch9.BiInvertible
  using (biinv; qinv→biinv; biinv→qinv; isPropBiinv)
open import Ch9.ContractibleFibers
  using (qinv→isEquiv; isEquiv-is-prop)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Summary of all six definitions
-- ─────────────────────────────────────────────────────────────────────────────

-- For a function f : A → B, the six definitions are:
-- (1) qinv(f)    = Σ g (g∘f ~ id_A) × (f∘g ~ id_B)          [NOT a prop]
-- (2) Iso A B    = record { fun=f, inv, leftInv, rightInv }   [NOT a prop]
-- (3) HAEquiv A B = Σ f, isHAEquiv f                          [f fixed: isProp]
-- (4) isHAEquiv f = qinv + one coherence triangle             [IS a prop]
-- (5) biinv(f)   = hasSection(f) × hasRetract(f)             [IS a prop]
-- (6) isEquiv(f) = ∀ b, isContr(fib(f,b))                    [IS a prop]

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The chain of implications (one direction)
-- ─────────────────────────────────────────────────────────────────────────────

-- qinv(f) → isHAEquiv(f)
qinv→ishae : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
           → qinv f → isHAEquiv f
qinv→ishae f q = (qinv→HAEquiv f q) .snd

-- isHAEquiv(f) → biinv(f)
ishae→biinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
            → isHAEquiv f → biinv f
ishae→biinv f hae =
  let q : qinv f
      q = (isHAEquiv.g hae) , (isHAEquiv.linv hae) , (isHAEquiv.rinv hae)
  in qinv→biinv f q

-- biinv(f) → isEquiv(f)
biinv→isEquiv' : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → biinv f → isEquiv f
biinv→isEquiv' f bi = qinv→isEquiv f (biinv→qinv f bi)

-- isEquiv(f) → isHAEquiv(f)
-- (Going "backwards" in the chain: isEquiv is the Voevodsky definition,
--  and equiv→HAEquiv converts it back to a HAEquiv.)
isEquiv→ishae : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isEquiv f → isHAEquiv f
isEquiv→ishae f e = (equiv→HAEquiv (f , e)) .snd

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  The chain closes: all definitions are logically equivalent
-- ─────────────────────────────────────────────────────────────────────────────

-- qinv → ishae → biinv → isEquiv → ishae (cycle)
-- Together with the reverse: ishae → qinv (forgetting the coherence)

-- ishae(f) → qinv(f)
ishae→qinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
           → isHAEquiv f → qinv f
ishae→qinv f hae =
  (isHAEquiv.g hae) , (isHAEquiv.linv hae) , (isHAEquiv.rinv hae)

-- The equivalences between the three propositional definitions:

-- isHAEquiv(f) ↔ isEquiv(f)
ishae↔isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isHAEquiv f → isEquiv f
ishae↔isEquiv f hae = qinv→isEquiv f (ishae→qinv f hae)

-- isEquiv(f) ↔ isHAEquiv(f)
isEquiv↔ishae : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isEquiv f → isHAEquiv f
isEquiv↔ishae = isEquiv→ishae

-- biinv(f) ↔ isEquiv(f)
biinv↔isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → biinv f → isEquiv f
biinv↔isEquiv = biinv→isEquiv'

-- isEquiv(f) ↔ biinv(f)
isEquiv↔biinv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isEquiv f → biinv f
isEquiv↔biinv f e = ishae→biinv f (isEquiv→ishae f e)

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The path between the two equivalent propositions
-- ─────────────────────────────────────────────────────────────────────────────

-- Since isHAEquiv f, biinv f, and isEquiv f are all propositions,
-- and they are logically equivalent, they are actually EQUAL as types.
-- This requires funext + propExt (iff → equal for propositions).

-- propExt : isProp A → isProp B → (A → B) → (B → A) → A ≡ B
-- Available in Cubical Agda via hPropExt or propBiimpl→Equiv.

open import BMV.Foundations.Function using (idfun)
open import BMV.Foundations.Univalence using (hPropExt)

-- isHAEquiv f ≡ isEquiv f (as propositions, hence as types)
ishae≡isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → isHAEquiv f ≡ isEquiv f
ishae≡isEquiv f =
  hPropExt isPropIsHAEquiv (isPropIsEquiv f)
           (ishae↔isEquiv f)
           (isEquiv↔ishae f)

-- biinv f ≡ isEquiv f (as propositions, hence as types)
biinv≡isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
              → biinv f ≡ isEquiv f
biinv≡isEquiv f =
  hPropExt (isPropBiinv f) (isPropIsEquiv f)
           (biinv↔isEquiv f)
           (isEquiv↔biinv f)

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Achilles's "...Oh." moment
-- ─────────────────────────────────────────────────────────────────────────────

-- Achilles: "They all say the same thing."
-- Tortoise: "Yes. But they are not the same document."

-- The six definitions are logically equivalent (all imply each other).
-- But they are not DEFINITIONALLY equal — they are different types with
-- different structure. The path between them (ishae≡isEquiv, biinv≡isEquiv)
-- requires propExt, which requires univalence.

-- The types isHAEquiv f, biinv f, isEquiv f carry different amounts of data:
-- - isHAEquiv: g, linv, rinv, coherence triangle
-- - biinv: right-section, left-retract (possibly different inverses)
-- - isEquiv: contractible fibers (no explicit inverse at all)
-- They agree as propositions (any two inhabitants are equal) but their
-- *structure* as types is different.

-- This is homotopy equivalence itself: three types, all equivalent,
-- but not literally the same. The translation between them is the proof.

{-
  What Cubical Agda demands here:
  - Each of the implications requires explicit term-level witnesses, not just
    a logical argument. The chain qinv → ishae → biinv → isEquiv → ishae
    must be proved by constructing the relevant data at each step.
  - The path ishae≡isEquiv requires hPropExt (BMV.Foundations.Univalence):
    propositional extensionality, which follows from univalence. In Cubical Agda,
    univalence is a THEOREM (not an axiom), so hPropExt is proved, not postulated.
  - The cycle of implications closes: isEquiv → ishae (via equiv→HAEquiv) uses
    the contractible-fibers proof to extract a HAEquiv structure. This requires
    the foundation's equiv→HAEquiv, which is proved in BMV.Foundations.Equiv.HalfAdjoint.
  - Contrast with Coq: all implications hold; propExt requires the univalence
    AXIOM. The chain is logically equivalent but the propExt step has no
    computational content.
  - Contrast with Lean 4: all six definitions collapse to a Prop; the chain is
    trivially proved by Subsingleton.intro. The rich structure (different data in
    each definition) is erased. "All documents say the same thing" is automatic,
    not proved.
-}
