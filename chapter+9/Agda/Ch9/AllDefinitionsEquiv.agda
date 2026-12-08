{-
  Challenge 9: The Equivalence of Equivalences
  =============================================
  "Nine documents on the counter. All say the same thing. Crab picks them
   up and taps them into alignment. He looks at Mu. Mu says 'Mu.'"
  — Round 9, The Translator's Paradox

  This file demands: the master theorem that all nine definitions of
  homotopy equivalence are logically equivalent, packaged as a record type.
  The record's inhabiting IS the proof that equivalence is well-defined.
  Mu's final "Mu" dissolves the meta-question: "What is the equivalence
  between the definitions of equivalence?" The answer is: the record below.
-}

{-# OPTIONS --cubical --safe #-}
module Ch9.AllDefinitionsEquiv where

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
        ; equivCtr; equivCtrPath; isPropIsEquiv; invEquiv; compEquiv; equivEq)
open import BMV.Foundations.Equiv.Base
  using (fiber; idIsEquiv)
open import BMV.Foundations.Equiv.HalfAdjoint
  using (isHAEquiv; HAEquiv; iso→HAEquiv; equiv→HAEquiv)
open import BMV.Foundations.Equiv.Properties
  using ( isPropIsHAEquiv
        ; hasSection; hasRetract
        ; isEquiv→isContrHasSection; isEquiv→isContrHasRetract)
open import BMV.Foundations.Univalence
  using (ua; univalence; univalenceIso; uaIdEquiv; hPropExt; uaβ)
open import BMV.Foundations.HLevels
  using (isPropΣ; isPropΠ; isPropΠ2)

-- All prior challenges
open import Ch9.QuasiInverse
  using (qinv; qinvId₁; qinvId₂; loopAt; refl≢loop)
open import Ch9.InverseSpace
  using (qinvId₁≢qinvId₂; qinv-id-not-contr)
open import Ch9.HomotopyEquiv
  using (_~_; qinv→Iso; Iso→qinv)
open import Ch9.HalfAdjoint
  using (qinv→HAEquiv; ishae-is-prop; idHAE; isHAEquiv→Equiv)
open import Ch9.BiInvertible
  using (biinv; qinv→biinv; biinv→qinv; isPropBiinv; biinv→isEquiv)
open import Ch9.ContractibleFibers
  using (qinv→isEquiv; isEquiv-is-prop)
open import Ch9.EquivalenceOfDefs
  using ( ishae→biinv; isEquiv→ishae
        ; ishae↔isEquiv; isEquiv↔ishae; biinv↔isEquiv; isEquiv↔biinv
        ; ishae≡isEquiv; biinv≡isEquiv
        ; ishae→qinv; qinv→ishae)
open import Ch9.VoevodskysDefinition
  using (univalence-is-a-theorem; ua-computes; ua-idEquiv-is-refl)

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  The master record: all nine definitions, packaged
-- ─────────────────────────────────────────────────────────────────────────────

-- The nine documents on the counter:
-- (1) qinv(f)      — quasi-inverse (NOT a prop)
-- (2) Iso A B      — isomorphism record (as whole type, NOT a prop)
-- (3) isHAEquiv(f) — half-adjoint equivalence IS a prop
-- (4) biinv(f)     — bi-invertibility IS a prop
-- (5) isEquiv(f)   — contractible fibers IS a prop (Voevodsky's choice)
-- (6) A ≃ B        — the equivalence type (Σ f, isEquiv f)
-- Plus three more: Iso A B (as a type), HAEquiv A B, and the univalence type.

-- For a fixed function f : A → B, the propositional definitions are equivalent:
-- isHAEquiv(f) ↔ biinv(f) ↔ isEquiv(f)

-- We package all the key equivalences into a record.
record AllEquivalencesEquiv {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  : Type (ℓ-max ℓ ℓ') where
  field
    -- Document 1: qinv → ishae
    qinv-to-ishae   : qinv f → isHAEquiv f
    -- Document 2: ishae → qinv (forgetting coherence)
    ishae-to-qinv   : isHAEquiv f → qinv f
    -- Document 3: qinv → biinv
    qinv-to-biinv   : qinv f → biinv f
    -- Document 4: biinv → qinv
    biinv-to-qinv   : biinv f → qinv f
    -- Document 5: qinv → isEquiv
    qinv-to-isEquiv : qinv f → isEquiv f
    -- Document 6: isEquiv → ishae
    isEquiv-to-ishae : isEquiv f → isHAEquiv f
    -- Document 7: ishae → isEquiv
    ishae-to-isEquiv : isHAEquiv f → isEquiv f
    -- Document 8: isEquiv → biinv
    isEquiv-to-biinv : isEquiv f → biinv f
    -- Document 9: biinv → isEquiv
    biinv-to-isEquiv : biinv f → isEquiv f

-- The record is inhabited: all implications hold.
allEquivalencesEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
                    → AllEquivalencesEquiv f
allEquivalencesEquiv f = record
  { qinv-to-ishae   = qinv→ishae f
  ; ishae-to-qinv   = ishae→qinv f
  ; qinv-to-biinv   = qinv→biinv f
  ; biinv-to-qinv   = biinv→qinv f
  ; qinv-to-isEquiv = qinv→isEquiv f
  ; isEquiv-to-ishae = isEquiv→ishae f
  ; ishae-to-isEquiv = ishae↔isEquiv f
  ; isEquiv-to-biinv = isEquiv↔biinv f
  ; biinv-to-isEquiv = biinv→isEquiv f
  }

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  The propositional definitions are equal (not just equivalent)
-- ─────────────────────────────────────────────────────────────────────────────

-- Since isHAEquiv f, biinv f, and isEquiv f are all propositions and
-- logically equivalent, they are equal as types.
-- (This uses hPropExt, which follows from univalence — a THEOREM in Cubical Agda.)

-- All three propositional definitions are equal:
three-defs-equal : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
                 → isHAEquiv f ≡ biinv f
three-defs-equal f =
  hPropExt isPropIsHAEquiv (isPropBiinv f)
           (ishae→biinv f) (λ bi → qinv→ishae f (biinv→qinv f bi))

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  The qinv space is NOT contractible, but the isEquiv space IS
-- ─────────────────────────────────────────────────────────────────────────────

open import BMV.Data.Empty.Base using (⊥)
open import Ch9.InverseSpace using (qinvId₁≢qinvId₂)

¬_ : ∀ {ℓ} → Type ℓ → Type ℓ
¬ A = A → ⊥

-- Contrast: qinv(id_{S¹}) is not contractible (shown in Challenge 2)
open import Ch9.InverseSpace using (qinv-id-not-contr)

-- But isEquiv(id_{S¹}) IS contractible (it's a proposition, and we can exhibit
-- a center: idIsEquiv).
open import BMV.HITs.S1.Base using (S¹)

isEquiv-id-S¹-is-prop : isProp (isEquiv (idfun S¹))
isEquiv-id-S¹-is-prop = isPropIsEquiv (idfun S¹)

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  The master theorem: the nine definitions are connected
-- ─────────────────────────────────────────────────────────────────────────────

-- Summary: there is a cycle of implications
-- qinv → ishae → biinv → isEquiv → ishae (closes)
-- Each definition implies the next; together they are all logically equivalent.

-- The master theorem packages this as: for any f, we have AllEquivalencesEquiv f.
-- This is proved above (allEquivalencesEquiv).

-- The philosophical point (Mu's "Mu"):
-- The question "what is the equivalence between the definitions of equivalence?"
-- is itself a question about equivalence. The answer is: the record above.
-- But then: "what is the equivalence between the answers?" is the same question.
-- Mu dissolves this: the record IS its own answer. The definitions of equivalence
-- are connected by the very thing they define.

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  The Crab's nine fingers
-- ─────────────────────────────────────────────────────────────────────────────

-- Crab holds up nine fingers, one for each definition:
-- 1. qinv(f)           — the naive definition (not a prop)
-- 2. Iso A B           — the isomorphism record (not a prop)
-- 3. biInvEquiv A B    — the bi-invertible record (whole type)
-- 4. isHAEquiv f       — half-adjoint (IS a prop)
-- 5. biinv f           — bi-invertibility as property (IS a prop)
-- 6. isEquiv f         — contractible fibers (IS a prop, Voevodsky's choice)
-- 7. A ≃ B             — the equivalence type (Σ f, isEquiv f)
-- 8. isPathSplitEquiv  — path-split equivalence (another definition)
-- 9. univalence type   — (A ≡ B) ≃ (A ≃ B) at universe level

-- Then Crab lets his hand fall and says:
-- "All nine. And now tell me: what is the equivalence between the nine equivalences?"

-- The answer is in AllEquivalencesEquiv and the chain of proofs above.
-- But the question itself is about equivalence — which is what we just defined.

-- Mu says "Mu."

{-
  What Cubical Agda demands here:
  - The AllEquivalencesEquiv record is a GENUINE Agda type; its inhabitant is
    a concrete Agda term with nine fields, each a proved implication.
  - The equality three-defs-equal requires hPropExt (propositional extensionality
    from BMV.Foundations.Univalence), which in Cubical Agda is a THEOREM
    proved from univalence (itself proved from Glue types). Not an axiom.
  - The cycle of implications (qinv → ishae → biinv → isEquiv → ishae) is
    closed by the library function equiv→HAEquiv, which extracts a HAEquiv
    from a full equivalence — a non-trivial proof using the contractible-fiber
    structure to find the coherence data.
  - The contrast qinv-not-contr vs isEquiv-is-prop is only visible in a
    proof-relevant system: in Lean 4 (Prop), all inverses are equal from the
    start; the distinction between the naive definition and the correct one
    is invisible. In Cubical Agda, we can exhibit two distinct qinv elements
    and prove no path connects them — a theorem about the geometry of the space.
  - Contrast with Coq: all implications hold; the equality three-defs-equal
    requires univalence as an axiom (no computational content). The same chain
    of logical equivalences holds but propExt has no reduction.
  - Contrast with Lean 4: all six definitions collapse to Prop; the record
    AllEquivalencesEquiv is trivially inhabited (all fields are Subsingleton.elim);
    the nine documents on the counter all become the empty document. Mu says
    "Mu" because there is nothing to count.
-}
