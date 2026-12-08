{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: SIP for Groups
  ============================
  "If f : G ≃ H is an equivalence of underlying types and f preserves the
   operation, the unit, and inverses — if f is a group isomorphism — then
   G = H as groups. Welcome to univalence for groups. The Structure Identity
   Principle."
                                           — Tortoise, The Mathematician's Dream

  This file demands: the GroupPath theorem from BMV.Algebra.Group.GroupPath,
  which is the SIP instantiated for the group structure. The key insight is that
  group axioms are mere propositions, so transport carries them for free. The
  main work is showing that the operations (multiplication, unit, inverse) are
  transported correctly via uaβ.
-}

module Ch11.SIPGroups where

open import BMV.Core.Primitives
  using (Level; ℓ-zero; ℓ-suc; ℓ-max; _≡_)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; cong; transport; subst; funExt
        ; isProp; isSet; _,_; Σ; fst; snd)
open import BMV.Foundations.Equiv
  using (_≃_; equivFun; invEq; idEquiv; isEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.Algebra.Group.Base
  using (Group; GroupStr; IsGroup; makeGroup)
open import BMV.Algebra.Group.Morphisms
  using (GroupEquiv; IsGroupEquiv; GroupHom; IsGroupHom)
open import BMV.Algebra.Group.GroupPath
  using (GroupPath; uaGroup)
open import BMV.Algebra.Group.MorphismProperties
  using (idGroupEquiv; compGroupEquiv; isPropIsGroupHom)

private
  variable
    ℓ : Level

-- ──────────────────────────────────────────────────────────────────────────
-- §6.1  Groups: the structure
-- ──────────────────────────────────────────────────────────────────────────

-- A group in the foundation is a Σ-type: (carrier type, group structure).
-- The GroupStr record packages: 1g, _·_, inv, and the IsGroup axioms.
-- The IsGroup record packages: associativity, unit laws, inverse laws.
-- All axioms are mere propositions (groups have a set as carrier).

-- Record the group type for reference:
-- Group ℓ = Σ (Type ℓ) GroupStr
-- GroupStr A = { 1g : A; _·_ : A → A → A; inv : A → A; isGroup : IsGroup 1g _·_ inv }

-- ──────────────────────────────────────────────────────────────────────────
-- §6.2  Group equivalences: the notion of isomorphism
-- ──────────────────────────────────────────────────────────────────────────

-- A group equivalence G ≃ₗ H consists of:
-- - an equivalence e : ⟨G⟩ ≃ ⟨H⟩ of carrier types
-- - a proof that e is a group homomorphism (preserves multiplication)
-- In the library: GroupEquiv G H = Σ (⟨G⟩ ≃ ⟨H⟩) (IsGroupEquiv (G.snd) _ (H.snd))
-- IsGroupEquiv G e H = IsGroupHom G (e.fst) H  (just a record with pres·)

-- Extract the underlying equivalence:
group-equiv-underlying : {G H : Group ℓ} → GroupEquiv G H → fst G ≃ fst H
group-equiv-underlying e = fst e

-- Extract the homomorphism property:
group-equiv-is-hom : {G H : Group ℓ} (e : GroupEquiv G H)
                   → IsGroupHom (G .snd) (equivFun (fst e)) (H .snd)
group-equiv-is-hom e = snd e

-- ──────────────────────────────────────────────────────────────────────────
-- §6.3  The SIP for groups: the main theorem
-- ──────────────────────────────────────────────────────────────────────────

-- The Structure Identity Principle for groups:
-- Two groups are equal iff there exists a group isomorphism (equivalence) between them.
--
-- Formally: GroupEquiv G H ≃ (G ≡ H)
-- This is GroupPath from BMV.Algebra.Group.GroupPath.

-- The equivalence:
group-SIP : (G H : Group ℓ) → GroupEquiv G H ≃ (G ≡ H)
group-SIP G H = GroupPath G H

-- The "if" direction: a group isomorphism gives a path.
group-iso-to-path : {G H : Group ℓ} → GroupEquiv G H → G ≡ H
group-iso-to-path e = uaGroup e

-- The "only if" direction: a path gives a group isomorphism.
group-path-to-iso : {G H : Group ℓ} → G ≡ H → GroupEquiv G H
group-path-to-iso {G = G} {H} p = invEq (GroupPath G H) p

-- ──────────────────────────────────────────────────────────────────────────
-- §6.4  Why axioms transport for free: the key observation
-- ──────────────────────────────────────────────────────────────────────────

-- The reason group axioms transport automatically: they are mere propositions.
-- For a fixed carrier, operation, unit, and inversion, there is AT MOST ONE
-- proof of associativity, unit laws, and inverse laws.
-- Therefore: if G and H have isomorphic operations, the transported axiom proof
-- equals the target axiom proof — because there is only one to pick.
--
-- This is the mathematical content of the dialogue:
-- "Axioms are propositions. Being associative is a mere proposition."

-- Record that IsGroup is propositional (follows from its axioms being in a Set):
-- (We cannot easily prove this from scratch here without more setup,
--  but the library uses it internally in GroupPath.)

-- ──────────────────────────────────────────────────────────────────────────
-- §6.5  The organigram example: same structure, different labels
-- ──────────────────────────────────────────────────────────────────────────

-- The dialogue: two institutions with the same organigram (same group structure)
-- are the same institution. We demonstrate with the trivial group.

module OrganigramExample where
  open import BMV.Algebra.Group.Instances.Unit
    using (UnitGroup; UnitGroup₀)
  open import BMV.Algebra.Group.MorphismProperties
    using (idGroupEquiv)

  -- Two "institutions" — both the trivial group
  Institution₁ : Group ℓ-zero
  Institution₁ = UnitGroup₀

  Institution₂ : Group ℓ-zero
  Institution₂ = UnitGroup₀

  -- They are equal by the identity group equivalence:
  same-institution : Institution₁ ≡ Institution₂
  same-institution = uaGroup idGroupEquiv

  -- (uaGroup idGroupEquiv = refl in this case, but the proof goes through
  --  the SIP mechanism: construct the group equivalence, apply uaGroup.)

-- ──────────────────────────────────────────────────────────────────────────
-- §6.6  The "only-if" direction: equal groups have a canonical isomorphism
-- ──────────────────────────────────────────────────────────────────────────

-- If G = H as groups (as elements of Group ℓ), then there is a group
-- isomorphism between them — namely, the one extracted from the path.

equal-groups-have-iso : {G H : Group ℓ} → G ≡ H → GroupEquiv G H
equal-groups-have-iso = group-path-to-iso

{-
  What Cubical Agda demands here:
  - GroupPath: the SIP instantiated for groups. This is a theorem, not an
    axiom, proved in BMV.Algebra.Group.GroupPath using the general SIP
    machinery. The proof uses uaβ to check that transport along ua(e) carries
    the group operations correctly.
  - The fact that IsGroup is propositional: the group axioms (associativity,
    unit laws, inverse laws) are mere propositions for a fixed underlying set.
    Transport along any path carries them automatically, and any two proofs are
    equal (there is at most one). This is the key to why the SIP works for
    algebraic structures: the axioms come for free.
  - uaGroup = equivFun (GroupPath G H): the direct constructor of paths from
    group equivalences, analogous to ua for types.
  - Contrast with Coq: the SIP for groups can be proved but requires the
    univalence axiom; axioms must be shown propositional explicitly; the proof
    requires more bookkeeping because transport is not definitional.
  - Contrast with Lean 4: isomorphic groups are NOT equal in Lean 4's foundation
    (Lean 4 groups are structures, not Σ-types in a univalent universe); the
    SIP fails at the foundation level; you can prove isomorphism but not equality.
    This is exactly the set-theoretic bookkeeping that univalence eliminates.
-}
