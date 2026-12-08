{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: PathsBetweenProofs
  ================================
  "The thing Mole writes when he collapses two arguments to one
   entry is exactly what we mean by a proof that the first proof
   equals the second proof. A 2-path. He constructed it. While
   insisting that such things do not need to be constructed."
                                    — Achilles, Ship of Theseus, Revisited

  This file demands: that 2-paths (paths between paths of the same
  type) be treated as genuine type-theoretic objects, not
  automatically trivialised. Cubical Agda's type checker leaves the
  identity type of the identity type open — UIP (Uniqueness of
  Identity Proofs) is not provable here. For types with enough
  structure (sets, h-level 0), 2-paths are forced to be trivial;
  for general types they carry genuine homotopy-theoretic information.
-}

module Ch3.PathsBetweenProofs where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_
        ; J; JRefl
        ; cong; funExt
        ; isProp; isSet; isContr; isGroupoid
        ; isPropIsProp; isProp→isSet)
open import BMV.Foundations.HLevels
  using ( isOfHLevel; isOfHLevelPath'; isOfHLevelPath
        ; isPropIsSet; isSet→isGroupoid)
open import BMV.Data.Nat using (ℕ)
open import BMV.Data.Nat.Properties using (isSetℕ)

open import Ch3.IdentityTypes
  using (TwoPath; UIP)

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ
    a b : A

-- ──────────────────────────────────────────────────────────────────
-- §2.1  Two-paths: the second floor of the tower
-- ──────────────────────────────────────────────────────────────────

-- A 2-path H : p ≡ q is an element of Id_{Id_A(a,b)}(p, q).
-- In Cubical Agda, a 2-path H : p ≡ q is a function I → (I → A)
-- — a homotopy between paths — making it fully computational.

-- The Mole's ledger entry "1" for two arguments about ship identity
-- is precisely an element of Id_{Arg(P)}(p₁, p₂).
-- It is a mathematical object, whether or not he names it as such.

-- ──────────────────────────────────────────────────────────────────
-- §2.2  UIP is not provable in bare Cubical Agda
-- ──────────────────────────────────────────────────────────────────

-- UIP states that any two paths between the same endpoints are equal.
-- This would mean every 2-path type is contractible.
-- In Cubical Agda, UIP is a hypothesis, not a theorem.

-- The Mole's world under UIP: all paths collapse to a single entry.
MolesWorld : UIP A → {a b : A} (p q : a ≡ b) → p ≡ q
MolesWorld uip p q = uip p q

-- Under UIP for A's path type, 2-paths in A are mere propositions.
-- UIP for paths says: for any p q : a ≡ b, any H K : p ≡ q satisfy H ≡ K.
-- This is obtained by applying UIP to the type (a ≡ b).
MolesLedger : ∀ {a b : A} → UIP (a ≡ b) → (p q : a ≡ b) → isProp (p ≡ q)
MolesLedger uip-paths p q H K = uip-paths H K

-- ──────────────────────────────────────────────────────────────────
-- §2.3  For sets, 2-paths ARE trivial — the Mole is right at h-level 0
-- ──────────────────────────────────────────────────────────────────

-- A type A is a *set* (h-level 0) if all of its path spaces are mere
-- propositions: any two parallel paths are equal.

-- For a set, there is at most one proof of any equality.
-- The Mole's ledger is correct for sets — but sets are not all types.

-- ℕ is a set: any two proofs of n ≡ m are equal.
-- The 2-path type (p ≡ q) for p q : n ≡ m (where n m : ℕ) is
-- contractible — it has exactly one element.

ℕ-paths-are-prop : (m n : ℕ) (p q : m ≡ n) → p ≡ q
ℕ-paths-are-prop m n = isSetℕ m n
-- Proof strategy: isSetℕ : isSet ℕ means (m n : ℕ) → isProp (m ≡ n),
-- i.e., any two parallel paths in ℕ are equal. This is the Mole's domain.

-- 2-paths in ℕ are trivial: there is at most one 2-path between
-- any two parallel paths.
-- isSet ℕ makes each path space (m ≡ n) a mere proposition.
-- A mere proposition has trivial path spaces (isProp→isSet applied
-- to the path-space), so 2-paths H K : p ≡ q are unique.
ℕ-2paths-are-trivial : (m n : ℕ) (p q : m ≡ n) (H K : p ≡ q) → H ≡ K
ℕ-2paths-are-trivial m n p q H K =
  isProp→isSet (isSetℕ m n) p q H K
-- Proof strategy: isSetℕ m n : isProp (m ≡ n).
-- isProp→isSet lifts this to isSet (m ≡ n).
-- isSet (m ≡ n) = (p q : m ≡ n) → isProp (p ≡ q).
-- Applied to our p q and H K gives H ≡ K.

-- ──────────────────────────────────────────────────────────────────
-- §2.4  2-paths carry structure: the J-rule applies at level 2
-- ──────────────────────────────────────────────────────────────────

-- For a general type, 2-paths are not automatically trivial.
-- The J-rule applies to the type (p ≡ q) just as it applies to A:

-- To prove a property C(H) for any 2-path H : p ≡ q,
-- it suffices to prove C(refl) at the base case H = refl_p.

J-at-level-2 : {a b : A} {p : a ≡ b}
              → {C : (q : a ≡ b) → p ≡ q → Type ℓ'}
              → C p refl
              → (q : a ≡ b) → (H : p ≡ q)
              → C q H
J-at-level-2 {C = C} d q H = J C d H
-- The same J, applied one floor higher: the type (a ≡ b) plays
-- the role that A played, and p, q play the roles of a, b.

-- This is the Crab's observation: the same machine runs at every floor.
-- To prove something about 2-paths, reduce to the case H = refl.

-- ──────────────────────────────────────────────────────────────────
-- §2.5  Horizontal composition of 2-paths
-- ──────────────────────────────────────────────────────────────────

-- 2-paths can be composed. If H : p ≡ q and K : q ≡ r (all in a ≡ b),
-- then H ∙ K : p ≡ r. This is vertical composition.
vertical-comp-2paths : {a b : A} {p q r : a ≡ b}
                     → p ≡ q → q ≡ r → p ≡ r
vertical-comp-2paths H K = H ∙ K

-- Right whiskering: given H : p ≡ q (paths a → b) and r : b ≡ c,
-- we get p ∙ r ≡ q ∙ r — a 2-path between concatenated paths.
right-whisker : {a b c : A} {p q : a ≡ b} (H : p ≡ q) (r : b ≡ c)
              → p ∙ r ≡ q ∙ r
right-whisker H r = cong (_∙ r) H

-- Left whiskering: given l : a ≡ b and H : p ≡ q (paths b → c),
-- we get l ∙ p ≡ l ∙ q.
left-whisker : {a b c : A} (l : a ≡ b) {p q : b ≡ c} (H : p ≡ q)
             → l ∙ p ≡ l ∙ q
left-whisker l H = cong (l ∙_) H

-- ──────────────────────────────────────────────────────────────────
-- §2.6  The h-level hierarchy
-- ──────────────────────────────────────────────────────────────────

-- A type's h-level measures how deep the tower of non-trivial paths runs.

-- A mere proposition (h-level -1 / isOfHLevel 1): unique up to equality
-- A set (h-level 0 / isOfHLevel 2): unique paths between any two points
-- A groupoid (h-level 1 / isOfHLevel 3): path spaces are sets

-- Concrete h-level facts:
-- isProp A → isSet A: a proposition has trivial paths, hence a set.
prop-is-set : isProp A → isSet A
prop-is-set = isProp→isSet

-- isSet A → isGroupoid A: a set is in particular a groupoid.
set-is-groupoid : isSet A → isGroupoid A
set-is-groupoid = isSet→isGroupoid

-- For the Mole: the real numbers (or ℕ) form a set. His ledger is
-- correct for all mathematical objects at h-level 0 or below.
-- The question is whether all types are sets. They are not.

-- ──────────────────────────────────────────────────────────────────
-- §2.7  Proof relevance: the Mole unwittingly constructs 2-paths
-- ──────────────────────────────────────────────────────────────────

-- When the Mole identifies two arguments p₁ and p₂ that both prove
-- ship identity, he produces a specific element of Id(p₁, p₂).
-- Different Moles using different chains of reasoning would produce
-- different elements of Id(p₁, p₂) — different 2-paths.

-- Abstract formulation of the Mole's act:
-- Given two proofs of the same proposition, their identification
-- is an element of the 2-path type.
moles-act : {a b : A} (p₁ p₂ : a ≡ b)
          → (reason : p₁ ≡ p₂)  -- the specific chain of reasoning
          → p₁ ≡ p₂              -- the 2-path constructed
moles-act p₁ p₂ reason = reason
-- The reason IS the 2-path. Calling it "a note" does not change
-- what it is: a term of type Id_{Id_A(a,b)}(p₁, p₂).

-- Two different Moles might write "1" for different reasons:
-- their "reasons" are potentially distinct 2-paths.
-- Whether they are the same 2-path requires a 3-path to assert.
two-moles : {a b : A} (p₁ p₂ : a ≡ b)
          → (reason₁ reason₂ : p₁ ≡ p₂)
          → (reason₁ ≡ reason₂)  -- requires a 3-path!
          → reason₁ ≡ reason₂
two-moles p₁ p₂ reason₁ reason₂ threPath = threPath

{-
  What Cubical Agda demands here:
  - 2-paths are genuinely first-class: H : p ≡ q where p q : a ≡ b
    is an element of an identity type of an identity type, not an
    opaque proof certificate; it is a function I → (I → A).
  - UIP is not provable: Cubical Agda's type checker cannot construct
    a term of type (p q : a ≡ b) → p ≡ q for a general type A.
    The circle S¹ (as a HIT) would provide a counterexample.
  - For sets (h-level 0), 2-paths ARE trivial: isSet ℕ means any
    two parallel paths in ℕ are equal. The Mole is right for ℕ.
  - The J-rule applies at level 2 without modification: the same
    J, applied to the type (a ≡ b) with base points p, q : a ≡ b.
    No new rule is ever needed; the tower replicates uniformly.
  - Contrast with Coq: UIP is not provable without the K axiom; the
    cubical model provides the counterexample explicitly. With the
    HoTT library, 2-paths are genuine but lack the interval structure.
  - Contrast with Lean 4: Eq lives in Prop; all 2-paths are equal
    by proof-irrelevance; the Mole's ledger is always correct; the
    tower collapses at level 1 by the system's design, not by proof.
-}
