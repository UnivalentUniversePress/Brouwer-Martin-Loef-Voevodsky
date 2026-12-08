{-# OPTIONS --cubical --safe #-}

{-
  Concept File B: HSet
  ====================
  "Zero. That is the level you are at. Level zero. A set."
  "You are assuming that identity types have at most one inhabitant.
   That assumption is precisely what 'level zero' means."
                                    — The Crab, The Census

  This file demands: that isSet be defined as a genuine proposition
  about path types — not collapsed by proof-irrelevance, but verified
  by the type checker that each identity type is a mere proposition.
  Cubical Agda provides Discrete→isSet (Hedberg's theorem as a
  computed consequence), funExt as a theorem (not an axiom), and
  isSet for products and function types by structural lemmas —
  all without importing external axioms.
-}

module Ch0.HSet where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr
        ; _,_; Σ; funExt
        ; isProp→isSet
        ; isContr→isProp)
open import BMV.Foundations.HLevels
  using ( isPropIsSet
        ; isSetΠ
        ; isSetΣ)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

-- ──────────────────────────────────────────────────────────────────
-- §B.1  The Definition of isSet
-- ──────────────────────────────────────────────────────────────────

-- isSet A  ≡  ∀ (x y : A) (p q : x ≡ y) → p ≡ q
-- This definition is in BMV.Foundations.Prelude; we re-display it.
-- Equivalently: all identity types of A are mere propositions.

-- isSet is itself a proposition (the Crab's finger gesture is unambiguous).
isSet-is-prop : isProp (isSet A)
isSet-is-prop = isPropIsSet

-- ──────────────────────────────────────────────────────────────────
-- §B.2  Bool is a set
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Bool.Base
  using (Bool; true; false; if_then_else_)
open import BMV.Data.Bool.Properties
  using (isSetBool; true≢false; false≢true)

-- isSetBool : isSet Bool
-- The library proof uses the decidable equality of Bool (Hedberg).
isSetBool-displayed : isSet Bool
isSetBool-displayed = isSetBool

-- Consequence: any two proofs of (true ≡ true) are propositionally equal.
bool-path-unique : (p q : true ≡ true) → p ≡ q
bool-path-unique = isSetBool true true

-- ──────────────────────────────────────────────────────────────────
-- §B.3  ℕ is a set
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Nat.Base
  using (ℕ; zero; suc)
open import BMV.Data.Nat.Properties
  using (isSetℕ)

-- isSetℕ : isSet ℕ
-- The library proof uses encode-decode (the "code" trick):
-- encode natural number equality as a type family whose fibres
-- are contractible over equal elements and empty otherwise.
isSetℕ-displayed : isSet ℕ
isSetℕ-displayed = isSetℕ

-- Mole's ledger entry: (zero ≡ zero) has exactly one inhabitant.
nat-path-unique : (p q : zero ≡ zero) → p ≡ q
nat-path-unique = isSetℕ zero zero

-- ──────────────────────────────────────────────────────────────────
-- §B.4  ⊤ is a set (in fact, contractible)
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Unit.Base
  using (Unit; tt)
open import BMV.Data.Unit.Properties
  using (isSetUnit; isContrUnit)

-- isContrUnit : isContr Unit    (h-level -2)
-- isSetUnit   : isSet Unit      (h-level  0, follows from contractibility)
isSetUnit-displayed : isSet Unit
isSetUnit-displayed = isSetUnit

-- ⊤ is more than a set — it is contractible. The set property follows.
unit-contr-then-set : isSet Unit
unit-contr-then-set = isProp→isSet (isContr→isProp isContrUnit)

-- ──────────────────────────────────────────────────────────────────
-- §B.5  ⊥ is a set (vacuously)
-- ──────────────────────────────────────────────────────────────────

open import BMV.Data.Empty.Base
  using (⊥; rec)
open import BMV.Data.Empty.Properties
  using (isProp⊥)

-- ⊥ is a proposition (vacuously — no elements to compare).
-- A proposition is a set.
isSet⊥ : isSet ⊥
isSet⊥ = isProp→isSet isProp⊥

-- ──────────────────────────────────────────────────────────────────
-- §B.6  Products of sets are sets
-- ──────────────────────────────────────────────────────────────────

-- isSet for products: paths in A × B are pairs of paths.
-- We use the library's isOfHLevelProd from BMV.Data.Prod.Properties.
open import BMV.Data.Prod.Base
  using (_×_)
open import BMV.Data.Prod.Properties
  using (isOfHLevelProd)

isSet-product : isSet A → isSet B → isSet (A × B)
isSet-product hA hB = isOfHLevelProd 2 hA hB

-- Example: Bool × ℕ is a set.
isSet-Bool×ℕ : isSet (Bool × ℕ)
isSet-Bool×ℕ = isOfHLevelProd 2 isSetBool isSetℕ

-- ──────────────────────────────────────────────────────────────────
-- §B.7  Function types into sets are sets
-- ──────────────────────────────────────────────────────────────────

-- isSetΠ : (∀ x → isSet (B x)) → isSet ((x : A) → B x)
-- Proof strategy: function extensionality (funExt) is a THEOREM in
-- Cubical Agda (not an axiom). It gives: two functions f, g are equal
-- iff they are pointwise equal. If the codomain is a set, each
-- pointwise equality is a proposition, making f ≡ g a proposition.

-- funExt is a theorem: note explicitly.
-- In Cubical Agda, funExt holds because paths are functions I → A,
-- so (f ≡ g) = (I → (x : A) → B x) with endpoints f and g,
-- which by function extensionality is propositional.

isSet-function : (isB : isSet B) → isSet (A → B)
isSet-function isB = isSetΠ (λ _ → isB)

-- Example: Bool → ℕ is a set.
isSet-Bool→ℕ : isSet (Bool → ℕ)
isSet-Bool→ℕ = isSet-function isSetℕ

-- Example: ℕ → Bool is a set.
isSet-ℕ→Bool : isSet (ℕ → Bool)
isSet-ℕ→Bool = isSet-function isSetBool

-- ──────────────────────────────────────────────────────────────────
-- §B.8  Hedberg's Theorem (Discrete → isSet)
-- ──────────────────────────────────────────────────────────────────

open import BMV.Relation.Nullary.Base
  using (Discrete; Dec; yes; no)
open import BMV.Relation.Nullary.Properties
  using (Discrete→isSet)
open import BMV.Data.Nat.Properties
  using (discreteℕ)

-- Hedberg's theorem: a type with decidable equality is a set.
-- This is the route by which ℕ and Bool are proved to be sets in
-- the standard library. We display the chain explicitly.

-- Discrete A = (x y : A) → Dec (x ≡ y)
-- Discrete→isSet : Discrete A → isSet A

-- ℕ has decidable equality:
discrete-ℕ : Discrete ℕ
discrete-ℕ = discreteℕ

-- Therefore ℕ is a set by Hedberg:
isSetℕ-via-Hedberg : isSet ℕ
isSetℕ-via-Hedberg = Discrete→isSet discreteℕ

-- Bool has decidable equality (by pattern matching on both arguments):
discrete-Bool : Discrete Bool
discrete-Bool true  true  = yes refl
discrete-Bool false false = yes refl
discrete-Bool true  false = no true≢false
discrete-Bool false true  = no false≢true

-- Therefore Bool is a set by Hedberg:
isSetBool-via-Hedberg : isSet Bool
isSetBool-via-Hedberg = Discrete→isSet discrete-Bool

-- ──────────────────────────────────────────────────────────────────
-- §B.9  The Census's Central Theorem
-- ──────────────────────────────────────────────────────────────────

-- The Mole was right: for every basic type in the census, the
-- identity type has exactly one inhabitant (up to propositional equality).
-- This is the content of h-level 0 = isSet.

-- For ℕ: every identity type n ≡ m is a mere proposition.
ℕ-identity-is-prop : (n m : ℕ) → isProp (n ≡ m)
ℕ-identity-is-prop n m = isSetℕ n m

-- For Bool: every identity type b₁ ≡ b₂ is a mere proposition.
Bool-identity-is-prop : (b₁ b₂ : Bool) → isProp (b₁ ≡ b₂)
Bool-identity-is-prop b₁ b₂ = isSetBool b₁ b₂

-- For Unit: the one identity type is contractible.
Unit-identity-is-contr : (u v : Unit) → isContr (u ≡ v)
Unit-identity-is-contr tt tt = refl , isSetUnit tt tt refl

-- ──────────────────────────────────────────────────────────────────
-- §B.10  What the Census Cannot Settle (forward reference)
-- ──────────────────────────────────────────────────────────────────

-- The Tortoise's remark: "The museum is larger than this room."
-- The types below are NOT sets — they have non-trivial path structure.

-- The universe Type is NOT a set: it has univalent paths between
-- equivalent types that are genuinely distinct. This is the content
-- of univalence (a theorem in Cubical Agda, not an axiom).
-- Demonstrated conceptually: Bool ≡ Bool has two inhabitants
-- (refl and the path induced by not : Bool ≃ Bool via notEquiv).

open import BMV.Data.Bool.Properties
  using (notEq)

-- notEq : Bool ≡ Bool  (the non-trivial path, induced by univalence)
-- refl  : Bool ≡ Bool  (the trivial path)
-- These are distinct: if Type were a set, notEq ≡ refl would hold,
-- but that would imply not ≡ id, contradicting true ≢ false.

-- We state this as a type:
non-trivial-path-in-universe : Bool ≡ Bool
non-trivial-path-in-universe = notEq

-- The distinction between refl and notEq is the first indication
-- that the universe Type lives above h-level 0. The census stalls here.
-- The next level (groupoids, h-level 1) is Chapter 1.

{-
  What Cubical Agda demands here:
  - isSet must be a genuine predicate on paths, not collapsed. In
    Cubical Agda, isSet A = ∀ x y → isProp (x ≡ y) is checked by
    the kernel: each path in the identity type must be shown equal to
    every other, which requires actual path-homotopies, not mere UIP.
  - funExt is a THEOREM (not an axiom) because paths are functions
    from the interval I. Two functions f g : A → B are equal iff
    ∀ x, f x ≡ g x holds, by the path type's computation rule.
    This is why isSetΠ works without importing funExt as an axiom.
  - Discrete→isSet (Hedberg's theorem) is computed: Agda's kernel
    verifies the collapsing construction that turns a boolean
    decision procedure into a proof that all paths are equal.
  - The non-trivial Bool ≡ Bool path (notEq) exists as a concrete
    term: univalence is a theorem in Cubical Agda (proved from the
    Glue type primitive), so isoToPath not-iso is a genuine term.
  - Contrast with Coq: funext is an axiom (functional_extensionality);
    Hedberg is proved via axiom K or propext; isSet for ℕ requires
    the encode-decode argument as an explicit lemma.
  - Contrast with Lean 4: Eq lives in Prop, so isSet holds for every
    type by propext + proof irrelevance (subtypeEq). The notion of
    "types that are not sets" is invisible to Lean 4's tower. The
    non-trivial Bool ≡ Bool path cannot be distinguished from refl.
-}
