{-# OPTIONS --cubical --safe #-}

{-
  Challenge 5: The Synthetic Loop Space
  ======================================
  "The circle S¹ is defined as a higher inductive type. It has one point
   constructor: base : S¹. And one path constructor: loop : base ≡ base."
   "This is built into the type theory via the univalence axiom: the path
   loop in S¹ corresponds, under code, to the path ua(succ) in 𝒰."
                                    — Tortoise, The Round Trip

  This file demands: the full encode-decode proof that ΩS¹ ≅ ℤ, using the
  helix fibration whose transport along loop acts by the successor equivalence.
  Univalence is a THEOREM in Cubical Agda (proved from Glue types), making
  this a computation, not an axiom.
-}

module Ch5.SyntheticLoop where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr
        ; _,_; Σ; funExt; transportRefl)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; iso)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.Foundations.Isomorphism
  using (isoToEquiv)
open import BMV.Foundations.Univalence
  using (ua; uaβ)
open import BMV.HITs.S1.Base
  using ( S¹; base; loop
        ; helix; encode; decode
        ; winding; intLoop
        ; isSetΩS¹; ΩS¹Isoℤ; ΩS¹≡ℤ
        ; windingℤLoop; decodeEncode
        ; intLoop-hom; winding-hom
        ; comm-ΩS¹)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ; _+_; -_)
open import BMV.Data.Int.Properties
  using (isSetℤ; sucPathℤ; sucPred; predSuc)

-- ──────────────────────────────────────────────────────────────────
-- §5.1  The circle as a synthetic type
-- ──────────────────────────────────────────────────────────────────

-- S¹ is a higher inductive type with:
--   base : S¹              (one point)
--   loop : base ≡ base     (one path)
--
-- This is the ENTIRE definition. Everything else follows by induction.

-- The loop space at base
LoopSpace : Type₀
LoopSpace = base ≡ base

-- The generator: loop
-- loop : base ≡ base

-- Powers of the generator: loop^n
loopⁿ : ℤ → LoopSpace
loopⁿ = intLoop

-- Concrete values:
loop⁰ : loopⁿ (pos 0) ≡ refl
loop⁰ = refl

-- loopⁿ (pos 1) = intLoop (pos 0) ∙ loop = refl ∙ loop
-- refl ∙ loop and loop are propositionally equal (by lUnit)
open import BMV.Foundations.GroupoidLaws using (lUnit)

loop¹ : loopⁿ (pos 1) ≡ loop
loop¹ = sym (lUnit loop)

-- loopⁿ (pos 2) = (refl ∙ loop) ∙ loop
-- propositionally equal to loop ∙ loop
loop² : loopⁿ (pos 2) ≡ loop ∙ loop
loop² = cong (_∙ loop) (sym (lUnit loop))

-- ──────────────────────────────────────────────────────────────────
-- §5.2  The helix fibration and univalence as a theorem
-- ──────────────────────────────────────────────────────────────────

-- The helix fibration code : S¹ → Type
-- code base = ℤ
-- code along loop = sucPathℤ = ua(sucEquiv)
--
-- The key: transport along loop in helix = sucℤ
-- This uses univalence as a THEOREM:
-- ua e : A ≡ B is defined (not postulated) from the Glue type constructor,
-- and transport along ua e = applying e, by computation.

-- helix base = ℤ (by definition)
helix-base : helix base ≡ ℤ
helix-base = refl

-- transport along loop in the helix fibration = sucℤ
-- This is the key computational step that makes encode work.
transport-loop-helix : (n : ℤ) → transport (cong helix loop) n ≡ sucℤ n
transport-loop-helix n = refl  -- computes definitionally!

-- ──────────────────────────────────────────────────────────────────
-- §5.3  The encode function: loops → integers
-- ──────────────────────────────────────────────────────────────────

-- encode : ΩS¹ → ℤ
-- encode ℓ = transport (cong helix ℓ) (pos 0)
-- = "start at 0 in the fibre, transport along ℓ, read off the integer"

-- The encode function is winding (from the library)
encode-is-winding : (ℓ : LoopSpace) → encode base ℓ ≡ winding ℓ
encode-is-winding ℓ = refl

-- Key computation: encode base loop = pos 1
encode-loop : encode base loop ≡ pos 1
encode-loop = refl

-- encode base (loop^n) = n
encode-loopⁿ : (n : ℤ) → encode base (loopⁿ n) ≡ n
encode-loopⁿ = windingℤLoop

-- The encode function is a group homomorphism
encode-homomorphism : (p q : LoopSpace)
                    → encode base (p ∙ q) ≡ encode base p + encode base q
encode-homomorphism p q = winding-hom p q

-- ──────────────────────────────────────────────────────────────────
-- §5.4  The decode function: integers → loops
-- ──────────────────────────────────────────────────────────────────

-- decode : ℤ → ΩS¹
-- decode n = loop^n

-- decode base n = loopⁿ n
decode-at-base : (n : ℤ) → decode base n ≡ loopⁿ n
decode-at-base n = refl

-- decode is a group homomorphism (intLoop-hom)
decode-homomorphism : (m n : ℤ)
                    → decode base (m + n) ≡ decode base m ∙ decode base n
decode-homomorphism m n = sym (intLoop-hom m n)

-- ──────────────────────────────────────────────────────────────────
-- §5.5  The isomorphism: encode and decode are inverse
-- ──────────────────────────────────────────────────────────────────

-- Section: decode ∘ encode = id (every loop is the power of its winding number)
-- Proof: S¹ induction — at base, compute; along loop, check compatibility.
section : (x : S¹) (p : base ≡ x) → decode x (encode x p) ≡ p
section = decodeEncode

-- Retraction: encode ∘ decode = id (the winding number of loop^n is n)
-- Proof: induction on n : ℤ (pos n and negsuc n cases, each by ℕ induction)
retraction : (n : ℤ) → encode base (decode base n) ≡ n
retraction = windingℤLoop

-- The full isomorphism
ΩS¹-iso : Iso LoopSpace ℤ
ΩS¹-iso = ΩS¹Isoℤ

-- As a path of types (using univalence as a theorem):
ΩS¹-equals-ℤ : LoopSpace ≡ ℤ
ΩS¹-equals-ℤ = ΩS¹≡ℤ

-- ──────────────────────────────────────────────────────────────────
-- §5.6  The five approaches converge
-- ──────────────────────────────────────────────────────────────────

-- The dialogue's synthesis: all five approaches to π₁(S¹) ≅ ℤ agree.
-- Here we see the covering-space approach (Challenge 2) inside the
-- synthetic approach (Challenge 5): they are the same computation.

-- The winding number (Challenge 1) = encode (Challenge 5)
winding-is-encode : (ℓ : LoopSpace) → winding ℓ ≡ encode base ℓ
winding-is-encode ℓ = refl

-- The lifting approach (Challenge 2) = encode via helix transport
-- The algebraic approach (Challenge 3) = encode via intLoop^n
-- The groupoid approach (Challenge 4) = the isomorphism of loop spaces

-- ──────────────────────────────────────────────────────────────────
-- §5.7  The set truncation and h-level
-- ──────────────────────────────────────────────────────────────────

-- π₁(S¹, base) = set truncation of ΩS¹ = ℤ
-- The set truncation is ∥ΩS¹∥₀ — but since ΩS¹ is already a set,
-- the truncation is the identity.

loopSpace-is-set : isSet LoopSpace
loopSpace-is-set = isSetΩS¹

-- Since LoopSpace is already a set, its set truncation equals itself.
-- No information is lost in the truncation: the set of homotopy classes
-- IS the loop space.

-- The Crab's observation:
-- ΩS¹ lives at h-level 1 (groupoid level) as an object in the type hierarchy.
-- But ΩS¹ AS A TYPE is at h-level 0 (it is a set).
-- The fundamental group π₁(S¹) = ΩS¹ (since ΩS¹ is already a set).

-- ──────────────────────────────────────────────────────────────────
-- §5.8  Commutativity of π₁(S¹)
-- ──────────────────────────────────────────────────────────────────

-- The loop space of S¹ is abelian (since ℤ is abelian).
π₁-abelian : (p q : LoopSpace) → p ∙ q ≡ q ∙ p
π₁-abelian = comm-ΩS¹

-- This follows from ΩS¹ ≅ ℤ and the commutativity of ℤ.
-- (The proof in the library uses the isomorphism and commutativity of +.)

{-
  What Cubical Agda demands here:
  - The circle S¹ must be a genuine HIT: the single path constructor `loop`
    is native, not axiomatised. Without this, there is no loop to compute with.
  - The helix fibration requires `ua(sucEquiv) : ℤ ≡ ℤ` — univalence as a
    THEOREM (proved from Glue types). In Cubical Agda, `transport (ua e) x`
    computes to `e x` definitionally. This is why `encode-loop = refl` and
    `transport-loop-helix n = refl` type-check without any further proof.
  - The section `decodeEncode` requires S¹ induction applied fibrewise:
    showing decode(encode(p)) = p for all paths p : base ≡ x. The induction
    covers both the basepoint case (calculation) and the path case (a PathP).
  - The retraction `windingℤLoop` uses ℤ induction: showing encode(intLoop n) = n
    for all n, by cases on pos/negsuc and then ℕ induction.
  - The commutativity `comm-ΩS¹` is a non-trivial fact that follows from
    ΩS¹ ≅ ℤ (both encode and decode are group homs; ℤ is abelian).
  - Contrast with Coq: `ua` is an axiom with no computational content;
    `transport (ua e) x ≡ e x` is a separate axiom (not definitional);
    `encode-loop = refl` would require an explicit proof step.
  - Contrast with Lean 4: ΩS¹ is in Prop; all loops are identified with refl;
    the isomorphism ΩS¹ ≅ ℤ cannot be stated as a non-trivial result;
    π₁(S¹) exists in Mathlib as a theorem proved via the universal cover,
    but the path-level witness is erased. ✗
-}
