{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: Winding Numbers
  ============================
  "One clockwise circuit: winding number +1. Two clockwise circuits: +2. Three: +3."
  "The winding number is a homotopy invariant. Two loops with the same winding number
   are homotopic; two loops with different winding numbers are not."
                                    — Achilles and Tortoise, The Round Trip

  This file demands: that the circle S¹ be available as a genuine HIT with a path
  constructor, and that the winding number map be proved to be a group homomorphism
  using path-level reasoning. A proof-irrelevant system cannot distinguish loop from
  loop ∙ loop — their winding numbers differ, but that fact requires the full tower.
-}

module Ch5.WindingNumbers where

open import BMV.Core.Primitives
  using (I; i0; i1; ~_; Level; ℓ-zero; _≡_; Type)
open import BMV.Foundations.Prelude
  using ( refl; sym; _∙_; cong; transport; subst
        ; isProp; isSet; isContr
        ; _,_; Σ; funExt)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv; isoToPath)
open import BMV.HITs.S1.Base
  using ( S¹; base; loop
        ; helix; encode; decode
        ; winding; intLoop
        ; isSetΩS¹; ΩS¹Isoℤ; ΩS¹≡ℤ
        ; windingℤLoop; winding-hom; intLoop-hom
        ; comm-ΩS¹)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ; _+_)
open import BMV.Data.Int.Properties
  using (isSetℤ)

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The circle as a higher inductive type
-- ──────────────────────────────────────────────────────────────────

-- S¹ is defined in BMV.HITs.S1.Base as:
--
--   data S¹ : Type₀ where
--     base : S¹
--     loop : base ≡ base
--
-- One point constructor, one path constructor. That is the whole definition.
-- Any function out of S¹ must say where base goes and where loop goes.

-- The loop space at base: loops are paths base ≡ base
ΩS¹ : Type₀
ΩS¹ = base ≡ base

-- The trivial loop: the constant path
trivialLoop : ΩS¹
trivialLoop = refl

-- The generator: the single loop constructor
generatorLoop : ΩS¹
generatorLoop = loop

-- Two circuits clockwise: concatenate loop with itself
twoLoops : ΩS¹
twoLoops = loop ∙ loop

-- Three circuits
threeLoops : ΩS¹
threeLoops = loop ∙ loop ∙ loop

-- Anticlockwise: the reverse of loop
antiLoop : ΩS¹
antiLoop = sym loop

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The winding number map
-- ──────────────────────────────────────────────────────────────────

-- winding : ΩS¹ → ℤ
-- Already defined in BMV.HITs.S1.Base via encode/decode.
-- winding ℓ = encode base ℓ
--   where encode x p = transport (helix) p (pos 0)
-- and helix sends the loop to the successor equivalence.

-- Verify the key values:
winding-refl : winding refl ≡ pos 0
winding-refl = refl

-- winding of the generator loop is +1
winding-loop : winding loop ≡ pos 1
winding-loop = refl

-- winding of two loops is +2
winding-twoLoops : winding twoLoops ≡ pos 2
winding-twoLoops = winding-hom loop loop ∙ cong (pos 1 +_) (winding-loop) ∙ refl

-- winding of the anticlockwise loop is -1
winding-antiLoop : winding antiLoop ≡ negsuc 0
winding-antiLoop = refl

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The winding number is a group homomorphism
-- ──────────────────────────────────────────────────────────────────

-- The key algebraic property: winding respects concatenation.
-- winding (p ∙ q) = winding p + winding q
-- This is winding-hom from the library: already proved.

winding-additive : (p q : ΩS¹) → winding (p ∙ q) ≡ winding p + winding q
winding-additive = winding-hom

-- Consequence: clockwise then anticlockwise = winding number 0
cancel-loop : winding (loop ∙ sym loop) ≡ pos 0
cancel-loop = winding-hom loop (sym loop) ∙ cong (pos 1 +_) winding-antiLoop

-- ──────────────────────────────────────────────────────────────────
-- §1.4  The isomorphism ΩS¹ ≅ ℤ
-- ──────────────────────────────────────────────────────────────────

-- The encode-decode pair establishes that ΩS¹ ≅ ℤ as sets.
-- encode : ΩS¹ → ℤ  (= winding)
-- decode : ℤ → ΩS¹  (= intLoop, the n-th power of loop)

-- intLoop sends an integer to the n-th power of loop:
-- intLoop (pos 0) = refl
-- intLoop (pos (n+1)) = intLoop (pos n) ∙ loop
-- intLoop (negsuc n) = intLoop (neg n) ∙ sym loop

-- Section: decode after encode is the identity
decode-encode : (n : ℤ) → winding (intLoop n) ≡ n
decode-encode = windingℤLoop

-- The full isomorphism (proved in the library)
ΩS¹-iso-ℤ : Iso ΩS¹ ℤ
ΩS¹-iso-ℤ = ΩS¹Isoℤ

-- As a path of types: univalence is a THEOREM in Cubical Agda
-- (proved from Glue types, not assumed as an axiom)
ΩS¹-equals-ℤ : ΩS¹ ≡ ℤ
ΩS¹-equals-ℤ = ΩS¹≡ℤ

-- ──────────────────────────────────────────────────────────────────
-- §1.5  Loop spaces are sets: the tower terminates here
-- ──────────────────────────────────────────────────────────────────

-- ΩS¹ is a set: any two parallel paths in ΩS¹ are equal.
-- This is the h-level 0 property of the loop space.
-- (Loops live at h-level 1 as objects; ΩS¹ as a type is a set at h-level 0 = 2 in Agda's HLevel)

loopSpace-is-set : isSet ΩS¹
loopSpace-is-set = isSetΩS¹

-- ℤ itself is a set
int-is-set : isSet ℤ
int-is-set = isSetℤ

-- ──────────────────────────────────────────────────────────────────
-- §1.6  The commutativity of the loop space
-- ──────────────────────────────────────────────────────────────────

-- Because ΩS¹ ≅ ℤ (an abelian group), the loop space is abelian.
-- This is Eckmann-Hilton for the circle — proved in the library.
-- The proof uses the fact that ΩS¹ is a set and ℤ is abelian.

loop-commutativity : (p q : ΩS¹) → p ∙ q ≡ q ∙ p
loop-commutativity = comm-ΩS¹

{-
  What Cubical Agda demands here:
  - The circle S¹ must be a genuine HIT with a path constructor `loop : base ≡ base`.
    Without the path constructor, there is no non-trivial loop to wind around.
  - The winding number `winding : ΩS¹ → ℤ` is defined via `encode`, which uses
    `transport` along the `helix` fibration — this requires the interval I and
    the computational content of transport.
  - The proof `winding-twoLoops` uses `winding-hom`, which requires that path
    concatenation be reflected in integer addition: this is a non-trivial identity
    proved by induction over S¹.
  - The isomorphism `ΩS¹ ≅ ℤ` requires the full encode-decode proof:
    both `windingℤLoop` (decode ∘ encode = id) and `decodeEncode` (encode ∘ decode = id).
    The second direction requires S¹ induction applied fibrewise.
  - Univalence (`ΩS¹ ≡ ℤ` as a path of types) is a THEOREM here, proved from
    the Glue type constructor. It is not an axiom.
  - Contrast with Coq: the HIT must be axiomatised separately; transport has no
    definitional computation rule on arbitrary paths.
  - Contrast with Lean 4: ΩS¹ lives in Prop (Eq is proof-irrelevant); all loops are
    identified; winding numbers cannot be distinguished; the tower collapses at floor 0. ✗
-}
