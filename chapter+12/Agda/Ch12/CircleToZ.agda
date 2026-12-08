{-# OPTIONS --cubical --safe #-}

{-
  Challenge 10: CircleToZ  (intentionally incomplete — forward reference)
  =========================================================================
  "That is Chapter Thirteen."
                                     — Tortoise, Building the Circle

  This file demands: that the equivalence ΩS¹ ≃ ℤ (the winding number
  theorem) is stated using native HITs and PathP. The winding number
  function winding : ΩS¹ → ℤ and its inverse intLoop : ℤ → ΩS¹ are
  imported from BMV.HITs.S1.Base, where they are proved using the
  encode-decode method. The key coherence decodeSquare uses PathP over
  loop — a genuinely 2-dimensional witness. The full encode-decode proof
  (Chapter 13's content) is cited but not repeated here.

  This file is the structural path constructor pointing forward.
  Achilles: "That is Chapter Thirteen."
-}

module Ch12.CircleToZ where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; _,_; Σ-syntax)
open import BMV.Foundations.Isomorphism
  using (Iso; isoToEquiv)
open import BMV.Foundations.Equiv
  using (_≃_)
open import BMV.Foundations.Univalence
  using (ua)
open import BMV.HITs.S1.Base
  using ( S¹; base; loop
        ; ΩS¹; winding; intLoop
        ; decodeSquare; ΩS¹Isoℤ; ΩS¹≡ℤ)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ)

-- ──────────────────────────────────────────────────────────────────
-- §10.1  The loop space of S¹
-- ──────────────────────────────────────────────────────────────────

{-
  ΩS¹ = base ≡ base  (the loop space of S¹ at base)

  This is the type of loops in S¹ at the basepoint. By the
  encode-decode method (Chapter 13), ΩS¹ ≃ ℤ:
  - The encoder sends a loop p : base ≡ base to its winding number.
  - The decoder sends an integer n to the loop intLoop n.
  - These are mutually inverse (proved by encode-decode).

  winding : ΩS¹ → ℤ    (extracts the winding number)
  intLoop : ℤ → ΩS¹    (constructs the loop for a given integer)
-}

-- Re-export for documentation:
loop-space-of-circle : Type₀
loop-space-of-circle = ΩS¹

winding-number : ΩS¹ → ℤ
winding-number = winding

-- ──────────────────────────────────────────────────────────────────
-- §10.2  The winding number equivalence
-- ──────────────────────────────────────────────────────────────────

-- Proof strategy: ΩS¹Isoℤ from BMV.HITs.S1.Base is the Iso;
-- isoToEquiv converts it to an equivalence.
winding-number-is-equiv : ΩS¹ ≃ ℤ
winding-number-is-equiv = isoToEquiv ΩS¹Isoℤ

-- As a path (via univalence — a theorem in Cubical Agda):
winding-number-path : ΩS¹ ≡ ℤ
winding-number-path = ΩS¹≡ℤ

-- ──────────────────────────────────────────────────────────────────
-- §10.3  The key coherence lemma
-- ──────────────────────────────────────────────────────────────────

{-
  decodeSquare : (n : ℤ) → PathP (λ i → base ≡ loop i) (intLoop (predℤ n)) (intLoop n)

  This is the key coherence: as we travel along loop (from i=i0 to i=i1),
  the loop intLoop (predℤ n) is continuously deformed into intLoop n.
  This PathP is a genuinely 2-dimensional witness — it lives over the
  square boundary formed by loop.

  In the encode-decode proof:
  - decodeSquare connects the successor and predecessor automorphisms
  - It is used to show that decode (encode p) ≡ p for all p : ΩS¹
  - The PathP structure is essential: it cannot be reduced to a
    set-level equation because S¹ is not a set.
-}

-- The coherence PathP:
pred-loop-coherence : (n : ℤ)
  → PathP (λ i → base ≡ loop i) (intLoop (predℤ n)) (intLoop n)
pred-loop-coherence = decodeSquare

-- ──────────────────────────────────────────────────────────────────
-- §10.4  The universal property applied to ℤ
-- ──────────────────────────────────────────────────────────────────

{-
  The universal property of S¹ says: maps S¹ → A are equivalent to
  based loops in A.

  Applied to A = ℤ (viewed as a type via univalence):
  maps S¹ → ℤ correspond to pairs (n : ℤ, p : n ≡ n).

  But ℤ is a SET (h-level 0 in HoTT convention): all paths in ℤ
  are trivial. So maps S¹ → ℤ correspond to elements of ℤ only
  (the path must be refl).

  The interesting case is ℤ viewed not as a type but as a space with
  non-trivial π₁: the Eilenberg-MacLane space K(ℤ, 1). But K(ℤ, 1)
  is NOT ℤ as a type — it is S¹ itself (by the encode-decode theorem).

  Achilles: "And which integer gives winding number one?"
  Tortoise: "That is Chapter Thirteen."
-}

-- Statement of the S¹-to-ℤ correspondence via universal property
-- (the full proof requires encode-decode from Chapter 13):
S¹-maps-to-Z-type : Type₀
S¹-maps-to-Z-type = (S¹ → ℤ)

-- By the universal property: maps S¹ → ℤ correspond to loops in ℤ.
-- But ℤ is a set, so all loops in ℤ are trivial.
-- Thus S¹ → ℤ ≃ ℤ (only the constant functions matter).
-- The INTERESTING maps arise when the target is K(ℤ, 1) = S¹ itself.

{-
  The winding number equivalence is the statement that the loop space
  of S¹ IS the integers:

      ΩS¹ ≃ ℤ

  This is what Achilles is asking about. The full proof (the encode-decode
  method, also called the Licata-Shulman proof) works as follows:

  1. Define the universal cover of S¹: the helix space
     helix : S¹ → Type₀
     helix base  = ℤ
     helix (loop i) = ua (sucEquiv) i    -- the successor equivalence

  2. The encode function: ΩS¹ → ℤ
     encode p = transport (cong helix p) 0
     (transport along p in the helix, starting at 0 ∈ ℤ)

  3. The decode function: ℤ → ΩS¹
     decode n = intLoop n
     (the n-fold concatenation of loop)

  4. encode-decode: encode (decode n) ≡ n
     (proved by induction on n using decodeSquare)

  5. decode-encode: decode (encode p) ≡ p
     (proved by induction on S¹ using the fact that helix x is a set)

  This proof requires:
  - The HIT structure of S¹ (the path constructor loop)
  - The univalence theorem (to define helix(loop i) as a path in Type)
  - PathP over loop (for decodeSquare)
  - isSet ΩS¹ (proved from the equivalence itself, by circularity resolved)

  Full proof: see Chapter 13.
-}

-- Forward reference marker:
_ : ΩS¹ ≃ ℤ
_ = winding-number-is-equiv
-- The proof above IS the winding number equivalence.
-- Chapter 13 will prove this from the encode-decode method directly
-- and use it to compute π₁(S¹) = ℤ.

{-
  What Cubical Agda demands here:
  - The equivalence ΩS¹ ≃ ℤ requires Cubical Agda's path type:
    ΩS¹ = (base ≡ base) is a function I → S¹ with endpoints fixed.
    The winding function extracts the integer content using the HIT's
    induction principle on S¹.
  - decodeSquare uses PathP over loop — a genuinely 2-dimensional
    witness connecting intLoop (predℤ n) and intLoop n as we traverse
    loop. This cannot be expressed without native PathP.
  - The helix definition (in the library's proof) uses
    helix (loop i) = ua sucEquiv i — univalence applied pointwise
    along loop. This gives the universal cover of S¹ directly as a
    type family, using ua's computational content.
  - Contrast with Coq: the encode-decode proof in Coq's HoTT library
    works with axiomatic HITs and axiomatic univalence; the
    computation requires explicit propositional rewrites at each step.
  - Contrast with Lean 4: the winding number theorem cannot be stated
    natively; S¹ is not available as a HIT and ΩS¹ cannot be defined
    using the loop constructor.
-}
