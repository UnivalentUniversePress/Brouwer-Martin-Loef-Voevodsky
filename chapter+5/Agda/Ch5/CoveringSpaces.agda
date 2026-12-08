{-# OPTIONS --cubical --safe #-}

{-
  Challenge 2: Covering Spaces
  =============================
  "Imagine taking the circular path — this closed loop — and cutting it open at
   the cairn. Unrolling it into a straight line. One circuit corresponds to moving
   one unit along the line. Two circuits: two units."
   "The winding number is the endpoint. The lift is the computation."
                                    — Tortoise, The Round Trip

  This file demands: a fibration `helix : S¹ → Type` whose fibre over base is ℤ,
  and whose transport along loop acts by the successor equivalence. This is the
  type-theoretic universal covering space. Cubical Agda provides this via the
  native HIT circle and the computational content of transport.
-}

module Ch5.CoveringSpaces where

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
open import BMV.Foundations.Univalence
  using (ua)
open import BMV.HITs.S1.Base
  using ( S¹; base; loop
        ; helix; encode; decode
        ; winding; intLoop
        ; windingℤLoop; decodeEncode
        ; isSetΩS¹; ΩS¹Isoℤ)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ; predℤ; _+_)
open import BMV.Data.Int.Properties
  using (isSetℤ)

-- ──────────────────────────────────────────────────────────────────
-- §2.1  The helix fibration: the universal covering space
-- ──────────────────────────────────────────────────────────────────

-- The helix fibration is:
--   helix : S¹ → Type
--   helix base = ℤ
--   helix along loop = ua (sucEquiv)     -- successor equivalence on ℤ
--
-- This is already defined in BMV.HITs.S1.Base.
-- The key property: walking around loop advances the integer by one.

-- The fibre of helix over base is ℤ
helix-at-base : helix base ≡ ℤ
helix-at-base = refl

-- ──────────────────────────────────────────────────────────────────
-- §2.2  Path lifting: the encode function
-- ──────────────────────────────────────────────────────────────────

-- encode : (x : S¹) → base ≡ x → helix x
-- encode x p = transport (cong helix p) (pos 0)
--
-- For x = base: encode base ℓ = transport (cong helix ℓ) (pos 0)
-- This starts at 0 in the fibre over base, and transports along ℓ.
-- The result is the winding number: how many times we wound around.

-- The winding number is the lift's endpoint
winding-is-encode : (ℓ : base ≡ base) → winding ℓ ≡ encode base ℓ
winding-is-encode ℓ = refl

-- The lift of the trivial loop: starts and ends at 0
encode-refl : encode base refl ≡ pos 0
encode-refl = refl

-- The lift of one clockwise circuit: starts at 0, ends at 1
encode-loop : encode base loop ≡ pos 1
encode-loop = refl

-- The lift of loop ∙ loop: starts at 0, goes to 1, then to 2
encode-twoLoops : encode base (loop ∙ loop) ≡ pos 2
encode-twoLoops = refl

-- The lift of the anticlockwise loop: starts at 0, ends at -1
encode-antiLoop : encode base (sym loop) ≡ negsuc 0
encode-antiLoop = refl

-- ──────────────────────────────────────────────────────────────────
-- §2.3  The decode function: from integers back to loops
-- ──────────────────────────────────────────────────────────────────

-- decode : (x : S¹) → helix x → base ≡ x
-- decode base n = intLoop n     (the n-th power of the generator)
-- decode along loop = decodeSquare (a PathP condition)
--
-- intLoop (pos 0)       = refl
-- intLoop (pos (n + 1)) = intLoop (pos n) ∙ loop
-- intLoop (negsuc n)    = intLoop (negsuc n) ∙ sym loop

-- The decode function at base
decode-at-base : (n : ℤ) → decode base n ≡ intLoop n
decode-at-base n = refl

-- decode after encode is the identity (section)
-- Proof strategy: S¹ induction; at base uses transport computation on helix
decode∘encode-is-id : (x : S¹) (p : base ≡ x) → decode x (encode x p) ≡ p
decode∘encode-is-id = decodeEncode

-- encode after decode is the identity (retraction)
-- encode base (intLoop n) = n
-- Proof strategy: induction on n : ℤ; base case refl; step uses sucℤ computation
encode∘decode-is-id : (n : ℤ) → encode base (intLoop n) ≡ n
encode∘decode-is-id = windingℤLoop

-- ──────────────────────────────────────────────────────────────────
-- §2.4  The universal covering space as an equivalence
-- ──────────────────────────────────────────────────────────────────

-- The encode-decode pair establishes an isomorphism ΩS¹ ≅ ℤ.
-- This is the type-theoretic statement of the universal covering space theorem:
-- π₁(S¹, base) = ℤ.

-- The explicit Iso
ΩS¹-iso : Iso (base ≡ base) ℤ
ΩS¹-iso = ΩS¹Isoℤ

-- As an equivalence
ΩS¹-equiv : (base ≡ base) ≃ ℤ
ΩS¹-equiv = isoToEquiv ΩS¹Isoℤ

-- ──────────────────────────────────────────────────────────────────
-- §2.5  The path-lifting property: uniqueness
-- ──────────────────────────────────────────────────────────────────

-- The dialogue states: "the lifting is unique."
-- In type theory, this means: given a loop ℓ starting at base,
-- the element encode base ℓ : ℤ is uniquely determined.
-- This is just the fact that encode is a function — functions are deterministic.
-- Two equal loops lift to equal integers:

lift-preserves-equality : {p q : base ≡ base} → p ≡ q → encode base p ≡ encode base q
lift-preserves-equality h = cong (encode base) h

-- Conversely, two loops with the same winding number are equal:
-- This is the content of decode∘encode:
-- if winding p = winding q, then p = q.
-- (Since decode (encode p) = p for all p.)

same-winding-equal : {p q : base ≡ base}
                   → encode base p ≡ encode base q
                   → p ≡ q
same-winding-equal {p} {q} h =
  sym (decodeEncode base p) ∙ cong (decode base) h ∙ decodeEncode base q

{-
  What Cubical Agda demands here:
  - The fibration `helix : S¹ → Type` is defined by S¹-recursion: at base it is ℤ,
    and along loop it is `ua sucEquiv`. The `ua` here is univalence as a THEOREM
    (proved from Glue types), not an axiom. Without this, the fibration cannot
    be defined.
  - Transport along loop in the helix fibration computes to `sucℤ` definitionally:
    `transport (helix ∘ loop) n = sucℤ n`. This requires the computational content
    of `ua` — that transporting along `ua e` applies `e`. This definitional equality
    is what makes `encode-loop = refl` type-check.
  - The encode function uses `transport (cong helix p)` — a genuine computation,
    not a propositional assertion. The type checker reduces encode base loop to
    pos 1 by computation.
  - The decode function requires `PathP` (dependent paths) for the loop case:
    `decodeSquare : (n : ℤ) → PathP (λ i → base ≡ loop i) (intLoop (predℤ n)) (intLoop n)`.
    This is a dependent path over the path `loop : base ≡ base` in S¹.
  - Contrast with Coq: transport lacks definitional computation on `ua e`, so
    `encode loop = pos 1` would be a propositional, not definitional, equality.
  - Contrast with Lean 4: Eq is in Prop; encode and decode both exist, but they
    collapse all distinctions — every loop is refl, every winding number is pos 0. ✗
-}
