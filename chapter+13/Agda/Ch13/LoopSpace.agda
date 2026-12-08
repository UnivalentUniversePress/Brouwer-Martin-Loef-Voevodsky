{-# OPTIONS --cubical --safe #-}

{-
  Challenge 1: The Loop Space
  ===========================
  "So a loop is a path from base to base — I know that from Chapter 12.
   But which integer corresponds to *this* loop?"
                              — Achilles, Around and Around, Round 1

  This file demands: the loop space ΩS¹ ≡ (base ≡ base) as a genuine type
  (not a proposition), plus a proof that loop ≠ refl — which requires
  the computational content of univalence to make transport-helix-loop
  reduce definitionally to sucℤ.
-}

module Ch13.LoopSpace where

open import BMV.Foundations.Prelude
  using (refl; sym; _∙_; cong; transport; subst; isProp; isSet
        ; isContr; _,_; funExt; transportRefl; Type; _≡_)
open import BMV.HITs.S1.Base
  using (S¹; base; loop; helix; encode; ΩS¹; winding)
open import BMV.Data.Int.Base
  using (ℤ; pos; negsuc; sucℤ)
open import BMV.Data.Int.Properties
  using (isSetℤ; posNotnegsuc; injPos)
open import BMV.Data.Nat.Properties
  using (znots; snotz)
open import BMV.Data.Empty.Base
  using (⊥)

-- ──────────────────────────────────────────────────────────────────
-- §1.1  The loop space as a type
-- ──────────────────────────────────────────────────────────────────

-- The loop space of S¹ at base: paths from base to base.
-- This is a genuine type (not a proposition): distinct integers
-- correspond to genuinely distinct elements.
ΩS¹-def : Type₀
ΩS¹-def = base ≡ base

-- The library's ΩS¹ is the same type.
ΩS¹≡def : ΩS¹ ≡ ΩS¹-def
ΩS¹≡def = refl

-- The canonical generator: the loop path constructor of S¹.
generator : ΩS¹
generator = loop

-- ──────────────────────────────────────────────────────────────────
-- §1.2  The loop is non-trivial
-- ──────────────────────────────────────────────────────────────────

-- Key fact: encode base loop = pos 1
-- This holds definitionally in Cubical Agda via the Glue-type computation
-- for transport along ua (the successor equivalence on ℤ).
encode-loop-is-one : encode base loop ≡ pos 1
encode-loop-is-one = refl

-- Key fact: encode base refl = pos 0
encode-refl-is-zero : encode base refl ≡ pos 0
encode-refl-is-zero = refl

-- The loop is not equal to refl.
-- Proof: if loop ≡ refl, then encode base loop ≡ encode base refl,
-- i.e., pos 1 ≡ pos 0; then injPos gives 1 ≡ 0 as naturals,
-- which contradicts snotz.
loop-non-trivial : (loop ≡ refl) → ⊥
loop-non-trivial h = snotz (injPos (cong (encode base) h))
  -- cong (encode base) h : encode base loop ≡ encode base refl
  --                      ≡ pos 1 ≡ pos 0   (definitionally)
  -- injPos : pos a ≡ pos b → a ≡ b
  --          gives  1 ≡ 0 : ℕ
  -- snotz  : ¬ (suc n ≡ 0)
  --          gives ⊥

-- ──────────────────────────────────────────────────────────────────
-- §1.3  The winding number as the first circuit
-- ──────────────────────────────────────────────────────────────────

-- Winding is the same as encode base:
winding-is-encode-base : winding ≡ encode base
winding-is-encode-base = refl

-- The velodrome scoreboard: one lap clockwise = +1
one-lap : winding loop ≡ pos 1
one-lap = refl

-- One lap anticlockwise = -1
one-lap-reverse : winding (sym loop) ≡ negsuc 0
one-lap-reverse = refl

{-
  What Cubical Agda demands here:
  - The loop space ΩS¹ = (base ≡ base) is a genuine Type₀, not a Prop.
    The interval-based identity type in Cubical Agda distinguishes elements
    by their homotopy class — the Glue-type computation makes encode
    definitionally sensitive to which loop you apply it to.
  - loop-non-trivial uses that encode base loop ≡ pos 1 and
    encode base refl ≡ pos 0 both hold definitionally (as refl),
    so the contradiction 1 ≡ 0 (as naturals) is derived without any axiom
    invocation — it follows from the computational content of ua.
  - Contrast with Coq/HoTT: loop ≠ refl is provable but requires
    the full encode-decode theorem to produce the contradiction;
    the computation is propositional rather than definitional.
  - Contrast with Lean 4: ΩS¹ lives in Prop (since Eq is in Prop),
    so loop and refl are propositionally equal; loop-non-trivial
    cannot even be stated, let alone proved. Content is lost. ✗
-}
