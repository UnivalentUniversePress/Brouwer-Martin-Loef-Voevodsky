{-
  Challenge 8 (Rounds 11 + 12): Univalence as a Theorem
  =======================================================
  "That is not only a theorem you prove — it is a computation that runs."
   — Achilles, Round 11 ("...Oh.")

  This file demands: the Glue type, which is primitive in Cubical Agda.
  ua : A ≃ B → A ≡ B is proved using Glue — a new type former that
  directly encodes equivalences as paths. The computation rule uaβ is
  then PROVED — a one-line propositional equality, a transport along a
  constant family — rather than postulated. It is NOT a definitional
  reduction rule of the schema; the genuine computational headline is
  CANONICITY (Huber 2019): because nothing here is an axiom, closed
  terms evaluate to values — no stuck terms. This is the centrepiece
  of Brouwer's vindication.
-}
{-# OPTIONS --cubical --safe #-}
module Ch15.UnivalenceTheorem where

open import BMV.Foundations.Prelude
open import BMV.Foundations.Equiv
  using (idEquiv; isEquiv; equivFun; invEq; _≃_)
open import BMV.Foundations.Isomorphism
  using (Iso; iso; isoToEquiv)
open import BMV.Foundations.Univalence
  using ( ua; uaβ; uaIdEquiv; pathToEquiv; pathToEquiv-ua; ua-pathToEquiv
        ; univalence; univalenceIso)
open import BMV.Data.Bool.Base using (Bool; true; false; not)
open import BMV.Data.Bool.Properties
  using (notEquiv; notEq; notnot; isSetBool)

-- ─── Univalence is a THEOREM ─────────────────────────────────────────────────
-- In Cubical Agda, ua : A ≃ B → A ≡ B is PROVED, not postulated.
-- The proof constructs a path via the Glue type:
--   ua e = λ i → Glue B (λ { (i = i0) → (A , e) ; (i = i1) → (B , idEquiv B) })
-- This is not magic: Glue is a primitive type former that witnesses that
-- transport along the path computes via the equivalence e.

-- ─── The ua function ─────────────────────────────────────────────────────────
-- We use the library's ua directly — it is a theorem, not a postulate.

ua-is-a-theorem : {A B : Type} → A ≃ B → A ≡ B
ua-is-a-theorem = ua
-- If ua were an axiom, it would have no definition.
-- In Cubical Agda, ua HAS a definition (via Glue).

-- ─── The uaβ computation rule ─────────────────────────────────────────────────
-- uaβ : (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
-- This is the KEY computation fact: transport along ua e agrees with e.
-- Its status: a PROVED propositional equality — in the library it is one
-- transport along a constant family (transportRefl), NOT a definitional
-- reduction rule. `refl` does not typecheck as a proof of uaβ.

-- Demonstration: transport along ua notEquiv agrees with not
uaβ-demo : (b : Bool) → transport (ua notEquiv) b ≡ not b
uaβ-demo b = uaβ notEquiv b
-- The cubical gain: on CLOSED inputs the left side actually evaluates —
-- normalising transport (ua notEquiv) true yields false (canonicity).
-- The equality proof itself remains propositional.

-- ─── The round-trip laws ──────────────────────────────────────────────────────
-- Univalence is an equivalence between paths and equivalences.
-- The round-trips demonstrate this.

-- Round-trip 1: ua (pathToEquiv p) ≡ p
-- (Going: path → equiv → path recovers the original path)
ua-roundtrip-1 : {A B : Type} (p : A ≡ B) → ua (pathToEquiv p) ≡ p
ua-roundtrip-1 = ua-pathToEquiv

-- Round-trip 2: pathToEquiv (ua e) ≡ e
-- (Going: equiv → path → equiv recovers the original equivalence)
ua-roundtrip-2 : {A B : Type} (e : A ≃ B) → pathToEquiv (ua e) ≡ e
ua-roundtrip-2 = pathToEquiv-ua

-- ─── ua of the identity equivalence is refl ───────────────────────────────────
-- This MUST hold for univalence to be consistent.
-- In Cubical Agda it holds as a theorem (proved by reduction).

ua-id-is-refl : {A : Type} → ua (idEquiv A) ≡ refl
ua-id-is-refl = uaIdEquiv

-- ─── The full univalence equivalence ─────────────────────────────────────────
-- (A ≡ B) ≃ (A ≃ B) is the univalence theorem as an equivalence.

univalence-theorem : {A B : Type} → (A ≡ B) ≃ (A ≃ B)
univalence-theorem = univalence
-- This is a theorem. In Coq + HoTT, this is an AXIOM.
-- The difference: in Cubical Agda, every piece of this equivalence
-- has a reduction rule. The equivFun of univalence is pathToEquiv,
-- which computes by the J rule. The invEq is ua, which computes via Glue.

-- ─── The Mole's concession (Round 12) ─────────────────────────────────────────
-- The Mole stares at the two columns.
-- Left column (Hilbert): "Assume univalence as an axiom."
-- Right column (Brouwer): ua e reduces to a term via Glue.
--
-- The difference in practice:

-- Classical (axiomatic) approach: transport (axiom-ua e) x does NOT reduce.
-- The term is stuck. You cannot compute with it.

-- Cubical approach: transport (ua e) x ≡ equivFun e x is PROVED (uaβ), and
-- on closed inputs the left side EVALUATES to a value — canonicity
-- guarantees that nothing is stuck.

-- The Mole's realization: the constructive proof has computational content
-- the classical proof lacks. He closes his ledger.

-- Demonstration of computation:
-- transport (ua notEquiv) true ≡ not true ≡ false
uaβ-computes-true : transport (ua notEquiv) true ≡ false
uaβ-computes-true = uaβ notEquiv true
-- The proof term uaβ notEquiv true is a propositional equality
-- "transport (ua notEquiv) true ≡ not true", and not true reduces to false.
-- Independently, the closed term transport (ua notEquiv) true itself
-- normalises to false.

uaβ-computes-false : transport (ua notEquiv) false ≡ true
uaβ-computes-false = uaβ notEquiv false

-- ─── Brouwer's ghost nods once ─────────────────────────────────────────────────
-- The Cubical interval gives univalence computational content.
-- This is not about consistency — both axiomatic and cubical univalence
-- are consistent. This is about COMPUTATION: the constructive proof runs.

-- Connecting to the grey chalk line:
-- Left column: A ≡ B is postulated from A ≃ B. (Stops here. Closed terms stick.)
-- Right column: ua e is defined via Glue; transport (ua e) x evaluates on
-- closed inputs, and uaβ proves the general equation.
-- Both columns prove the same PROPOSITIONS.
-- The constructive column has COMPUTATIONAL CONTENT the classical lacks.

{-
  What Cubical Agda demands here:
  - The Glue type is a primitive type former (not a user-defined type).
    ua is defined via Glue: ua e = λ i → Glue B {(i=i0)↦(A,e); (i=i1)↦(B,id)}.
    This means ua is a TERM with a NORMAL FORM — not an axiom.
  - uaβ is a propositional equality, PROVED (not postulated): in the library
    it is a single transport along a constant family — transportRefl. It is
    NOT a definitional reduction rule of the theory: `refl` does not prove it.
    The true computational headline is CANONICITY (Huber 2019): every closed
    term of Bool evaluates to true or false, so closed instances such as
    transport (ua notEquiv) true genuinely compute — no stuck terms.
  - In Coq + HoTT: Univalence is `Axiom univalence : ∀ A B, IsEquiv (@path_universe A B)`.
    A propositional uaβ is provable there too, but transport along
    (path_universe e) is STUCK on closed inputs: the axiom has no
    computational behaviour, and canonicity fails.
  - In Lean 4 + Mathlib: Eq.mpr and cast exist, but univalence is not a primitive;
    Lean 4's kernel does not reduce transport through univalence to apply the function.
  - The contrast is not logical (both systems prove the same theorems) but
    COMPUTATIONAL: only in Cubical Agda do closed terms built from ua
    evaluate to values.
  - This file demonstrates that univalence is a THEOREM by using `ua` as a defined
    function — if it were a postulate, it would have no definition body.
  - Brouwer's insight: constructive proofs carry computational content. Voevodsky's
    univalence axiom had the right TYPE but no computation rule. The cubical interval
    fulfils the promise by giving ua a body.
-}
