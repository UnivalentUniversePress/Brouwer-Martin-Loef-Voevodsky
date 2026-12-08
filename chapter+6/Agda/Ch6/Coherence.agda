{-# OPTIONS --cubical --safe #-}

{-
  Challenge 4: Coherence
  ======================
  "In HoTT, the pentagon is a theorem — proved by path induction
   applied to each of the four paths in turn. At the base case, all
   four paths are reflexivity, and both routes through the pentagon
   reduce to reflexivity, where they agree. The proof produces a
   specific 3-path witnessing that path A equals path B. A term on
   the third floor."
                                    — Crab, The Keeper's Staircase

  This file demands: that the Mac Lane pentagon coherence be proved
  as a theorem (a 3-path), not assumed as an axiom. The five iron
  stays of the lamp housing — visible through the window at the second
  landing — form exactly this pentagon: two routes between any two
  mounting points must produce equivalent tension. The coherence has
  held the lamp in place for a century; in HoTT it holds because J
  reduces all cases to reflexivity.
-}

module Ch6.Coherence where

open import BMV.Core.Primitives
  using (I; i0; i1; Level)
open import BMV.Foundations.Prelude
  using ( Type; _≡_; refl; sym; _∙_; _∙∙_∙∙_
        ; cong; cong₂; J; doubleCompPath≡compPath)
open import BMV.Foundations.GroupoidLaws
  using ( assoc; lUnit; rUnit; lCancel; rCancel
        ; symInvo; symDistr; pentagonIdentity)

open import Ch6.Homotopies using (_▷_; _◁_; _⊡_)

private
  variable
    ℓ : Level
    A : Type ℓ
    a b c d e : A

-- ──────────────────────────────────────────────────────────────────
-- §4.1  The five vertices of the Mac Lane pentagon
-- ──────────────────────────────────────────────────────────────────

-- Achilles counts: five ways to bracket p ∙ q ∙ r ∙ s.
-- Crab: "Five vertices. Between adjacent vertices, the associator
--        provides a 2-path. From the leftmost bracketing to the
--        rightmost, there are two distinct routes."
--
-- Convention note: in BMV.Foundations.GroupoidLaws,
--   assoc p q r : p ∙ (q ∙ r) ≡ (p ∙ q) ∙ r
-- (The ∙ operator is right-associative for display in the index.)
-- So sym (assoc p q r) : (p ∙ q) ∙ r ≡ p ∙ (q ∙ r).

module MacLanePentagon
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
  where

  -- The five vertices:
  V₁ : a ≡ e  ;  V₁ = ((p ∙ q) ∙ r) ∙ s
  V₂ : a ≡ e  ;  V₂ = (p ∙ (q ∙ r)) ∙ s
  V₃ : a ≡ e  ;  V₃ = (p ∙ q) ∙ (r ∙ s)
  V₄ : a ≡ e  ;  V₄ = p ∙ ((q ∙ r) ∙ s)
  V₅ : a ≡ e  ;  V₅ = p ∙ (q ∙ (r ∙ s))

  -- ──────────────────────────────────────────────────────────────
  -- §4.2  The five edges: associators (possibly whiskered)
  -- ──────────────────────────────────────────────────────────────

  -- Bottom route: V₁ → V₂ → V₄ → V₅ (three steps)
  -- b₁: associate the first three paths (right-associate p,q,r), whisker by s
  b₁ : V₁ ≡ V₂  ;  b₁ = sym (assoc p q r) ▷ s
  -- b₂: associate p with the grouped (q∙r),s
  b₂ : V₂ ≡ V₄  ;  b₂ = sym (assoc p (q ∙ r) s)
  -- b₃: whisker p on the left, associate q,r,s
  b₃ : V₄ ≡ V₅  ;  b₃ = p ◁ sym (assoc q r s)

  -- Top route: V₁ → V₃ → V₅ (two steps)
  -- a₁: associate (p∙q) with r,s
  a₁ : V₁ ≡ V₃  ;  a₁ = sym (assoc (p ∙ q) r s)
  -- a₂: associate p with q,(r∙s)
  a₂ : V₃ ≡ V₅  ;  a₂ = sym (assoc p q (r ∙ s))

  -- ──────────────────────────────────────────────────────────────
  -- §4.3  The two routes through the pentagon
  -- ──────────────────────────────────────────────────────────────

  -- Path A: the "top" route (two associators)
  pathA : V₁ ≡ V₅
  pathA = a₁ ∙ a₂

  -- Path B: the "bottom" route (three associators, two whiskered)
  pathB : V₁ ≡ V₅
  pathB = b₁ ∙ b₂ ∙ b₃

  -- ──────────────────────────────────────────────────────────────
  -- §4.4  The pentagon coherence — a 3-path
  -- ──────────────────────────────────────────────────────────────

  -- Crab: "The proof produces a specific 3-path witnessing that
  --        path A equals path B. A term on the third floor."
  --
  -- Proof strategy: use pentagonIdentity from GroupoidLaws, which
  -- states:
  --   assoc p q (r∙s) ∙ assoc (p∙q) r s
  --   ≡ cong(p∙_)(assoc q r s) ∙∙ assoc p (q∙r) s ∙∙ cong(_∙s)(assoc p q r)
  -- We manipulate via symDistr and doubleCompPath≡compPath to reach
  -- the pathA ≡ pathB form.

  pentagon : pathA ≡ pathB
  pentagon =
    let A = assoc p q (r ∙ s)
        B = assoc (p ∙ q) r s
        C = cong (p ∙_) (assoc q r s)
        D = assoc p (q ∙ r) s
        E = cong (_∙ s) (assoc p q r)
        step1 : pathA ≡ sym (A ∙ B)
        step1 = sym (symDistr A B)
        step2 : sym (A ∙ B) ≡ sym (C ∙∙ D ∙∙ E)
        step2 = cong sym (pentagonIdentity p q r s)
        step3 : sym (C ∙∙ D ∙∙ E) ≡ sym (C ∙ D ∙ E)
        step3 = cong sym (doubleCompPath≡compPath C D E)
        step4 : sym (C ∙ D ∙ E) ≡ sym E ∙ sym D ∙ sym C
        step4 = symDistr C (D ∙ E)
              ∙ cong (_∙ sym C) (symDistr D E)
              ∙ sym (assoc (sym E) (sym D) (sym C))
        step5 : sym E ∙ sym D ∙ sym C ≡ pathB
        step5 = refl
    in step1 ∙ step2 ∙ step3 ∙ step4 ∙ step5

-- ──────────────────────────────────────────────────────────────────
-- §4.5  The coherence is a theorem, not an axiom
-- ──────────────────────────────────────────────────────────────────

-- Achilles: "And for five composable paths, there would be a
--             four-dimensional coherence condition?"
-- Crab: "The Stasheff associahedron K₄. A solid with fourteen faces.
--         For n+2 composable paths, K_n. One polytope in each
--         dimension, without end."

-- In classical category theory, each coherence condition must be
-- listed and verified separately. In HoTT, they all follow from J:
-- the pentagon is proved by four J-applications (one per path),
-- the next coherence by five, and so on. No new principle is added.

-- Basic associativity as a 2-path:
assoc-is-2path : (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
               → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
assoc-is-2path p q r = sym (assoc p q r)

-- The unit coherence (triangle identity):
-- (refl ∙ p) ∙ q ≡ refl ∙ (p ∙ q)
-- This is a 3-path — the triangle identity of monoidal categories.
triangle-coherence : (p : a ≡ b) (q : b ≡ c)
                   → (refl ∙ p) ∙ q ≡ refl ∙ (p ∙ q)
triangle-coherence p q =
  -- (refl ∙ p) ∙ q
  -- ≡ p ∙ q        [by lUnit applied twice]
  -- ≡ refl ∙ (p ∙ q)  [by lUnit]
  cong (_∙ q) (sym (lUnit p)) ∙ lUnit (p ∙ q)

-- ──────────────────────────────────────────────────────────────────
-- §4.6  The lamp housing: a physical pentagon
-- ──────────────────────────────────────────────────────────────────

-- Achilles looks through the window at the five iron stays visible
-- through the lighthouse's upper glazing: a pentagon of shadow and
-- warm light, five stays connecting adjacent mounting points.
-- Two routes from any one mounting point to the opposite one.
-- The bracing must be consistent: the two routes must agree.

-- This is precisely the pentagon coherence: pathA ≡ pathB.
-- The lamp has been held in place by this geometric constraint for
-- a hundred years. The pentagon coherence has been "holding" path
-- composition in place since the J-rule was written down.

{-
  What Cubical Agda demands here:
  - The pentagon coherence must be proved as a specific 3-path term;
    the type checker demands the full proof tree, verifying each step.
  - pentagonIdentity from BMV.Foundations.GroupoidLaws is itself
    a proved theorem (not a postulate) in the foundation; we
    use it as a lemma, but it was proved from J.
  - symDistr and doubleCompPath≡compPath are required to convert
    between the library's direction conventions (assoc goes right-
    to-left) and the standard pentagon presentation.
  - The whiskering operations _▷_ and _◁_ (from Ch6.Homotopies) are
    needed to construct the edge 2-paths of the pentagon.
  - Contrast with Coq: the pentagon must also be proved (not assumed);
    the proof is structurally similar; pentagonIdentity is available
    in the HoTT library as a proved lemma.
  - Contrast with Lean 4: associativity of Eq composition holds by
    proof-irrelevance (Subsingleton.elim); the pentagon is trivially
    true but carries no information; the 3-path is collapsed to refl.
-}
