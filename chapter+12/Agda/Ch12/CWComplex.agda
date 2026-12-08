{-# OPTIONS --cubical --safe #-}

{-
  Challenge 6: CWComplex
  ======================
  "Four point constructors. Six path constructors. Any CW-complex
   is a HIT. The HIT's type theory guarantees the universal property
   automatically."
                                     — Tortoise, Building the Circle

  This file demands: 2-path constructors for the Torus (a square filler
  PathP over the boundary paths), which are natively available in
  Cubical Agda as functions I → I → A. The Torus from
  BMV.HITs.Torus.Base has constructors point, line1, line2, and
  square — where square is a PathP over a square boundary, a genuinely
  2-dimensional constructor unavailable in propositional equality systems.
-}

module Ch12.CWComplex where

open import BMV.Core.Primitives
  using (I; i0; i1; Level; ℓ-zero; _≡_; PathP)
open import BMV.Foundations.Prelude
  using ( Type; refl; sym; _∙_; cong; funExt
        ; isProp; isSet; _,_; Σ-syntax)
open import BMV.HITs.Torus.Base
  using (Torus; point; line1; line2; square)

private
  variable
    ℓ : Level

-- ──────────────────────────────────────────────────────────────────
-- §6.1  The torus as a CW-complex HIT
-- ──────────────────────────────────────────────────────────────────

{-
  The torus T² is specified by:
    data Torus : Type₀ where
      point  : Torus                          -- one 0-cell
      line1  : point ≡ point                  -- one 1-cell (horizontal)
      line2  : point ≡ point                  -- one 1-cell (vertical)
      square : PathP (λ i → line1 i ≡ line1 i) line2 line2   -- one 2-cell

  The 2-cell constructor square is a PathP over the square boundary:
  it fills the square whose top and bottom are line1, and whose left
  and right sides are line2. In type-theoretic terms, it is a proof
  that line2 ∙ refl ≡ refl ∙ line2 (commutativity of the two loops).

  In CW-complex language:
    - point is the unique 0-cell
    - line1 and line2 are the two 1-cells (attaching maps from S⁰ to point)
    - square is the 2-cell (attaching map from S¹ to the 1-skeleton)

  The HIT captures the entire cell structure, and the universal property
  (the eliminator) is the statement that maps out of Torus are exactly
  sections respecting all cells.
-}

-- ──────────────────────────────────────────────────────────────────
-- §6.2  The torus generators
-- ──────────────────────────────────────────────────────────────────

-- The unique 0-cell:
torus-point : Torus
torus-point = point

-- The two 1-cells:
torus-line1 : point ≡ point
torus-line1 = line1

torus-line2 : point ≡ point
torus-line2 = line2

-- The 2-cell (a PathP filling the square boundary):
torus-square : PathP (λ i → line1 i ≡ line1 i) line2 line2
torus-square = square

-- ──────────────────────────────────────────────────────────────────
-- §6.3  A simple CW-complex: the tetrahedron
-- ──────────────────────────────────────────────────────────────────

{-
  The tetrahedron has:
    - 4 vertices (0-cells): v₀, v₁, v₂, v₃
    - 6 edges (1-cells): one for each pair of vertices
    - 4 faces (2-cells): one for each triple of vertices

  As a HIT:
    data Tetrahedron : Type₀ where
      v₀ v₁ v₂ v₃ : Tetrahedron         -- 4 point constructors
      e₀₁ : v₀ ≡ v₁                      -- 6 path constructors
      e₀₂ : v₀ ≡ v₂
      e₀₃ : v₀ ≡ v₃
      e₁₂ : v₁ ≡ v₂
      e₁₃ : v₁ ≡ v₃
      e₂₃ : v₂ ≡ v₃
      -- 4 face constructors (2-path constructors) left as {!!}
      -- f₀₁₂ : PathP (λ i → e₀₁ i ≡ e₁₂ i) ...
      -- etc.

  We define the 0-skeleton and 1-skeleton here; the 2-skeleton (face
  constructors) would require PathP over the boundary triangle.
-}

-- We define Tetrahedron's 1-skeleton inline:
data Tetrahedron : Type₀ where
  v₀ v₁ v₂ v₃ : Tetrahedron
  e₀₁ : v₀ ≡ v₁
  e₀₂ : v₀ ≡ v₂
  e₀₃ : v₀ ≡ v₃
  e₁₂ : v₁ ≡ v₂
  e₁₃ : v₁ ≡ v₃
  e₂₃ : v₂ ≡ v₃
  -- 2-cell constructors would go here:
  -- f₀₁₂ : PathP (λ i → ...) ... ...
  -- Each 2-cell is a PathP over the triangle boundary.

-- ──────────────────────────────────────────────────────────────────
-- §6.4  The four vertices collapse to a single component
-- ──────────────────────────────────────────────────────────────────

{-
  The six edge constructors e₀₁, e₀₂, e₀₃, e₁₂, e₁₃, e₂₃ are paths
  that IDENTIFY the four vertices within Tetrahedron. Because the HIT
  has path constructors connecting all four vertices, Tetrahedron is
  CONNECTED: any two vertices are joined by a path.

  This is the key feature of HITs over discrete types: the path
  constructors introduce identifications that make the type topologically
  non-trivial. A discrete 4-element type (like Fin 4) is not connected;
  Tetrahedron (with its edge constructors) is.

  Proof that the vertices are path-connected: e₀₁ connects v₀ and v₁;
  e₀₂ connects v₀ and v₂; e₀₃ connects v₀ and v₃. So all four
  vertices are in the same path-connected component.
-}

-- All vertices are connected to v₀:
v₁-reaches-v₀ : v₁ ≡ v₀
v₁-reaches-v₀ = sym e₀₁

v₂-reaches-v₀ : v₂ ≡ v₀
v₂-reaches-v₀ = sym e₀₂

v₃-reaches-v₀ : v₃ ≡ v₀
v₃-reaches-v₀ = sym e₀₃

-- v₁ and v₂ are connected via v₀:
v₁-to-v₂ : v₁ ≡ v₂
v₁-to-v₂ = e₁₂

-- ──────────────────────────────────────────────────────────────────
-- §6.5  The general principle: every CW-complex is a HIT
-- ──────────────────────────────────────────────────────────────────

{-
  The CW-complex universal property (as a type comment):

  For any CW-complex X defined as a HIT with:
    - 0-cells: point constructors p₁, ..., pₙ : X
    - 1-cells: path constructors e₁, ..., eₘ : pᵢ ≡ pⱼ
    - 2-cells: 2-path constructors f₁, ..., fₖ : PathP ...
    - ...

  The eliminator for X states: to define a section s : (x : X) → P x,
  it suffices to provide:
    - for each 0-cell pᵢ: a value s(pᵢ) : P(pᵢ)
    - for each 1-cell eₙ: a PathP over eₙ connecting s(eₙ i0) and s(eₙ i1)
    - for each 2-cell fₖ: a SquareP (2-dimensional PathP) over fₖ
    - ...

  This is the HIT elimination rule, and it is the STATEMENT that X is
  freely generated by its cells. The type checker enforces the coherence
  obligations automatically — you cannot define a section that ignores
  the path constructors.

  Signature (schematic):
  CW-universal-property :
    (P : X → Type ℓ)
    → (on-0-cells : ∀ i → P (0-cell i))
    → (on-1-cells : ∀ e → PathP (λ j → P (1-cell e j)) ... ...)
    → (on-2-cells : ∀ f → SquareP ...)
    → (x : X) → P x
-}

{-
  What Cubical Agda demands here:
  - CW-complexes with 2-cells require 2-path constructors — elements
    of PathP types over the boundary paths. Cubical Agda handles these
    natively as functions I → I → A (square fillers). The Torus's
    square constructor is PathP (λ i → line1 i ≡ line1 i) line2 line2,
    which is a genuinely 2-dimensional witness.
  - The 2-cell obligation in the eliminator for Torus is a SquareP:
    a term living over the 2-dimensional face. In Cubical Agda this is
    a function I → I → P (square i j), which has definitional computation.
  - The tetrahedron's 1-skeleton is definable as a pure HIT with point
    and path constructors. Adding face constructors would require PathP
    over the triangle boundary — a 2-path constructor.
  - Contrast with Coq: Coq can define the torus via axioms (HoTT
    library T2); the 2-cell commutativity is a propositional path
    between paths; explicit rewriting required in eliminations.
  - Contrast with Lean 4: Lean 4 cannot define the torus as a native
    HIT; a quotient type encoding loses the 2-dimensional structure
    and the universal property in full generality.
-}
