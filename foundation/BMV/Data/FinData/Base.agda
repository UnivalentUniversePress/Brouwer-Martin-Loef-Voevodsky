{-# OPTIONS --cubical --safe #-}
{-
  Finite types, as an inductive family.

  Derived from Cubical.Data.FinData.Base in the
  agda/cubical library (v0.8, MIT licence;
  see foundation/LICENSE).
-}
module BMV.Data.FinData.Base where

open import BMV.Foundations.Prelude
import BMV.Data.Empty as ⊥
open import BMV.Data.Nat using (ℕ ; zero ; suc)
open import BMV.Relation.Nullary

private
  variable
    ℓ : Level
    A B : Type ℓ

data Fin : ℕ → Type₀ where
  zero : {n : ℕ} → Fin (suc n)
  suc  : {n : ℕ} (i : Fin n) → Fin (suc n)

¬Fin0 : ¬ Fin 0
¬Fin0 ()

rec : ∀{k} → (a0 aS : A) → Fin k → A
rec a0 aS zero = a0
rec a0 aS (suc x) = aS

FinVec : (A : Type ℓ) (n : ℕ) → Type ℓ
FinVec A n = Fin n → A
