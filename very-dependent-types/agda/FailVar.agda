{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- EXPECTED TO FAIL.  Numerals.agda for a variable level r, in plain
-- type theory: the clause for res at a successor needs (VD-assoc) at
-- the previous level as a DEFINITIONAL equation for a variable r.
-- This is the equation the note adds as a conversion rule.
------------------------------------------------------------------------
module FailVar where

open import Numerals using (ℕ; zero; suc; ⊤; tt; Σ; _,_; H; _·_)

Spec : ℕ → Set₁
M    : (r : ℕ) → Spec r → ℕ → Set
res  : (r : ℕ) (F : Spec r) {i j : ℕ} → M r F i → H i j → M r F j

Spec zero    = ⊤
Spec (suc r) = Σ (Spec r) λ F → M r F r → Set

M zero    _       i = ⊤
M (suc r) (F , A) i = Σ (M r F i) λ m → (f : H i r) → A (res r F m f)

res zero    _       _       _ = tt
res (suc r) (F , A) (m , c) f = res r F m f , λ g → c (f · g)
