{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- EVIDENCE FOR PROPOSITION 4.4 OF THE NOTE (plain type theory, no
-- extension): at the numerals 0,1,2,3 the three constants Spec, M, res
-- are ordinary definitions and (VD-assoc) holds by refl.  The same text
-- with a variable level is rejected (FailVar.agda).
------------------------------------------------------------------------
module Numerals where

open import Agda.Primitive

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
{-# BUILTIN NATURAL ℕ #-}

record ⊤ {ℓ} : Set ℓ where
  constructor tt

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public
infixr 4 _,_

data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x
infix 4 _≡_

data ⊥ : Set where

data Fin : ℕ → Set where
  fz : ∀ {k} → Fin (suc k)
  fs : ∀ {k} → Fin k → Fin (suc k)

_<_ : ∀ {k} → Fin k → Fin k → Set
fz   < fz   = ⊥
fz   < fs y = ⊤ {lzero}
fs x < fz   = ⊥
fs x < fs y = x < y

infix 4 _↪_
_↪_ : ℕ → ℕ → Set
j ↪ k = Σ (Fin j → Fin k) λ f → (x y : Fin j) → x < y → fst-lt f x y
  where
  fst-lt : (Fin j → Fin k) → Fin j → Fin j → Set
  fst-lt f x y = f x < f y

H : ℕ → ℕ → Set
H i j = suc j ↪ suc i

infixr 19 _·_
_·_ : ∀ {i j k} → H i j → H j k → H i k
f · g = (λ x → fst f (fst g x)) ,
        (λ x y h → snd f (fst g x) (fst g y) (snd g x y h))

·-assoc : ∀ {i j k l} (f : H i j) (g : H j k) (h : H k l) →
          (f · g) · h ≡ f · (g · h)
·-assoc f g h = refl

-- level 0
Spec0 : Set₁
Spec0 = ⊤

M0 : Spec0 → ℕ → Set
M0 _ i = ⊤

res0 : (F : Spec0) {i j : ℕ} → M0 F i → H i j → M0 F j
res0 _ _ _ = tt

-- level 1
Spec1 : Set₁
Spec1 = Σ Spec0 λ F → M0 F 0 → Set

M1 : Spec1 → ℕ → Set
M1 (F , A) i = Σ (M0 F i) λ m → (f : H i 0) → A (res0 F m f)

res1 : (F : Spec1) {i j : ℕ} → M1 F i → H i j → M1 F j
res1 (F , A) (m , c) f = res0 F m f , λ g → c (f · g)

assoc1 : (F : Spec1) {i j k : ℕ} (m : M1 F i) (f : H i j) (g : H j k) →
         res1 F (res1 F m f) g ≡ res1 F m (f · g)
assoc1 F m f g = refl

-- level 2
Spec2 : Set₁
Spec2 = Σ Spec1 λ F → M1 F 1 → Set

M2 : Spec2 → ℕ → Set
M2 (F , A) i = Σ (M1 F i) λ m → (f : H i 1) → A (res1 F m f)

res2 : (F : Spec2) {i j : ℕ} → M2 F i → H i j → M2 F j
res2 (F , A) (m , c) f = res1 F m f , λ g → c (f · g)

assoc2 : (F : Spec2) {i j k : ℕ} (m : M2 F i) (f : H i j) (g : H j k) →
         res2 F (res2 F m f) g ≡ res2 F m (f · g)
assoc2 F m f g = refl

-- level 3
Spec3 : Set₁
Spec3 = Σ Spec2 λ F → M2 F 2 → Set

M3 : Spec3 → ℕ → Set
M3 (F , A) i = Σ (M2 F i) λ m → (f : H i 2) → A (res2 F m f)

res3 : (F : Spec3) {i j : ℕ} → M3 F i → H i j → M3 F j
res3 (F , A) (m , c) f = res2 F m f , λ g → c (f · g)

assoc3 : (F : Spec3) {i j k : ℕ} (m : M3 F i) (f : H i j) (g : H j k) →
         res3 F (res3 F m f) g ≡ res3 F m (f · g)
assoc3 F m f g = refl

-- level 4 (only the type of 4-truncated data)
Spec4 : Set₁
Spec4 = Σ Spec3 λ F → M3 F 3 → Set

-- The matching types of the note, M n S := M n S n, unfolded.
module _ (V : Set) where
  S1 : Spec1
  S1 = tt , λ _ → V

  -- M 1 S: the two endpoints of an edge
  M1-is : M1 S1 1 ≡ Σ ⊤ (λ _ → (v : H 1 0) → V)
  M1-is = refl

  module _ (E : M1 S1 1 → Set) where
    S2 : Spec2
    S2 = S1 , E

    -- M 2 S: the boundary of a triangle
    M2-is : M2 S2 2 ≡
            Σ (Σ ⊤ (λ _ → (v : H 2 0) → V))
              (λ b → (e : H 2 1) → E (tt , λ v → snd b (e · v)))
    M2-is = refl

    module _ (T : M2 S2 2 → Set) where
      S3 : Spec3
      S3 = S2 , T

      -- M 3 S: the boundary of a tetrahedron
      M3-is : M3 S3 3 ≡
              Σ (Σ (Σ ⊤ (λ _ → (v : H 3 0) → V))
                   (λ b → (e : H 3 1) → E (tt , λ v → snd b (e · v))))
                (λ b → (t : H 3 2) →
                   T ((tt , λ v → snd (fst b) (t · v)) , λ e → snd b (t · e)))
      M3-is = refl
