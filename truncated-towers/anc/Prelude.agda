{-# OPTIONS --without-K --safe #-}
module Prelude where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_)

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
{-# BUILTIN NATURAL ℕ #-}

record ⊤ {ℓ : Level} : Set ℓ where
  constructor tt

record Σ {a b : Level} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public
infixr 4 _,_

data _≡_ {a : Level} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x
infix 4 _≡_


sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

_∙_ : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q
infixr 8 _∙_

∙-reflʳ : ∀ {a} {A : Set a} {x y : A} (p : x ≡ y) → p ∙ refl ≡ p
∙-reflʳ refl = refl

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} →
       x ≡ y → f x ≡ f y
cong f refl = refl

subst : ∀ {a b} {A : Set a} (B : A → Set b) {x y : A} → x ≡ y → B x → B y
subst B refl u = u


pair≡ : ∀ {a b} {A : Set a} {B : A → Set b} {x y : A} {u : B x} {v : B y}
        (p : x ≡ y) → subst B p u ≡ v → (x , u) ≡ (y , v)
pair≡ refl refl = refl

subst-Π : ∀ {a b c} {A : Set a} {H : Set b} (P : A → H → Set c)
          {x y : A} (p : x ≡ y) (c : (h : H) → P x h) (h : H) →
          subst (λ a → (h : H) → P a h) p c h
          ≡ subst (λ a → P a h) p (c h)
subst-Π P refl c h = refl


Funext : Set₁
Funext = {A : Set} {B : A → Set} {f g : (x : A) → B x} →
         ((x : A) → f x ≡ g x) → f ≡ g
