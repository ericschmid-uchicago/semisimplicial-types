{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookFourCoherence (ua : Univalence) where

open import BookFour ua using (SST; module Over)
open import BookTriRelative ua using (module Relative)
open import BookSST ua using (_↪_; one; _∘_; module Points)
open import BookCoherence ua using (compose-ap; project-square; Boundary; Cell; module Image)
private variable i j k l : ℕ

module Core (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
            (s : Relative.State V E T) where
  open Relative.At V E T s public using (M; act; can; _⋆_; unique; alpha; square; overContr; idC)
    renaming (Over to ActionsAt)

  res : j ↪ k → M k → M j
  res f = act (can f)

  law : (f : j ↪ k) (g : i ↪ j) (x : M k) → res (f ∘ g) x ≡ res g (res f x)
  law f g x = cong (λ u → act u x) (alpha f g)

  law² : (f : j ↪ k) (g : i ↪ j) (h : l ↪ i) (x : M k) →
    law (f ∘ g) h x ∙ cong (res h) (law f g x)
    ≡ law f (g ∘ h) x ∙ law g h (res f x)
  law² f g h x =
    cong (law (f ∘ g) h x ∙_)
      (compose-ap (λ u → act u x) (res h) (alpha f g)
       ∙ sym (compose-ap (λ u → u ⋆ can h) obs (alpha f g)))
    ∙ project-square obs
      (alpha (f ∘ g) h) (cong (λ u → u ⋆ can h) (alpha f g))
      (alpha f (g ∘ h)) (cong (can f ⋆_) (alpha g h)) (square f g h)
    ∙ cong (law f (g ∘ h) x ∙_) (compose-ap (can f ⋆_) obs (alpha g h))
    where
    obs = λ u → act {f = f ∘ g ∘ h} u x

  route-cells : (f : j ↪ k) (r : ℕ) (b : Boundary (ActionsAt f) r) →
    Cell (M k → M j) r (Image.boundary {A = ActionsAt f} (λ u → act (snd u)) r b)
  route-cells f = Image.realize (λ u → act (snd u)) (overContr f)

Match : (n : ℕ) → SST n → ℕ → Set
Match zero _ k = ⊤ {lzero}
Match 1 V = Points.P V
Match 2 (V , E) = Points.Edges.Q V E
Match (suc (suc (suc n))) (V , E , T , t) = Core.M V E T (fst (Over.result V E T n t))

face : (n : ℕ) (X : SST n) → j ↪ k → Match n X k → Match n X j
face zero X f x = x
face 1 V = Points.p V
face 2 (V , E) = Points.Edges.q V E
face (suc (suc (suc n))) (V , E , T , t) = Core.res V E T (fst (Over.result V E T n t))

face-id : (n : ℕ) (X : SST n) (x : Match n X k) → face n X one x ≡ x
face-id zero _ _ = refl
face-id 1 _ _ = refl
face-id 2 _ _ = refl
face-id (suc (suc (suc n))) (V , E , T , t) x =
  cong (λ u → act u x) (snd (unique one) idC)
  where open Core V E T (fst (Over.result V E T n t))

face-comp : (n : ℕ) (X : SST n) (f : j ↪ k) (g : i ↪ j) (x : Match n X k) →
  face n X (f ∘ g) x ≡ face n X g (face n X f x)
face-comp zero _ _ _ _ = refl
face-comp 1 _ _ _ _ = refl
face-comp 2 _ _ _ _ = refl
face-comp (suc (suc (suc n))) (V , E , T , t) = Core.law V E T (fst (Over.result V E T n t))

face-comp² : (n : ℕ) (X : SST n) (f : j ↪ k) (g : i ↪ j) (h : l ↪ i)
             (x : Match n X k) →
  face-comp n X (f ∘ g) h x ∙ cong (face n X h) (face-comp n X f g x)
  ≡ face-comp n X f (g ∘ h) x ∙ face-comp n X g h (face n X f x)
face-comp² zero _ _ _ _ _ = refl
face-comp² 1 _ _ _ _ _ = refl
face-comp² 2 _ _ _ _ _ = refl
face-comp² (suc (suc (suc n))) (V , E , T , t) = Core.law² V E T (fst (Over.result V E T n t))
