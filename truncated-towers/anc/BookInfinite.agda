{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookInfinite (ua : Univalence) where

-- Compatible sequences in Book HoTT. There is no coinduction,
-- postulated limit constructor, or use of large function extensionality.
open import BookTwo ua
open import BookTwoCoherence ua
open import BookLevels ua using (isTwo; isContr→isTwo)
open import BookSST ua using (_↪_; _∘_; module Points; Iso; iso)
private variable j k : ℕ

Threads : (F : ℕ → Set₁) → ((n : ℕ) → F (suc n) → F n) → Set₁
Threads F down = Σ ((n : ℕ) → F n) λ a → (n : ℕ) → down n (a (suc n)) ≡ a n

module Extend (F : ℕ → Set₁) (down : (n : ℕ) → F (suc n) → F n)
              (up : (n : ℕ) → F n → F (suc n))
              (law : (n : ℕ) (x : F n) → down n (up n x) ≡ x) where
  fromZero : F 0 → Threads F down
  fromZero x = a , λ n → law n (a n)
    where
    a : (n : ℕ) → F n
    a zero = x
    a (suc n) = up n (a n)

module Sequence (F : ℕ → Set₁) (down : (n : ℕ) → F (suc n) → F n) where
  prefix : Threads (λ n → F (suc n)) (λ n → down (suc n)) → Threads F down
  prefix (a , p) = b , q
    where
    b : (n : ℕ) → F n
    b zero = down 0 (a 0)
    b (suc n) = a n
    q : (n : ℕ) → down n (b (suc n)) ≡ b n
    q zero = refl
    q (suc n) = p n

realise : (F : ℕ → Set₁) (down : (n : ℕ) → F (suc n) → F n)
          (up : (n : ℕ) → F n → F (suc n))
          (law : (n : ℕ) (x : F n) → down n (up n x) ≡ x) →
          (n : ℕ) (x : F n) → Σ (Threads F down) λ a → fst a n ≡ x
realise F down up law zero x = Extend.fromZero F down up law x , refl
realise F down up law (suc n) x with
  realise (λ m → F (suc m)) (λ m → down (suc m)) (λ m → up (suc m)) (λ m → law (suc m)) n x
... | a , p = Sequence.prefix F down a , p

SST∞ : Set₁
SST∞ = Threads SST truncate

terminal : (n : ℕ) → SST n → SST (suc n)
terminal zero _ = ⊤ {lzero}
terminal 1 V = V , λ _ → ⊤ {lzero}
terminal 2 (V , E) = V , E , (λ _ → ⊤ {lzero}) , tt
terminal (suc (suc (suc n))) (V , E , T , t) =
  V , E , T , t , λ _ → ⊤ {lzero} , isContr→isTwo (tt , λ _ → refl)

rollback : (n : ℕ) (x : SST n) → truncate n (terminal n x) ≡ x
rollback zero x = refl
rollback 1 x = refl
rollback 2 x = refl
rollback (suc (suc (suc n))) x = refl

cover : (n : ℕ) (x : SST n) → Σ SST∞ λ a → fst a n ≡ x
cover = realise SST truncate terminal rollback

-- The next family is over the whole previous matching object.
module At (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
          (n : ℕ) (t : Over.Tower V E T n) where
  open Over V E T
  open Resolve (result n t)
  d′ = arity n

  module Add (Y : M d′ → Set) (h : (x : M d′) → isTwo (Y x)) where
    module G = Repack (result n t) d′ Y h
    open Layer d′ Y
    t′ : Tower (suc n)
    t′ = t , λ x → Y x , h x

    module Next = Resolve (result (suc n) t′)
    Ordinary : ℕ → Set
    Ordinary k = Σ (M k) Usual

    labels : Iso (Next.M k) (Ordinary k)
    labels .Iso.fun (b , x , y) = (b , x) , Iso.fun (compare (b , x)) y
    labels .Iso.inv (x , y) = G.packN (x , Iso.inv (compare x) y)
    labels .Iso.rightInv (x , y) = cong (x ,_) (Iso.rightInv (compare x) y)
    labels .Iso.leftInv (b , x , y) = cong (λ v → b , x , v) (Iso.leftInv (compare (b , x)) y)

    pull : j ↪ k → Ordinary k → Ordinary j
    pull f (x , y) = act (can f) x , λ g →
      subst (λ v → Y (act v x)) (snd (unique (f ∘ g)) (can f ⋆ can g)) (y (f ∘ g))

    agrees : (f : j ↪ k) (z : Next.M k) →
      pull f (Iso.fun labels z) ≡ Iso.fun labels (Next.act (Next.can f) z)
    agrees f (b , x , y) = cong (act (can f) (b , x) ,_)
      (FromUA.funExt ua (natural f (b , x) y))

    infinite : Σ SST∞ λ a → fst a (suc (suc (suc (suc n)))) ≡ (V , E , T , t′)
    infinite = cover _ (V , E , T , t′)
