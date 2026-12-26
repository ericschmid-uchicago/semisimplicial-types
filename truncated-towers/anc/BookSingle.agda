{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookSingle (ua : Univalence) where

open import BookThreeLevels ua using (isThree; isTwoRetract)
open import BookLevels ua using (isTwo; isTwoΣ; isContr→isTwo)
open import BookSharp ua using (Enc; sufficient)
open import BookSST ua using (Iso; iso)
open FromUA ua

isFour : Set → Set
isFour B = (x y : B) → isThree (x ≡ y)

module At (B : Set) (L : B → Set) where
  M = Σ B L
  Global : Set₁
  Global = (W : M → Set) (b : B) → Enc (λ x → W (b , x))

  bounded : ((b : B) → isThree (L b)) → Global
  bounded h W b = sufficient (h b) (λ x → W (b , x))

  module Recover (b : B) (x : L b) where
    W : M → Set
    W t = (b , x) ≡ t
    over : {t : M} (p : W t) → subst L (cong fst p) x ≡ snd t
    over refl = refl
    read : {y : L b} (p : W (b , y)) → cong fst p ≡ refl → x ≡ y
    read p a = sym (cong (λ q → subst L q x) a) ∙ over p
    beta : (p : W (b , x)) (e : p ≡ refl) →
      read p (cong (cong fst) e) ≡ refl
    beta .refl refl = refl

    module Test (h : isThree (b ≡ b)) (U : Set) (H : L b → U → Set)
          (low : ∀ y u → isTwo (H y u))
          (e : (y : L b) → Iso (W (b , y)) (Σ U (H y))) where
      u₀ = fst (Iso.fun (e x) refl)
      v₀ = snd (Iso.fun (e x) refl)
      decode : (y : L b) → H y u₀ → W (b , y)
      decode y v = Iso.inv (e y) (u₀ , v)
      origin : decode x v₀ ≡ refl
      origin = Iso.leftInv (e x) refl
      K : L b → Set
      K y = Σ (H y u₀) λ v → cong fst (decode y v) ≡ refl
      small : (y : L b) → isTwo (K y)
      small y = isTwoΣ (low y u₀) (λ v → h (cong fst (decode y v)) refl)
      lift : (y : L b) → x ≡ y → K y
      lift .x refl = v₀ , cong (cong fst) origin
      project : (y : L b) → K y → x ≡ y
      project y (v , q) = read (decode y v) q
      section : (y : L b) (p : x ≡ y) → project y (lift y p) ≡ p
      section .x refl = beta _ origin
      result : (y : L b) → isTwo (x ≡ y)
      result y = isTwoRetract (lift y) (project y) (section y) (small y)

    detect : isThree (b ≡ b) → Enc (λ a → W (b , a)) →
             (y : L b) → isTwo (x ≡ y)
    detect h (U , H , low , e) = Test.result h U H low e

  necessary : isFour B → Global → (b : B) → isThree (L b)
  necessary h g b x = Recover.detect b x (h b b) (g (Recover.W b x) b)

  module Reindexed (N : Set) (e : Iso N M) where
    Reusable : Set₁
    Reusable = (W : N → Set) (b : B) → Enc (λ a → W (Iso.inv e (b , a)))
    back : Reusable → Global
    back r W b = subst (λ f → Enc (λ a → W (f a)))
      (funExt {f = λ a → Iso.fun e (Iso.inv e (b , a))} {g = λ a → b , a}
        (λ a → Iso.rightInv e (b , a))) (r (λ z → W (Iso.fun e z)) b)
    forward : Global → Reusable
    forward g W = g (λ z → W (Iso.inv e z))

-- Without the base bound, even a disjoint family of paths would
-- force a truncation consequence. This is an implication, not an
-- assertion that a particular non-4-type has been constructed.
module Singleton (B : Set) (x : B) where
  L : B → Set
  L b = x ≡ b
  open At B L
  trivial : Global
  trivial W b = W (x , refl) , (λ _ _ → ⊤ {lzero}) ,
    (λ _ _ → isContr→isTwo (tt , λ _ → refl)) , step b
    where
    step : (t : B) (a : x ≡ t) →
      Iso (W (t , a)) (Σ (W (x , refl)) (λ _ → ⊤ {lzero}))
    step .x refl = iso (λ w → w , tt) fst (λ _ → refl) (λ _ → refl)

Unconditional : Set₁
Unconditional = (B : Set) (L : B → Set) → At.Global B L → (b : B) → isThree (L b)

consequence : Unconditional → (B : Set) → isFour B
consequence all B x = all B (Singleton.L B x) (Singleton.trivial B x)

