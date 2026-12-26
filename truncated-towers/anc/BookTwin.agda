{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTwin (ua : Univalence) where

-- The diagonal of a pair of complete labellings tests all families
-- in this encoding. The base may have arbitrary higher paths.
open import BookThreeLevels ua using (isThree; isThreeΣ)
open import BookSharp ua using (Enc; sufficient; path-test)
open import BookSST ua using (Iso; iso)
open FromUA ua

Double : Set → Set
Double A = Σ A (λ _ → A)

module Test (B : Set) (L : B → Set) (N : Set)
            (e : Iso N (Σ B (λ b → Double (L b)))) where
  open Iso e
  Local : Set
  Local = (b : B) → isThree (L b)

  Fits : (N → Set) → Set₁
  Fits W = (b : B) → Enc (λ p → W (inv (b , p)))

  Reusable : Set₁
  Reusable = (W : N → Set) → Fits W

  diagonal : (Σ B (λ b → Double (L b))) → Set
  diagonal (b , x , y) = x ≡ y

  probe : N → Set
  probe t = diagonal (fun t)

  extract : Fits probe → Local
  extract h b x = path-test x (restrict direct)
    where
    direct : Enc (λ p → diagonal (b , p))
    direct = subst (λ f → Enc (λ p → diagonal (f p)))
      (funExt {f = λ p → fun (inv (b , p))} {g = λ p → b , p}
        (λ p → rightInv (b , p))) (h b)
    restrict : Enc (λ p → diagonal (b , p)) → Enc (λ y → x ≡ y)
    restrict (U , H , bound , comparison) =
      U , (λ y → H (x , y)) , (λ y → bound (x , y)) ,
      (λ y → comparison (x , y))

  test : Reusable → Fits probe
  test r = r probe

  build : Local → Reusable
  build h W b = sufficient (isThreeΣ (h b) (λ _ → h b)) (λ p → W (inv (b , p)))

  complete : Fits probe → Reusable
  complete h = build (extract h)

-- A pair at every face is a pair of complete labellings.
module Faces (B I : Set) (F : B → I → Set) where
  L : B → Set
  L b = (i : I) → F b i
  Raw = Σ B (λ b → (i : I) → Double (F b i))
  Split = Σ B (λ b → Double (L b))
  unpack : Raw → Split
  unpack (b , a) = b , (λ i → fst (a i)) , (λ i → snd (a i))
  pack : Split → Raw
  pack (b , x , y) = b , λ i → x i , y i

  turn : {N : Set} → Iso N Raw → Iso N Split
  turn e = iso (λ z → unpack (Iso.fun e z)) (λ a → Iso.inv e (pack a))
    (λ a → cong unpack (Iso.rightInv e (pack a))) (Iso.leftInv e)

  module At (N : Set) (e : Iso N Raw) = Test B L N (turn e)

