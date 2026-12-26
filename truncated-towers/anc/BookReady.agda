{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookReady (ua : Univalence) where

open import BookSST ua using (module Points)
open import BookThreeLevels ua using (isThree; isTwo→isThree)
open import BookRelative ua using (new)
open import BookSharp ua using (sufficient)
open import BookSingle ua using (module At)

-- A fibre of a small 3-type over a 3-type is a 3-type.
fibre : (B : Set) (L : B → Set) → isThree B → isThree (Σ B L) →
        (b : B) → isThree (L b)
fibre B L h u = At.necessary B L (λ x y → isTwo→isThree (h x y)) restrict
  where
  restrict : At.Global B L
  restrict W b with sufficient u W
  ... | U , H , w , e = U , (λ x → H (b , x)) ,
                        (λ x → w (b , x)) , (λ x → e (b , x))

open import BookThree ua using (module Over)

-- Test the actual successor, with no bound on the first three layers.
module Stage (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
             (s : Over.Ready V E T) (d : ℕ) where
  open Over V E T using (Good; module Here)
  open Here s using (M; RelativeBoundary; height; pair; module Add)

  module For (Y : M d → Set) where
    module A = Add d Y
    CanRepeat = Good A.nextState
    Bounded = (x : M d) → isThree (Y x)

    give : Bounded → CanRepeat
    give h = A.Again.good h

    read : CanRepeat → Bounded
    read h ((b , v) , w) =
      fibre (RelativeBoundary b) (λ z → Y (pair b z)) (height b) (h new b) (v , w)

