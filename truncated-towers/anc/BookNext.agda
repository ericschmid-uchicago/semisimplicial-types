{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookNext (ua : Univalence) where

-- Apply the test to the actual successor in BookThree. The first
-- family is constantly X, with no hypothesis on its homotopy level.
import BookThree as T3
import BookRepeat as Test
open import BookSST ua using (module Points; Iso)
open import BookThreeLevels ua using (isThree)

module After (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
             (s : T3.Over.Ready ua V E T) (d : ℕ) (X : Set) where
  B : Set
  B = T3.Over.Here.M ua V E T s (suc d)
  N : Set
  N = T3.Over.Here.Add.Out.M ua V E T s d (λ _ → X) (suc d)
  e : Iso N (Test.At.M ua d B X)
  e = T3.Over.Here.Add.labels ua V E T s d (λ _ → X)

  Reusable : Set₁
  Reusable = Test.At.Reindexed.All ua d B X N e

  necessary : B → Reusable → isThree X
  necessary = Test.At.Reindexed.exact ua d B X N e

  sufficient : isThree X → Reusable
  sufficient h = Test.At.Reindexed.forward ua d B X N e (Test.At.if-three ua d B X h)
