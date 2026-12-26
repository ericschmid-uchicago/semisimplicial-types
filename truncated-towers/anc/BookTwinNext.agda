{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTwinNext (ua : Univalence) where

open import BookSST ua using (_↪_; module Points)
open import BookTwin ua using (Double; module Faces)
open import BookVisible ua using (module At; face-dec)
open import BookThree ua using (module Over)

-- k is unrestricted. For a second family on the next boundary take
-- k = suc d. No choice of a point of the old boundary is required.
module After (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
             (s : Over.Ready V E T) (d k : ℕ) where
  open Over.Here V E T s using (M; act; can; module Add)
  module For (Y : M d → Set) where
    F : M k → d ↪ k → Set
    F b i = Y (act (can i) b)
    module A = Add d (λ x → Double (Y x))
    module G = Faces.At (M k) (d ↪ k) F (A.Out.M k) A.labels
    module Single = Add d Y
    module Base = At (d ↪ k) (M k) F
    module Ordinary = Base.Reindexed (Single.Out.M k) Single.labels

    open G public using (Fits; probe; Reusable; complete; test)
    open Base public using (Visible)
    detect : Fits probe → Visible
    detect h = Base.expose (face-dec d k) (G.extract h)
    build : Visible → Reusable
    build h = G.build (Base.bound h)
    forget-twin : Fits probe → Ordinary.Reusable
    forget-twin h = Ordinary.sufficient (detect h)

