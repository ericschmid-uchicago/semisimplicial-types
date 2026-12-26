{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTriCoherence (ua : Univalence) where

-- The contraction paths of BookTwoCoherence for the stages of BookTri.
open import BookTri ua
open import BookSST ua using (_↪_; one; _∘_; module Points; Iso)
open import BookCoherence ua using (Route; target; leaf; join)
open FromUA ua
private variable i j k l : ℕ

module WithPlan (V : Set) (E : Points.P V 2 → Set)
             (T : Points.Edges.Q V E 3 → Set)
             (sheet : Points.Edges.Skeleton.Profile V E T) where
  open Plan V E T sheet
  module At (S : Stage) where
    open Resolve S public

    eval : (r : Route j k) → C (target r)
    eval (leaf f) = can f
    eval (join r s) = eval r ⋆ eval s

    -- Normalize also when composites are only propositionally equal.
    -- The equality goes in the singleton, not through a cast of actions.
    Over : j ↪ k → Set
    Over f = Σ (Σ (_ ↪ _) (λ g → f ≡ g)) λ t → C (fst t)

    overContr : (f : j ↪ k) → isContr (Over f)
    overContr f = isContrΣ (isContrSingl f) (λ t → unique (fst t))

    liftRoute : (f : j ↪ k) (r : Route j k) → f ≡ target r → Over f
    liftRoute f r p = (target r , p) , eval r

    -- Avoid normalizing the nested contractions in every pasted path.
    -- The defining equation remains available as a path.
    abstract
      alpha : (f : j ↪ k) (g : i ↪ j) → can (f ∘ g) ≡ can f ⋆ can g
      alpha f g = snd (unique (f ∘ g)) (can f ⋆ can g)

      alpha-eq : (f : j ↪ k) (g : i ↪ j) →
                 alpha f g ≡ snd (unique (f ∘ g)) (can f ⋆ can g)
      alpha-eq f g = refl

    -- The two composites agree before observing them in a higher type.
    square : (f : j ↪ k) (g : i ↪ j) (h : l ↪ i) →
      alpha (f ∘ g) h ∙ cong (λ u → u ⋆ can h) (alpha f g)
      ≡ alpha f (g ∘ h) ∙ cong (can f ⋆_) (alpha g h)
    square f g h = isProp→isSet (isContr→isProp (unique (f ∘ g ∘ h))) _ _ _ _
