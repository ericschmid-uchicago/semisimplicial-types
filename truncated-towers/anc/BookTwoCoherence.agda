{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTwoCoherence (ua : Univalence) where

open import BookTwo ua
open import BookSST ua using (_↪_; one; _∘_; module Points; Iso)
open import BookCoherence ua using
  (Route; target; leaf; join; compose-ap; project-square; Boundary; Cell; module Image)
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

    module OnTop (d e : ℕ) (Y : M d → Set) (Z : Layer.N d Y e → Set) where
      open Layer.Top d Y e Z
      res : j ↪ k → top k → top j
      res f = pull (can f)

      res-unit : (x : top k) → res one x ≡ x
      res-unit x = cong (λ u → pull u x) (snd (unique one) idC)

      res-comp : (f : j ↪ k) (g : i ↪ j) (x : top k) →
                 res (f ∘ g) x ≡ res g (res f x)
      res-comp f g x = cong (λ u → pull u x) (alpha f g)

      -- The formerly assumed second law, on unrestricted total spaces.
      res-comp² : (f : j ↪ k) (g : i ↪ j) (h : l ↪ i) (x : top k) →
        res-comp (f ∘ g) h x ∙ cong (res h) (res-comp f g x)
        ≡ res-comp f (g ∘ h) x ∙ res-comp g h (res f x)
      res-comp² f g h x =
        cong (res-comp (f ∘ g) h x ∙_)
          (compose-ap (λ u → pull u x) (res h) (alpha f g)
           ∙ sym (compose-ap (λ u → u ⋆ can h) observe (alpha f g)))
        ∙ project-square observe
          (alpha (f ∘ g) h) (cong (λ u → u ⋆ can h) (alpha f g))
          (alpha f (g ∘ h)) (cong (can f ⋆_) (alpha g h)) (square f g h)
        ∙ cong (res-comp f (g ∘ h) x ∙_) (compose-ap (can f ⋆_) observe (alpha g h))
        where
        observe = λ u → pull {f = f ∘ g ∘ h} u x

      restrict : Route j k → top k → top j
      restrict r = pull (eval r)

      restrict-join : (r : Route j k) (s : Route i j) (x : top k) →
                      restrict (join r s) x ≡ restrict s (restrict r x)
      restrict-join r s x = refl

      routes : (r s : Route j k) → target r ≡ target s → restrict r ≡ restrict s
      routes r s p = cong (forget′ (target r)) (isContr→isProp (overContr (target r))
        (liftRoute (target r) r refl) (liftRoute (target r) s p))
        where
        forget′ : (f : _ ↪ _) → Over f → top _ → top _
        forget′ f a = pull (snd a)

      higher : (f : j ↪ k) (n : ℕ) (b : Boundary (C f) n) →
               Cell (top k → top j) n (Image.boundary (pull {f = f}) n b)
      higher f = Image.realize pull (unique f)

      forget : (f : j ↪ k) → Over f → top k → top j
      forget f a = pull (snd a)

      forget-route : (f : j ↪ k) (r : Route j k) (p : f ≡ target r) →
                     forget f (liftRoute f r p) ≡ restrict r
      forget-route f r p = refl

      route-cells : (f : j ↪ k) (n : ℕ) (b : Boundary (Over f) n) →
                    Cell (top k → top j) n (Image.boundary (forget f) n b)
      route-cells f = Image.realize (forget f) (overContr f)

      -- In dimension two the four paths can be supplied independently.
      diamond : (f : j ↪ k) {a b c d : Over f}
                (p : a ≡ b) (q : b ≡ d) (r : a ≡ c) (s : c ≡ d) →
        cong (forget f) p ∙ cong (forget f) q ≡ cong (forget f) r ∙ cong (forget f) s
      diamond f {a} {b} {c} {d} p q r s =
        project-square (forget f) p q r s
          (isProp→isSet (isContr→isProp (overContr f)) a d (p ∙ q) (r ∙ s))

  -- An internal number of 2-type-valued extensions, with no bound on that
  -- number and no truncation assumed on V, E, T or the last two layers.
  module Final (n : ℕ) (X : Tower n) where
    open At (result n X) public

    module Arbitrary (Y : M (arity n) → Set)
                     (Z : Layer.N (arity n) Y (suc (arity n)) → Set) where
      open OnTop (arity n) (suc (arity n)) Y Z public



module Mixed (V : Set) (E : Points.P V 2 → Set)
             (T : Points.Edges.Q V E 3 → Set) =
  WithPlan V E T (Points.Edges.Skeleton.blank V E T)

-- Give the recursive family a single external interface at every
-- internal arity, even before the optional two arbitrary top layers.
module Core (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set)
            (n : ℕ) (t : Over.Tower V E T n) where
  open Mixed.Final V E T n t public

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

  route-cells : (f : j ↪ k) (r : ℕ) (b : Boundary (Over f) r) →
    Cell (M k → M j) r (Image.boundary {A = Over f} (λ u → act (snd u)) r b)
  route-cells f = Image.realize (λ u → act (snd u)) (overContr f)

Match : (n : ℕ) → SST n → ℕ → Set
Match zero _ k = ⊤ {lzero}
Match 1 V = Points.P V
Match 2 (V , E) = Points.Edges.Q V E
Match (suc (suc (suc n))) (V , E , T , t) = Core.M V E T n t

face : (n : ℕ) (X : SST n) → j ↪ k → Match n X k → Match n X j
face zero X f x = x
face 1 V = Points.p V
face 2 (V , E) = Points.Edges.q V E
face (suc (suc (suc n))) (V , E , T , t) = Core.res V E T n t

face-id : (n : ℕ) (X : SST n) (x : Match n X k) → face n X one x ≡ x
face-id zero _ _ = refl
face-id 1 _ _ = refl
face-id 2 _ _ = refl
face-id (suc (suc (suc n))) (V , E , T , t) x =
  cong (λ u → act u x) (snd (unique one) idC)
  where open Core V E T n t

face-comp : (n : ℕ) (X : SST n) (f : j ↪ k) (g : i ↪ j) (x : Match n X k) →
  face n X (f ∘ g) x ≡ face n X g (face n X f x)
face-comp zero _ _ _ _ = refl
face-comp 1 _ _ _ _ = refl
face-comp 2 _ _ _ _ = refl
face-comp (suc (suc (suc n))) (V , E , T , t) = Core.law V E T n t

face-comp² : (n : ℕ) (X : SST n) (f : j ↪ k) (g : i ↪ j) (h : l ↪ i)
             (x : Match n X k) →
  face-comp n X (f ∘ g) h x ∙ cong (face n X h) (face-comp n X f g x)
  ≡ face-comp n X f (g ∘ h) x ∙ face-comp n X g h (face n X f x)
face-comp² zero _ _ _ _ _ = refl
face-comp² 1 _ _ _ _ _ = refl
face-comp² 2 _ _ _ _ _ = refl
face-comp² (suc (suc (suc n))) (V , E , T , t) = Core.law² V E T n t
