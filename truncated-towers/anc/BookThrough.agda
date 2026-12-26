{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookThrough (ua : Univalence) where

-- Encodability after precomposition is equivalent to a pointwise
-- factorization through a small 3-type. No truncation operation is used.
open import BookSST ua using (Iso; iso)
open import BookSharp ua using (Enc; sufficient)
open import BookLevels ua using (isTwo)
open import BookThreeLevels ua using (isThree; isTwoRetract)
open FromUA ua

private
  propProp : {A : Set} → isProp (isProp A)
  propProp h k = funExt λ x → funExt λ y → isProp→isSet h x y (h x y) (k x y)

  propTwo : {A : Set} → isProp (isTwo A)
  propTwo = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ →
            isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → propProp

  -- Retain the points with 2-truncated paths to every point.
  module Core (T : Set) where
    Good : T → Set
    Good t = (w : T) → isTwo (t ≡ w)
    prop : (t : T) → isProp (Good t)
    prop _ = isPropΠ λ _ → propTwo
    K = Σ T Good
    up : (a b : K) → fst a ≡ fst b → a ≡ b
    up a b p = pair≡ p (prop (fst b) _ _)
    unit : (a b : K) (p : a ≡ b) → up a b (cong fst p) ≡ p
    unit (t , g) .(t , g) refl =
      cong (pair≡ {B = Good} {u = g} {v = g} refl)
        (isProp→isSet (prop t) g g (prop t g g) refl)
    height : isThree K
    height a b = isTwoRetract (cong fst) (up a b) (unit a b) (snd a (fst b))

  -- The based identity system argument, using a retract on paths.
  module Point (T : Set) (H : T → Set) (c : isContr (Σ T H)) where
    t = fst (fst c)
    h = snd (fst c)
    encode : (v : T) → t ≡ v → H v
    encode v p = subst H p h
    decode : (v : T) → H v → t ≡ v
    decode v w = cong fst (snd c (v , w))
    sec : (v : T) (p : t ≡ v) → decode v (encode v p) ≡ p
    sec .t refl = cong (cong fst) (isContr→isSet c _ _ (snd c (fst c)) refl)
    low : ((v : T) → isTwo (H v)) → Core.Good T t
    low k v = isTwoRetract (encode v) (decode v) (sec v) (k v)

module Along {X A : Set} (i : X → A) where
  Every : Set₁
  Every = (Y : A → Set) → Enc (λ x → Y (i x))
  Paths : Set₁
  Paths = (z : A) → Enc (λ x → z ≡ i x)
  Factor : Set₁
  Factor = Σ Set λ K → Σ (isThree K) λ _ →
           Σ (X → K) λ j → Σ (K → A) λ r → (x : X) → r (j x) ≡ i x

  paths : Every → Paths
  paths p z = p (λ a → z ≡ a)

  factor : Paths → Factor
  factor p = C.K , C.height , j , (λ k → fst (fst k)) , recovers
    where
    U : A → Set
    U z = fst (p z)
    T = Σ A U
    module C = Core T
    H : X → T → Set
    H x (z , u) = fst (snd (p z)) x u
    e : (z : A) (x : X) → Iso (z ≡ i x) (Σ (U z) (λ u → H x (z , u)))
    e z x = snd (snd (snd (p z))) x
    module At (x : X) where
      into : Σ T (H x) → Σ A (λ z → z ≡ i x)
      into ((z , u) , h) = z , Iso.inv (e z x) (u , h)
      combine : (z : A) → Σ (U z) (λ u → H x (z , u)) → Σ T (H x)
      combine z (u , h) = (z , u) , h
      out : Σ A (λ z → z ≡ i x) → Σ T (H x)
      out (z , q) = combine z (Iso.fun (e z x) q)
      section : (w : Σ T (H x)) → out (into w) ≡ w
      section ((z , u) , h) = cong (combine z) (Iso.rightInv (e z x) (u , h))
      c : isContr (Σ T (H x))
      c = isContrRetract into out section (isContrSingl′ (i x))
      module Q = Point T (H x) c
      good : C.Good Q.t
      good = Q.low λ t → fst (snd (snd (p (fst t)))) x (snd t)
    j : X → C.K
    j x = At.Q.t x , At.good x
    recovers : (x : X) → fst (fst (j x)) ≡ i x
    recovers x = refl

  build : Factor → Every
  build (K , h , j , r , q) Y =
    subst (λ g → Enc (λ x → Y (g x))) (funExt {f = λ x → r (j x)} {g = i} q)
      (pull (sufficient h (λ t → Y (r t))))
    where
    pull : Enc (λ t → Y (r t)) → Enc (λ x → Y (r (j x)))
    pull (U , H , low , e) = U , (λ x → H (j x)) , (λ x → low (j x)) , (λ x → e (j x))

  complete : Paths → Every
  complete p = build (factor p)

