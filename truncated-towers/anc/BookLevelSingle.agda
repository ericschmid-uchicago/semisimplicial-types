{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookLevelSingle (ua : Univalence) where

-- BookSingle and BookThrough for every truncation level. Witnesses
-- have level n, so the parameter bounds are n + 1 and n + 2.
open import BookSST ua using (Iso; iso)
open import BookLevelSharp ua hiding (bounded; necessary; unbounded)
open import BookLevelTests ua using (contr; levΣ)
open FromUA ua

private
  propProp : {A : Set} → isProp (isProp A)
  propProp h k = funExt λ x → funExt λ y → isProp→isSet h x y (h x y) (k x y)

propLev : (n : ℕ) {A : Set} → isProp (lev n A)
propLev zero = propProp
propLev (suc n) = isPropΠ λ _ → isPropΠ λ _ → propLev n

module At (n : ℕ) (B : Set) (L : B → Set) where
  M = Σ B L
  Global : Set₁
  Global = (W : M → Set) (b : B) → Enc n (λ x → W (b , x))

  bounded : ((b : B) → lev (suc n) (L b)) → Global
  bounded h W b = sufficient n (h b) (λ x → W (b , x))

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

    module Test (h : lev (suc n) (b ≡ b)) (U : Set) (H : L b → U → Set)
          (low : ∀ y u → lev n (H y u))
          (e : (y : L b) → Iso (W (b , y)) (Σ U (H y))) where
      u₀ = fst (Iso.fun (e x) refl)
      v₀ = snd (Iso.fun (e x) refl)
      decode : (y : L b) → H y u₀ → W (b , y)
      decode y v = Iso.inv (e y) (u₀ , v)
      origin : decode x v₀ ≡ refl
      origin = Iso.leftInv (e x) refl
      K : L b → Set
      K y = Σ (H y u₀) λ v → cong fst (decode y v) ≡ refl
      small : (y : L b) → lev n (K y)
      small y = levΣ n (low y u₀) (λ v → h (cong fst (decode y v)) refl)
      lift : (y : L b) → x ≡ y → K y
      lift .x refl = v₀ , cong (cong fst) origin
      project : (y : L b) → K y → x ≡ y
      project y (v , q) = read (decode y v) q
      section : (y : L b) (p : x ≡ y) → project y (lift y p) ≡ p
      section .x refl = beta _ origin
      result : (y : L b) → lev n (x ≡ y)
      result y = retract n (lift y) (project y) (section y) (small y)

    detect : lev (suc n) (b ≡ b) → Enc n (λ a → W (b , a)) →
             (y : L b) → lev n (x ≡ y)
    detect h (U , H , low , e) = Test.result h U H low e

  -- Over a base of level n + 2, encoding every family on the total
  -- space fibrewise forces fibres of level n + 1.
  necessary : lev (suc (suc n)) B → Global → (b : B) → lev (suc n) (L b)
  necessary h g b x = Recover.detect b x (h b b) (g (Recover.W b x) b)

module Singleton (n : ℕ) (B : Set) (x : B) where
  L : B → Set
  L b = x ≡ b
  open At n B L
  trivial : Global
  trivial W b = W (x , refl) , (λ _ _ → ⊤ {lzero}) ,
    (λ _ _ → contr n (tt , λ _ → refl)) , step b
    where
    step : (t : B) (a : x ≡ t) →
      Iso (W (t , a)) (Σ (W (x , refl)) (λ _ → ⊤ {lzero}))
    step .x refl = iso (λ w → w , tt) fst (λ _ → refl) (λ _ → refl)

Unconditional : ℕ → Set₁
Unconditional n = (B : Set) (L : B → Set) → At.Global n B L →
  (b : B) → lev (suc n) (L b)

-- The base bound cannot be dropped at any level.
consequence : (n : ℕ) → Unconditional n → (B : Set) → lev (suc (suc n)) B
consequence n all B x = all B (Singleton.L n B x) (Singleton.trivial n B x)

module Base (n : ℕ) (B : Set) where
  Detect = (L : B → Set) → At.Global n B L → (b : B) → lev (suc n) (L b)
  from-base : lev (suc (suc n)) B → Detect
  from-base h L = At.necessary n B L h
  to-base : Detect → lev (suc (suc n)) B
  to-base d x = d (Singleton.L n B x) (Singleton.trivial n B x)

private
  -- Retain the points whose paths to every point have level n.
  module Core (n : ℕ) (T : Set) where
    Good : T → Set
    Good t = (w : T) → lev n (t ≡ w)
    prop : (t : T) → isProp (Good t)
    prop _ = isPropΠ λ _ → propLev n
    K = Σ T Good
    up : (a b : K) → fst a ≡ fst b → a ≡ b
    up a b p = pair≡ p (prop (fst b) _ _)
    unit : (a b : K) (p : a ≡ b) → up a b (cong fst p) ≡ p
    unit (t , g) .(t , g) refl =
      cong (pair≡ {B = Good} {u = g} {v = g} refl)
        (isProp→isSet (prop t) g g (prop t g g) refl)
    height : lev (suc n) K
    height a b = retract n (cong fst) (up a b) (unit a b) (snd a (fst b))

  module Point (n : ℕ) (T : Set) (H : T → Set) (c : isContr (Σ T H)) where
    t = fst (fst c)
    h = snd (fst c)
    encode : (v : T) → t ≡ v → H v
    encode v p = subst H p h
    decode : (v : T) → H v → t ≡ v
    decode v w = cong fst (snd c (v , w))
    sec : (v : T) (p : t ≡ v) → decode v (encode v p) ≡ p
    sec .t refl = cong (cong fst) (isContr→isSet c _ _ (snd c (fst c)) refl)
    low : ((v : T) → lev n (H v)) → Core.Good n T t
    low k v = retract n (encode v) (decode v) (sec v) (k v)

-- Encoding every family after precomposition with i amounts to
-- factoring i through a small type of level n + 1.
module Along (n : ℕ) {X A : Set} (i : X → A) where
  Every : Set₁
  Every = (Y : A → Set) → Enc n (λ x → Y (i x))
  Paths : Set₁
  Paths = (z : A) → Enc n (λ x → z ≡ i x)
  Factor : Set₁
  Factor = Σ Set λ K → Σ (lev (suc n) K) λ _ →
           Σ (X → K) λ j → Σ (K → A) λ r → (x : X) → r (j x) ≡ i x

  paths : Every → Paths
  paths p z = p (λ a → z ≡ a)

  factor : Paths → Factor
  factor p = C.K , C.height , j , (λ k → fst (fst k)) , recovers
    where
    U : A → Set
    U z = fst (p z)
    T = Σ A U
    module C = Core n T
    H : X → T → Set
    H x (z , u) = fst (snd (p z)) x u
    e : (z : A) (x : X) → Iso (z ≡ i x) (Σ (U z) (λ u → H x (z , u)))
    e z x = snd (snd (snd (p z))) x
    module At′ (x : X) where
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
      module Q = Point n T (H x) c
      good : C.Good Q.t
      good = Q.low λ t → fst (snd (snd (p (fst t)))) x (snd t)
    j : X → C.K
    j x = At′.Q.t x , At′.good x
    recovers : (x : X) → fst (fst (j x)) ≡ i x
    recovers x = refl

  build : Factor → Every
  build (K , h , j , r , q) Y =
    subst (λ g → Enc n (λ x → Y (g x))) (funExt {f = λ x → r (j x)} {g = i} q)
      (pull (sufficient n h (λ t → Y (r t))))
    where
    pull : Enc n (λ t → Y (r t)) → Enc n (λ x → Y (r (j x)))
    pull (U , H , low , e) = U , (λ x → H (j x)) , (λ x → low (j x)) , (λ x → e (j x))

  complete : Paths → Every
  complete p = build (factor p)
