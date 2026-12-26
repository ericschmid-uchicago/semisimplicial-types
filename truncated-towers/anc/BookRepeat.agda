{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookRepeat (ua : Univalence) where

-- What happens at the next arity after one unrestricted family?
-- Give all d-faces the same arbitrary type X. Permit new data to
-- depend even on the entire old matching object B.
open import BookSST ua using (_↪_; s; Iso)
open import BookLevels ua using (isTwo)
open import BookThreeLevels ua using (isThree; isThreeΠ)
open import BookSharp ua using (Enc; path-test; sufficient)

front : (d : ℕ) → d ↪ suc d
front d = s , λ _ _ h → h

module At (d : ℕ) (B X : Set) where
  Labels = (d ↪ suc d) → X
  M = Σ B (λ _ → Labels)

  -- Each U may depend on the input Y and on all previous data b.
  Relative : (M → Set) → Set₁
  Relative Y = (b : B) → Enc (λ v → Y (b , v))

  Repeat : Set₁
  Repeat = (Y : M → Set) → Relative Y

  Target : X → M → Set
  Target x m = x ≡ snd m (front d)

  -- Even testing only Target families forces the truncation bound.
  restrict : (x : X) (b : B) → Relative (Target x) → Enc (λ z → x ≡ z)
  restrict x b test with test b
  ... | U , H , h , e = U , (λ z → H (λ _ → z)) ,
    (λ z → h (λ _ → z)) , λ z → e (λ _ → z)

  forces : B → ((x : X) → Relative (Target x)) → isThree X
  forces b t x = path-test x (restrict x b (t x))

  only-if : B → Repeat → isThree X
  only-if b r = forces b (λ x → r (Target x))

  if-three : isThree X → Repeat
  if-three h Y b = sufficient (isThreeΠ λ _ → h) (λ v → Y (b , v))

  -- Also allow changing coordinates by an arbitrary isomorphism.
  -- The old projection is read after the change of coordinates.
  module Reindexed (N : Set) (e : Iso N M) where
    All : Set₁
    All = (W : N → Set) → Relative (λ m → W (Iso.inv e m))

    back : All → Repeat
    back all Y = subst Relative agree (all (λ a → Y (Iso.fun e a)))
      where
      agree : (λ m → Y (Iso.fun e (Iso.inv e m))) ≡ Y
      agree = cong (λ f m → Y (f m)) (FromUA.funExt ua (Iso.rightInv e))

    forward : Repeat → All
    forward r W = r (λ m → W (Iso.inv e m))

    exact : B → All → isThree X
    exact b all = only-if b (back all)
