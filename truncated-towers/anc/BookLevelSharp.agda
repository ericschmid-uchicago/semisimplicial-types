{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookLevelSharp (ua : Univalence) where

-- BookSharp for every truncation level at once. The level is an
-- internal natural number. Level 0 means proposition, so that the
-- levels 1, 2, 3, 4 are sets, groupoids, 2-types and 3-types by
-- computation.
open import BookSST ua using (Iso; iso; Empty)
open import BookLevels ua using (isTwo)
open import BookThreeLevels ua using (isThree)
import BookSharp as Sharp

lev : ℕ → Set → Set
lev zero A = isProp A
lev (suc n) A = (x y : A) → lev n (x ≡ y)

-- The definitions of the paper are instances by reflexivity.
module Agree {A : Set} where
  set : lev 1 A → isSet A
  set h = h
  groupoid : lev 2 A → isGroupoid A
  groupoid h = h
  two : lev 3 A → isTwo A
  two h = h
  three : lev 4 A → isThree A
  three h = h
  three-back : isThree A → lev 4 A
  three-back h = h

raise : (n : ℕ) {A : Set} → lev n A → lev (suc n) A
raise zero h = isProp→isSet h
raise (suc n) h x y = raise n (h x y)

private
  module Paths {A B : Set} (i : A → B) (r : B → A)
               (e : (x : A) → r (i x) ≡ x) where
    cancel : {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
    cancel refl = refl

    back : {x y : A} → i x ≡ i y → x ≡ y
    back {x} {y} q = sym (e x) ∙ cong r q ∙ e y

    section : {x y : A} (p : x ≡ y) → back (cong i p) ≡ p
    section {x} refl = cancel (e x)

-- Retracts preserve every level. Passing to paths preserves the
-- retraction, so the induction needs no function extensionality.
retract : (n : ℕ) {A B : Set} (i : A → B) (r : B → A) →
          ((x : A) → r (i x) ≡ x) → lev n B → lev n A
retract zero i r e h x y = sym (e x) ∙ cong r (h (i x) (i y)) ∙ e y
retract (suc n) i r e h x y =
  retract n (cong i) (Paths.back i r e) (Paths.section i r e) (h (i x) (i y))

-- An encoding of Y with witnesses of level n. The type U may depend
-- on Y, is independent of the point z, and carries no bound.
Enc : ℕ → {Z : Set} → (Z → Set) → Set₁
Enc n {Z} Y = Σ Set λ U → Σ (Z → U → Set) λ H →
  Σ ((z : Z) (u : U) → lev n (H z u)) λ _ →
    (z : Z) → Iso (Y z) (Σ U (H z))

All : ℕ → Set → Set₁
All n Z = (Y : Z → Set) → Enc n Y

-- The encodings of BookSharp are those of level 3.
to-sharp : {Z : Set} {Y : Z → Set} → Enc 3 Y → Sharp.Enc ua Y
to-sharp e = e
from-sharp : {Z : Set} {Y : Z → Set} → Sharp.Enc ua Y → Enc 3 Y
from-sharp e = e

weaken : (n : ℕ) {Z : Set} {Y : Z → Set} → Enc n Y → Enc (suc n) Y
weaken n (U , H , bound , e) = U , H , (λ z u → raise n (bound z u)) , e

-- One path family tests all identity types out of its base point.
path-test : (n : ℕ) {Z : Set} (x : Z) → Enc n (λ z → x ≡ z) →
            (z : Z) → lev n (x ≡ z)
path-test n {Z} x (U , H , bound , e) z =
  retract n (to z) (back z) (section z) (bound z u₀)
  where
  u₀ : U
  u₀ = fst (Iso.fun (e x) refl)

  to : (y : Z) → x ≡ y → H y u₀
  to .x refl = snd (Iso.fun (e x) refl)

  back : (y : Z) → H y u₀ → x ≡ y
  back y h = Iso.inv (e y) (u₀ , h)

  section : (y : Z) (p : x ≡ y) → back y (to y p) ≡ p
  section .x refl = Iso.leftInv (e x) refl

necessary : (n : ℕ) {Z : Set} → All n Z → lev (suc n) Z
necessary n all x = path-test n x (all (λ z → x ≡ z))

sufficient : (n : ℕ) {Z : Set} → lev (suc n) Z → All n Z
sufficient n {Z} h Y = Σ Z Y , H , (λ z u → h z (fst u)) , compare
  where
  H : Z → Σ Z Y → Set
  H z u = z ≡ fst u

  write : (z : Z) → Y z → Σ (Σ Z Y) (H z)
  write z y = (z , y) , refl

  read : (z : Z) → Σ (Σ Z Y) (H z) → Y z
  read z ((.z , y) , refl) = y

  restore : (z : Z) (t : Σ (Σ Z Y) (H z)) → write z (read z t) ≡ t
  restore z ((.z , y) , refl) = refl

  compare : (z : Z) → Iso (Y z) (Σ (Σ Z Y) (H z))
  compare z = iso (write z) (read z) (restore z) (λ _ → refl)

-- Witnesses of level n encode every family exactly over parameters
-- of level n + 1. In particular no fixed level of witnesses encodes
-- every family over a parameter unless the parameter is truncated.
bounded : {Z : Set} → (Σ ℕ λ n → All n Z) → Σ ℕ λ n → lev n Z
bounded (n , all) = suc n , necessary n all

unbounded : {Z : Set} → ((n : ℕ) → lev n Z → Empty) → (n : ℕ) → All n Z → Empty
unbounded none n all = none (suc n) (necessary n all)
