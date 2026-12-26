{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookThreeLevels (ua : Univalence) where

open FromUA ua
open import BookLevels ua

isThree : Set → Set
isThree A = (x y : A) → isTwo (x ≡ y)

isTwo→isThree : {A : Set} → isTwo A → isThree A
isTwo→isThree h x y = isGroupoid→isTwo (h x y)

-- Passing to paths preserves retractions. Applying the groupoid
-- retraction theorem on those paths gives the 2-type version.
private
  module Paths {A B : Set} (i : A → B) (r : B → A)
               (e : (x : A) → r (i x) ≡ x) where
    cancel : {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
    cancel refl = refl

    back : {x y : A} → i x ≡ i y → x ≡ y
    back {x} {y} q = sym (e x) ∙ cong r q ∙ e y

    section : {x y : A} (p : x ≡ y) → back (cong i p) ≡ p
    section {x} refl = cancel (e x)

isTwoRetract : {A B : Set} (i : A → B) (r : B → A) →
               ((x : A) → r (i x) ≡ x) → isTwo B → isTwo A
isTwoRetract i r e h x y =
  isGroupoidRetract (cong i) (Paths.back i r e) (Paths.section i r e) (h (i x) (i y))

-- These retractions follow BookLevels and use only small univalence.
private
  module SectionPath {A : Set} {B : A → Set} (f : (x : A) → B x) where
    Fn = (x : A) → B x

    H : Fn → Set
    H g = (x : A) → f x ≡ g x

    total : isContr (Σ Fn H)
    total = isContrRetract (λ u x → fst u x , snd u x)
      (λ v → (λ x → fst (v x)) , (λ x → snd (v x))) (λ _ → refl)
      (isContrΠ λ x → isContrSingl (f x))

    origin : Σ Fn H
    origin = f , (λ x → refl)

    apply : {g : Fn} → f ≡ g → H g
    apply refl x = refl

    back : {g : Fn} → H g → f ≡ g
    back {g} h = cong fst (isContr→isProp total origin (g , h))

    section : {g : Fn} (p : f ≡ g) → back (apply p) ≡ p
    section refl =
      cong (cong fst) (isContr→isSet total origin origin
        (isContr→isProp total origin origin) refl)

  module PairPath {A : Set} {B : A → Set} (s : Σ A B) where
    Code : Σ A B → Set
    Code t = Σ (fst s ≡ fst t) λ p → subst B p (snd s) ≡ snd t

    encode : {t : Σ A B} → s ≡ t → Code t
    encode refl = refl , refl

    decode : {t : Σ A B} → Code t → s ≡ t
    decode (p , q) = pair≡ p q

    section : {t : Σ A B} (p : s ≡ t) → decode (encode p) ≡ p
    section refl = refl

isThreeΠ : {A : Set} {B : A → Set} →
         ((x : A) → isThree (B x)) → isThree ((x : A) → B x)
isThreeΠ h f g = isTwoRetract (SectionPath.apply f) (SectionPath.back f)
  (SectionPath.section f) (isTwoΠ λ x → h x (f x) (g x))

isThreeΣ : {A : Set} {B : A → Set} →
         isThree A → ((x : A) → isThree (B x)) → isThree (Σ A B)
isThreeΣ h k s t = isTwoRetract (PairPath.encode s) (PairPath.decode s)
  (PairPath.section s) (isTwoΣ (h _ _) (λ _ → k _ _ _))
