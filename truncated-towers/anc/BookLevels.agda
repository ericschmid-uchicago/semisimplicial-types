{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookLevels (ua : Univalence) where

open FromUA ua

isTwo : Set → Set
isTwo A = (x y : A) → isGroupoid (x ≡ y)

isGroupoid→isTwo : {A : Set} → isGroupoid A → isTwo A
isGroupoid→isTwo h x y = isSet→isGroupoid (h x y)

isContr→isTwo : {A : Set} → isContr A → isTwo A
isContr→isTwo h = isGroupoid→isTwo (isContr→isGroupoid h)

-- Use the same path retractions as UAFoundation, now taking a
-- retract of a groupoid. No computation rule for funExt is needed.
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

isTwoΠ : {A : Set} {B : A → Set} →
         ((x : A) → isTwo (B x)) → isTwo ((x : A) → B x)
isTwoΠ h f g = isGroupoidRetract (SectionPath.apply f) (SectionPath.back f)
  (SectionPath.section f) (isGroupoidΠ λ x → h x (f x) (g x))

isTwoΣ : {A : Set} {B : A → Set} →
         isTwo A → ((x : A) → isTwo (B x)) → isTwo (Σ A B)
isTwoΣ h k s t = isGroupoidRetract (PairPath.encode s) (PairPath.decode s)
  (PairPath.section s) (isGroupoidΣ (h _ _) (λ _ → k _ _ _))
