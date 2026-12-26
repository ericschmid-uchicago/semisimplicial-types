{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookSharp (ua : Univalence) where

-- At a fixed prefix, Z is the remaining boundary in BookRelative.
-- U can depend on the prefix but is independent of the point z : Z.
-- Enc puts no homotopy-level bound on U or on the input family.
open import BookSST ua using (Iso; iso)
open import BookLevels ua using (isTwo)
open import BookThreeLevels ua using (isThree; isTwoRetract)

Enc : {Z : Set} → (Z → Set) → Set₁
Enc {Z} Y = Σ Set λ U → Σ (Z → U → Set) λ H →
  Σ ((z : Z) (u : U) → isTwo (H z u)) λ _ →
    (z : Z) → Iso (Y z) (Σ U (H z))

All : Set → Set₁
All Z = (Y : Z → Set) → Enc Y

-- The path family at x suffices to test every identity type out of x.
-- By path induction the first coordinate of the encoding can always
-- be taken to be u₀, its value at reflexivity. The same induction
-- proves that decoding at this one coordinate is a retraction.
path-test : {Z : Set} (x : Z) → Enc (λ z → x ≡ z) →
            (z : Z) → isTwo (x ≡ z)
path-test {Z} x (U , H , bound , e) z =
  isTwoRetract (to z) (back z) (section z) (bound z u₀)
  where
  u₀ : U
  u₀ = fst (Iso.fun (e x) refl)

  to : (y : Z) → x ≡ y → H y u₀
  to .x refl = snd (Iso.fun (e x) refl)

  back : (y : Z) → H y u₀ → x ≡ y
  back y h = Iso.inv (e y) (u₀ , h)

  section : (y : Z) (p : x ≡ y) → back y (to y p) ≡ p
  section .x refl = Iso.leftInv (e x) refl

necessary : {Z : Set} → All Z → isThree Z
necessary all x = path-test x (all (λ z → x ≡ z))

-- The converse uses the copy of the boundary from BookThree.
-- An identity type of Z certifies that the copy is the chosen point.
sufficient : {Z : Set} → isThree Z → All Z
sufficient {Z} h Y = Σ Z Y , H , (λ z u → h z (fst u)) , compare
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
