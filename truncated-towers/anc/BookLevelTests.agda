{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookLevelTests (ua : Univalence) where

-- The closure properties used by the tests of the paper, for every
-- truncation level. The diagonal test and the lemma on tested
-- actions then hold at each level by the same proofs.
open FromUA ua
open import BookSST ua using (Iso; iso)
open import BookTwin ua using (Double)
open import BookLevelSharp ua

contr : (n : ℕ) {A : Set} → isContr A → lev n A
contr zero h = isContr→isProp h
contr (suc n) h = raise n (contr n h)

private
  module PairPath {A : Set} {B : A → Set} (s : Σ A B) where
    Code : Σ A B → Set
    Code t = Σ (fst s ≡ fst t) λ p → subst B p (snd s) ≡ snd t

    encode : {t : Σ A B} → s ≡ t → Code t
    encode refl = refl , refl

    decode : {t : Σ A B} → Code t → s ≡ t
    decode (p , q) = pair≡ p q

    section : {t : Σ A B} (p : s ≡ t) → decode (encode p) ≡ p
    section refl = refl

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

levΣ : (n : ℕ) {A : Set} {B : A → Set} →
       lev n A → ((x : A) → lev n (B x)) → lev n (Σ A B)
levΣ zero h k = isPropΣ h k
levΣ (suc n) h k s t = retract n (PairPath.encode s) (PairPath.decode s)
  (PairPath.section s) (levΣ n (h _ _) (λ _ → k _ _ _))

levΠ : (n : ℕ) {A : Set} {B : A → Set} →
       ((x : A) → lev n (B x)) → lev n ((x : A) → B x)
levΠ zero h = isPropΠ h
levΠ (suc n) h f g = retract n (SectionPath.apply f) (SectionPath.back f)
  (SectionPath.section f) (levΠ n λ x → h x (f x) (g x))

-- The diagonal test at level n. One family on pairs decides
-- whether every family on the type has an encoding.
module Diagonal (n : ℕ) (L : Set) where
  D : Double L → Set
  D (x , y) = x ≡ y

  slice : Enc n D → (x : L) → Enc n (λ y → x ≡ y)
  slice (U , H , h , c) x =
    U , (λ y → H (x , y)) , (λ y → h (x , y)) , (λ y → c (x , y))

  force : Enc n D → lev (suc n) L
  force e x = path-test n x (slice e x)

  supply : lev (suc n) L → Enc n D
  supply h = sufficient n (levΣ (suc n) h (λ _ → h)) D

  every : Enc n D → All n L
  every e = sufficient n (force e)

-- Lemma 2.1 at level n, in the generality of its proof. R is a type
-- of actions, P a test with contractible total space, and S u the
-- witnesses of stability of u, from which a witness of the test can
-- be read. If stability has level n, so do the tested actions.
module Tested (n : ℕ) (R : Set) (P : R → Set) (total : isContr (Σ R P))
              (S : R → Set) (read : (u : R) → S u → P u)
              (bound : (u : R) → lev n (S u)) where
  Tested : Set
  Tested = Σ R S

  Wide : Set
  Wide = Σ (Σ R P) (λ t → S (fst t))

  wide : lev n Wide
  wide = levΣ n (contr n total) (λ t → bound (fst t))

  level : lev n Tested
  level = retract n (λ t → (fst t , read (fst t) (snd t)) , snd t)
    (λ t → fst (fst t) , snd t) (λ _ → refl) wide

-- Stability is a product over continuations of maps between test
-- witnesses, so its level is that of the witnesses.
stable : (n : ℕ) {I : Set} {A B : I → Set} →
         ((i : I) → lev n (B i)) → lev n ((i : I) → A i → B i)
stable n h = levΠ n λ i → levΠ n λ _ → h i

-- Each test lowers the level by one when it compares an action
-- with a chosen one. Identity types of a type of level n + 1 have
-- level n, and the total space of the comparison is a singleton.
module Compare (n : ℕ) (R : Set) (bound : lev (suc n) R) (C : Set)
               (c : isContr C) (p : C → R) where
  P : R → Set
  P z = Σ C λ u → p u ≡ z

  witness : (z : R) → lev n (P z)
  witness z = levΣ n (contr n c) (λ u → bound (p u) z)

  total : isContr (Σ R P)
  total = isContrRetract (λ t → fst (snd t) , fst t , snd (snd t))
    (λ t → fst (snd t) , fst t , snd (snd t)) (λ _ → refl)
    (isContrΣ c λ u → isContrSingl (p u))
