{-# OPTIONS --safe --without-K #-}
module UAFoundation where

open import Prelude public

-- The only hypothesis of FromUA is univalence for the small universe,
-- using the definition of equivalence by contractible fibres.
isContr : ∀ {ℓ} → Set ℓ → Set ℓ
isContr A = Σ A λ a → (x : A) → a ≡ x

isProp isSet isGroupoid : Set → Set
isProp A = (x y : A) → x ≡ y
isSet A = (x y : A) → isProp (x ≡ y)
isGroupoid A = (x y : A) → isSet (x ≡ y)

isEquiv : ∀ {ℓ ℓ′} {A : Set ℓ} {B : Set ℓ′} → (A → B) → Set (ℓ ⊔ ℓ′)
isEquiv {A = A} {B} f = (y : B) → isContr (Σ A λ x → f x ≡ y)

Equiv : Set → Set → Set
Equiv A B = Σ (A → B) isEquiv

private
  variable
    A B : Set

isContrSingl : (x : A) → isContr (Σ A λ y → x ≡ y)
isContrSingl x = (x , refl) , λ { (y , refl) → refl }

isContrSingl′ : (x : A) → isContr (Σ A λ y → y ≡ x)
isContrSingl′ x = (x , refl) , λ { (y , refl) → refl }

idToEquiv : {A B : Set} → A ≡ B → Equiv A B
idToEquiv refl = (λ x → x) , isContrSingl′

Univalence : Set₁
Univalence = (A B : Set) → isEquiv (idToEquiv {A} {B})

isContr→isProp : isContr A → isProp A
isContr→isProp (a , c) x y = sym (c x) ∙ c y

private
  cancel : {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
  cancel refl = refl

  center-path : {x : A} (c : (y : A) → x ≡ y) (y : A) (p : x ≡ y) →
                sym (c x) ∙ c y ≡ p
  center-path c _ refl = cancel (c _)

isProp→isSet : isProp A → isSet A
isProp→isSet h x y p q = sym (center-path (h x) y p) ∙ center-path (h x) y q

isSet→isGroupoid : isSet A → isGroupoid A
isSet→isGroupoid h x y = isProp→isSet (h x y)

isContr→isSet : isContr A → isSet A
isContr→isSet h = isProp→isSet (isContr→isProp h)

isContr→isGroupoid : isContr A → isGroupoid A
isContr→isGroupoid h = isSet→isGroupoid (isContr→isSet h)

isContr→isContrPath : isContr A → (x y : A) → isContr (x ≡ y)
isContr→isContrPath h x y = isContr→isProp h x y ,
                            isContr→isSet h x y (isContr→isProp h x y)

isContrRetract : (i : A → B) (r : B → A) → ((x : A) → r (i x) ≡ x) →
                 isContr B → isContr A
isContrRetract i r e (b , c) = r b , λ x → cong r (c (i x)) ∙ e x

isPropRetract : (i : A → B) (r : B → A) → ((x : A) → r (i x) ≡ x) →
                isProp B → isProp A
isPropRetract i r e h x y = sym (e x) ∙ cong r (h (i x) (i y)) ∙ e y

private
  module Retract {A B : Set} (i : A → B) (r : B → A)
                 (e : (x : A) → r (i x) ≡ x) where
    back : {x y : A} → i x ≡ i y → x ≡ y
    back {x} {y} q = sym (e x) ∙ cong r q ∙ e y

    section : {x y : A} (p : x ≡ y) → back (cong i p) ≡ p
    section {x} refl = cancel (e x)

isSetRetract : (i : A → B) (r : B → A) → ((x : A) → r (i x) ≡ x) →
               isSet B → isSet A
isSetRetract i r e h x y =
  isPropRetract (cong i) (Retract.back i r e) (Retract.section i r e) (h (i x) (i y))

isGroupoidRetract : (i : A → B) (r : B → A) → ((x : A) → r (i x) ≡ x) →
                    isGroupoid B → isGroupoid A
isGroupoidRetract i r e h x y =
  isSetRetract (cong i) (Retract.back i r e) (Retract.section i r e) (h (i x) (i y))

isContrΣ : {A : Set} {B : A → Set} →
           isContr A → ((x : A) → isContr (B x)) → isContr (Σ A B)
isContrΣ (a , h) k = (a , fst (k a)) , λ { (x , y) →
  pair≡ (h x) (isContr→isProp (k x) _ y) }

isPropΣ : {A : Set} {B : A → Set} →
          isProp A → ((x : A) → isProp (B x)) → isProp (Σ A B)
isPropΣ h k (x , u) (y , v) = pair≡ (h x y) (k y _ v)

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

isSetΣ : {A : Set} {B : A → Set} →
         isSet A → ((x : A) → isSet (B x)) → isSet (Σ A B)
isSetΣ h k s t = isPropRetract (PairPath.encode s) (PairPath.decode s)
  (PairPath.section s) (isPropΣ (h _ _) (λ _ → k _ _ _))

isGroupoidΣ : {A : Set} {B : A → Set} →
              isGroupoid A → ((x : A) → isGroupoid (B x)) → isGroupoid (Σ A B)
isGroupoidΣ h k s t = isSetRetract (PairPath.encode s) (PairPath.decode s)
  (PairPath.section s) (isSetΣ (h _ _) (λ _ → k _ _ _))

-- Precomposition by an equivalence reflects equality of dependent
-- sections. Univalence reduces this to the identity equivalence.
private
  Reflects : {A B : Set} → Equiv A B → Set₁
  Reflects {B = B} e = (P : B → Set) (s t : (x : B) → P x) →
    (λ a → s (fst e a)) ≡ (λ a → t (fst e a)) → s ≡ t

  by-path : {A B : Set} (p : A ≡ B) → Reflects (idToEquiv p)
  by-path refl P s t q = q

  -- The diagonal into the fibrewise path space is an equivalence.
  module Diagonal {A : Set} (B : A → Set) where
    D : Set
    D = Σ A λ x → Σ (B x) λ u → Σ (B x) λ v → u ≡ v

    diag : Σ A B → D
    diag (x , u) = x , u , u , refl

    centre : (d : D) → Σ (Σ A B) (λ w → diag w ≡ d)
    centre (x , u , .u , refl) = (x , u) , refl

    radial : (w : Σ A B) (d : D) (p : diag w ≡ d) → centre d ≡ (w , p)
    radial (x , u) .(diag (x , u)) refl = refl

    diagEquiv : Equiv (Σ A B) D
    diagEquiv = diag , λ d → centre d , λ { (w , p) → radial w d p }

    left right : (d : D) → B (fst d)
    left d = fst (snd d)
    right d = fst (snd (snd d))

module FromUA (ua : Univalence) where
  private
    reflects : {A B : Set} (e : Equiv A B) → Reflects e
    reflects {A} {B} e with fst (ua A B e)
    ... | p , q = subst Reflects q (by-path p)

  funExt : Funext
  funExt {A} {B} {f} {g} h =
    cong (λ s x → s (x , f x , g x , h x))
       (reflects diagEquiv (λ d → B (fst d)) left right refl)
    where open Diagonal B

  -- Restriction along an equivalence recovers the input path.
  -- This computes the specific extensionality operation above.
  private
    section-law : {I J : Set} (e : Equiv I J) → Reflects e → Set₁
    section-law e r = (P : _ → Set) (s t : (x : _) → P x)
      (q : (λ a → s (fst e a)) ≡ (λ a → t (fst e a))) →
      cong (λ f a → f (fst e a)) (r P s t q) ≡ q

    by-path-law : {I J : Set} (p : I ≡ J) → section-law (idToEquiv p) (by-path p)
    by-path-law refl P s .s refl = refl

    reflects-law : {I J : Set} (e : Equiv I J) → section-law e (reflects e)
    reflects-law {I} {J} e with fst (ua I J e)
    ... | p , q = move (idToEquiv p) e q (by-path p) (by-path-law p)
      where
      move : (a b : Equiv I J) (w : a ≡ b) (r : Reflects a) →
             section-law a r → section-law b (subst Reflects w r)
      move a .a refl r h = h

    compose-cong : {I J K : Set} (f : I → J) (g : J → K)
                   {u v : I} (p : u ≡ v) →
      cong g (cong f p) ≡ cong (λ i → g (f i)) p
    compose-cong f g refl = refl

  funExt-refl : {I : Set} {P : I → Set} (f : (i : I) → P i) →
    funExt {f = f} {g = f} (λ _ → refl) ≡ refl
  funExt-refl {I} {P} f =
    sym (compose-cong pre take path) ∙ cong (cong take) compute
    where
    open Diagonal P
    Q : D → Set
    Q d = P (fst d)
    pre : ((d : D) → Q d) → (z : Σ I P) → P (fst z)
    pre h z = h (diag z)
    take : ((z : Σ I P) → P (fst z)) → (i : I) → P i
    take h i = h (i , f i)
    path = reflects diagEquiv Q left right refl
    compute : cong pre path ≡ refl
    compute = reflects-law diagEquiv Q left right refl

  funExt-β : {I : Set} {P : I → Set} {f g : (i : I) → P i}
    (h : (i : I) → f i ≡ g i) (i : I) →
    cong (λ s → s i) (funExt h) ≡ h i
  funExt-β {I} {P} {f} {g} h i =
    compose-cong take (λ s → s i) path ∙ point i (f i) (g i) (h i)
    where
    open Diagonal P
    Q : D → Set
    Q d = P (fst d)
    pre : ((d : D) → Q d) → (z : Σ I P) → P (fst z)
    pre a z = a (diag z)
    take : ((d : D) → Q d) → (j : I) → P j
    take a j = a (j , f j , g j , h j)
    path = reflects diagEquiv Q left right refl
    point : (j : I) (x y : P j) (p : x ≡ y) →
      cong (λ a → a (j , x , y , p)) path ≡ p
    point j x .x refl = sym (compose-cong pre (λ s → s (j , x)) path)
      ∙ cong (cong (λ s → s (j , x))) (reflects-law diagEquiv Q left right refl)

  isContrΠ : {A : Set} {B : A → Set} →
             ((x : A) → isContr (B x)) → isContr ((x : A) → B x)
  isContrΠ h = (λ x → fst (h x)) , λ f → funExt λ x → snd (h x) (f x)

  isPropΠ : {A : Set} {B : A → Set} →
            ((x : A) → isProp (B x)) → isProp ((x : A) → B x)
  isPropΠ h f g = funExt λ x → h x (f x) (g x)

  -- A bare proof of funExt need not have a judgmental computation
  -- rule. A retraction of happly suffices for the remaining closures.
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

  isSetΠ : {A : Set} {B : A → Set} →
           ((x : A) → isSet (B x)) → isSet ((x : A) → B x)
  isSetΠ h f g = isPropRetract (SectionPath.apply f) (SectionPath.back f)
    (SectionPath.section f) (isPropΠ λ x → h x (f x) (g x))

  isGroupoidΠ : {A : Set} {B : A → Set} →
                ((x : A) → isGroupoid (B x)) → isGroupoid ((x : A) → B x)
  isGroupoidΠ h f g = isSetRetract (SectionPath.apply f) (SectionPath.back f)
    (SectionPath.section f) (isSetΠ λ x → h x (f x) (g x))

