{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookVisible (ua : Univalence) where

-- Characterise local encodability at each fixed old boundary and
-- restrict the result to any family on the total space.
open import BookSST ua using (Fin; z; s; Empty; _↪_; order-prop; Iso; iso)
open import BookThreeLevels ua using (isThree; isThreeΠ; isTwoRetract)
import BookSharp as Sharp
open Sharp ua using (All; Enc)
open FromUA ua

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Empty) → Dec A

DecEq : Set → Set
DecEq A = (x y : A) → Dec (x ≡ y)

private
  absurd : {A : Set} → Empty → A
  absurd ()

  fin-dec : (k : ℕ) → DecEq (Fin k)
  fin-dec (suc k) z z = yes refl
  fin-dec (suc k) z (s y) = no λ ()
  fin-dec (suc k) (s x) z = no λ ()
  fin-dec (suc k) (s x) (s y) with fin-dec k x y
  ... | yes p = yes (cong s p)
  ... | no n = no λ { refl → n refl }

  all-fin : (d : ℕ) (P : Fin d → Set) →
            ((x : Fin d) → Dec (P x)) → Dec ((x : Fin d) → P x)
  all-fin zero P decide = yes λ ()
  all-fin (suc d) P decide with decide z
  ... | no n = no λ f → n (f z)
  ... | yes a with all-fin d (λ x → P (s x)) (λ x → decide (s x))
  ...   | no n = no λ f → n (λ x → f (s x))
  ...   | yes f = yes λ { z → a ; (s x) → f x }

face-dec : (d k : ℕ) → DecEq (d ↪ k)
face-dec d k f g with all-fin d (λ x → fst f x ≡ fst g x) (λ x → fin-dec k (fst f x) (fst g x))
... | no n = no λ p → n (λ x → cong (λ v → fst v x) p)
... | yes q = yes (pair≡ (funExt q) (funExt λ x → funExt λ y → funExt λ _ →
    order-prop (fst g x) (fst g y) _ _))

-- Hedberg's argument: a constant endomap of each path type becomes
-- pointwise the identity after cancelling its value at reflexivity.
private
  cancel : {A : Set} {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
  cancel refl = refl

  hedberg : {A : Set} → DecEq A → isSet A
  hedberg {A} dec x = unique
    where
    pick : (y : A) → x ≡ y → x ≡ y
    pick y p with dec x y
    ... | yes q = q
    ... | no n = absurd (n p)
    same : (y : A) (p q : x ≡ y) → pick y p ≡ pick y q
    same y p q with dec x y
    ... | yes _ = refl
    ... | no n = absurd (n p)
    back : (y : A) (p : x ≡ y) → sym (pick x refl) ∙ pick y p ≡ p
    back .x refl = cancel (pick x refl)
    unique : (y : A) → isProp (x ≡ y)
    unique y p q = sym (back y p) ∙ cong (sym (pick x refl) ∙_) (same y p q) ∙ back y q

  three-retract : {X Y : Set} (i : X → Y) (r : Y → X)
                  (e : ∀ x → r (i x) ≡ x) → isThree Y → isThree X
  three-retract {X} i r e h x y = isTwoRetract (cong i) decode section (h (i x) (i y))
    where
    decode : {w : X} → i x ≡ i w → x ≡ w
    decode {w} p = sym (e x) ∙ cong r p ∙ e w
    section : {w : X} (p : x ≡ w) → decode (cong i p) ≡ p
    section refl = cancel (e x)

module At (I B : Set) (F : B → I → Set) where
  Labels : B → Set
  Labels b = (i : I) → F b i
  M : Set
  M = Σ B Labels
  Visible : Set
  Visible = (b : B) → Labels b → (i : I) → isThree (F b i)
  Bounded : Set
  Bounded = (b : B) → isThree (Labels b)
  Local : Set₁
  Local = (b : B) → All (Labels b)

  bound : Visible → Bounded
  bound v b a = isThreeΠ (v b a) a

  expose : DecEq I → Bounded → Visible
  expose dec h b a i = three-retract put (λ f → f i) at-i (h b)
    where
    put : F b i → Labels b
    put x j with dec i j
    ... | yes p = subst (F b) p x
    ... | no _ = a j
    at-i : (x : F b i) → put x i ≡ x
    at-i x with dec i i
    ... | no n = absurd (n refl)
    ... | yes p = cong (λ q → subst (F b) q x) (hedberg dec i i p refl)

  local-sufficient : Visible → Local
  local-sufficient v b = Sharp.sufficient ua (bound v b)

  local-necessary : DecEq I → Local → Visible
  local-necessary dec l = expose dec (λ b → Sharp.necessary ua (l b))

  module Reindexed (N : Set) (e : Iso N M) where
    Reusable : Set₁
    Reusable = (W : N → Set) (b : B) → Enc (λ a → W (Iso.inv e (b , a)))

    from-local : Local → Reusable
    from-local l W b = l b (λ a → W (Iso.inv e (b , a)))

    sufficient : Visible → Reusable
    sufficient v = from-local (local-sufficient v)
