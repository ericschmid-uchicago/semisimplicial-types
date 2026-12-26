{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookFour (ua : Univalence) where

-- BookThree over the three-test stages of BookTri. The copied
-- parameter is a 4-type and its certificate a 3-type, so the new
-- families may have 4-type fibres, with full dependence.
open import BookSST ua using (module Points; _↪_; _∘_; one; Iso)
open import BookTriRelative ua using (module Relative; old; new)
open import BookTri ua using (module Plan)
open import BookLevels ua
open import BookThreeLevels ua
open import BookSingle ua using (isFour)
open import BookLevelSharp ua using (raise)
open import BookLevelTests ua using (levΣ; levΠ)
open import BookInfinite ua using (Threads; realise)
open FromUA ua

private variable j k : ℕ

module Over (V : Set) (E : Points.P V 2 → Set) (T : Points.Edges.Q V E 3 → Set) where
  open Points.Edges.Skeleton V E T
  open Relative V E T using (State; initial; module At)
  open State
  open Profile

  Good : State → Set
  Good S = (r : Index (plan S)) (b : B₀ (dim (plan S) r)) → isFour (Data (plan S) r b)

  Ready : Set₁
  Ready = Σ State Good

  start : Ready
  start = initial , λ ()

  module Here (s : Ready) where
    S = fst s
    D = plan S
    module A = At S
    module B = Points.Edges.Decorated V E T D
    module P = Plan V E T D
    open P.Stage (actions S) using (F; small)
    open A using (M; act; can; C; _⋆_; unique) public

    RelativeBoundary : B₀ k → Set
    RelativeBoundary {k} b = Σ (B.Extra b) λ v → F k (b , v)

    height : (b : B₀ k) → isFour (RelativeBoundary b)
    height b = levΣ 5
      (levΠ 5 λ r → levΠ 5 λ g → snd s r (prefix g b))
      (λ v → raise 4 (small _ (b , v)))

    view : (x : M k) → RelativeBoundary (fst (fst x))
    view ((b , v) , w) = v , w

    pair : (b : B₀ k) → RelativeBoundary b → M k
    pair b (v , w) = (b , v) , w

    -- The comparison itself has no bound on Y.
    module Add (d : ℕ) (Y : M d → Set) where
      module Step = A.Observe d RelativeBoundary height view (λ b v → Y (pair b v))
      open Step using (U; Label; decode; encode; exact; module Out; read; comparison;
                       natural; usualFace; nextState; forget; forget-face) public

      Ordinary : ℕ → Set
      Ordinary k = Σ (M k) λ x → (g : d ↪ k) → Y (act (can g) x)

      convert : Step.Usual k → Ordinary k
      convert (x , a) = x , λ g → decode (act (can g) x) (a g)

      invert : Ordinary k → Step.Usual k
      invert (x , a) = x , λ g → encode (act (can g) x) (a g)

      labels : Iso (Out.M k) (Ordinary k)
      labels .Iso.fun z = convert (read z)
      labels .Iso.inv z = Iso.inv comparison (invert z)
      labels .Iso.rightInv (x , a) =
        cong convert (Iso.rightInv comparison (invert (x , a))) ∙
        cong (x ,_) (funExt λ g → Iso.rightInv (exact (act (can g) x)) (a g))
      labels .Iso.leftInv z =
        cong (Iso.inv comparison) (undo (read z)) ∙ Iso.leftInv comparison z
        where
        undo : (v : Step.Usual _) → invert (convert v) ≡ v
        undo (x , a) = cong (x ,_) (funExt λ g → Iso.leftInv (exact (act (can g) x)) (a g))

      pull : j ↪ k → Ordinary k → Ordinary j
      pull f (x , a) = act (can f) x , λ g →
        subst (λ v → Y (act v x)) (snd (unique (f ∘ g)) (can f ⋆ can g)) (a (f ∘ g))

      -- Naturality of decoding for an arbitrary change of action.
      commute : (x : M k) (g : d ↪ k) {v w : C g} (p : v ≡ w)
                (z : Label (act v x)) →
        subst (λ u → Y (act u x)) p (decode (act v x) z) ≡
        decode (act w x) (fst z , subst (λ u → view (act u x) ≡ fst (fst z)) p (snd z))
      commute x g refl z = refl

      agrees : (f : j ↪ k) (z : Out.M k) →
        pull f (Iso.fun labels z) ≡ Iso.fun labels (Out.act (Out.can f) z)
      agrees f z = step (read z) ∙ cong convert (natural f z)
        where
        step : (t : Step.Usual _) → pull f (convert t) ≡ convert (usualFace f t)
        step (x , a) = cong (act (can f) x ,_) (funExt λ g →
          commute x (f ∘ g) (snd (unique (f ∘ g)) (can f ⋆ can g)) (a (f ∘ g)))

      -- Only here, to reuse the result, do we need Y to be a 4-type.
      module Again (bound : (x : M d) → isFour (Y x)) where
        good : Good nextState
        good (old r) b = snd s r b
        good new b = levΣ 5 (height b) λ v → bound (pair b v)

        next : Ready
        next = nextState , good

  arity = Plan.arity V E T blank

  Tower : ℕ → Set₁
  result : (n : ℕ) → Tower n → Ready
  Tower zero = ⊤ {lsuc lzero}
  Tower (suc n) = Σ (Tower n) λ t →
    Here.M (result n t) (arity n) → Σ Set isFour
  result zero _ = start
  result (suc n) (t , Y) = Here.Add.Again.next (result n t) (arity n)
      (λ x → fst (Y x)) (λ x → snd (Y x))

  truncate : (n : ℕ) → Tower (suc n) → Tower n
  truncate n = fst

  Infinite : Set₁
  Infinite = Threads Tower truncate

  terminal : (n : ℕ) → Tower n → Tower (suc n)
  terminal n t = t , λ _ → ⊤ {lzero} ,
    raise 4 (isTwo→isThree (isContr→isTwo (tt , λ _ → refl)))

  cover : (n : ℕ) (t : Tower n) → Σ Infinite λ a → fst a n ≡ t
  cover = realise Tower truncate terminal (λ _ _ → refl)

  module Final (n : ℕ) (t : Tower n) where
    open Here (result n t) public

    face : j ↪ k → M k → M j
    face f = act (can f)

    identity : (z : M k) → face one z ≡ z
    identity z = cong (λ v → act v z) (snd (unique one) A.idC)

    compose : ∀ {i} (f : j ↪ k) (g : i ↪ j) (z : M k) →
              face (f ∘ g) z ≡ face g (face f z)
    compose f g z = cong (λ v → act v z) (A.alpha f g)

    module Successor (Y : M (arity n) → Set) (h : (x : M (arity n)) → isFour (Y x)) where
      open Add (arity n) Y
      next : Tower (suc n)
      next = t , λ x → Y x , h x

      module N = Here (result (suc n) next)
      compared : Iso (N.M k) (Ordinary k)
      compared = labels

      restriction : (f : j ↪ k) (z : N.M k) →
        pull f (Iso.fun compared z) ≡ Iso.fun compared (N.act (N.can f) z)
      restriction = agrees

      again : (N.M (arity (suc n)) → Σ Set isFour) → Tower (suc (suc n))
      again Z = next , Z

      prefix-law : truncate n next ≡ t
      prefix-law = refl

      infinite : Σ Infinite λ a → fst a (suc n) ≡ next
      infinite = cover (suc n) next

SST : ℕ → Set₁
SST zero = ⊤ {lsuc lzero}
SST 1 = Set
SST 2 = Σ Set λ V → Points.P V 2 → Set
SST (suc (suc (suc n))) = Σ Set λ V → Σ (Points.P V 2 → Set) λ E →
  Σ (Points.Edges.Q V E 3 → Set) λ T → Over.Tower V E T n

truncate : (n : ℕ) → SST (suc n) → SST n
truncate zero _ = tt
truncate 1 (V , E) = V
truncate 2 (V , E , T , _) = V , E
truncate (suc (suc (suc n))) (V , E , T , t , _) = V , E , T , t

SST∞ : Set₁
SST∞ = Threads SST truncate

up : (n : ℕ) → SST n → SST (suc n)
up zero _ = ⊤ {lzero}
up 1 V = V , λ _ → ⊤ {lzero}
up 2 (V , E) = V , E , (λ _ → ⊤ {lzero}) , tt
up (suc (suc (suc n))) (V , E , T , t) = V , E , T , Over.terminal V E T n t

back : (n : ℕ) (t : SST n) → truncate n (up n t) ≡ t
back zero _ = refl
back 1 _ = refl
back 2 _ = refl
back (suc (suc (suc n))) _ = refl

cover : (n : ℕ) (t : SST n) → Σ SST∞ λ a → fst a n ≡ t
cover = realise SST truncate up back
