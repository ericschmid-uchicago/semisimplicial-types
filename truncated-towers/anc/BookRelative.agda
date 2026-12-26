{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookRelative (ua : Univalence) where

-- Relative labels in every dimension. The three tests are from BookTwo,
-- inspired by C. B. Aberlé, Coherence from Cayley.
open import BookSST ua using (_↪_; _∘_; one; Iso; evaluate; section-ap; module MapsOut; module Points)
open import BookTwo ua using (module Plan; Test; graphContr)
open Test using (Good)
open import BookLevels ua
open import BookTwoCoherence ua using (module WithPlan)
open import BookInfinite ua using (Threads; realise)
open import BookCoherence ua using (compose-ap; cong-∙; Route; target)
open FromUA ua

private
  variable
    i j k : ℕ
    A D₀ : Set

-- Lifting two base paths with the same projection. The paths
-- themselves need not be equal.
private
  ap-id : {x y : A} (p : x ≡ y) → cong (λ z → z) p ≡ p
  ap-id refl = refl

  commute : (r : A → D₀) (D : D₀ → Set) {x y : A}
            (p : x ≡ y) (v : D (r x)) →
            subst (λ t → D (r t)) p v ≡ subst D (cong r p) v
  commute r D refl v = refl

  round-trip : (r : A → D₀) {x y : A} (p : x ≡ y) →
               cong r (sym p) ≡ sym (cong r p)
  round-trip r refl = refl

  cancel : {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
  cancel refl = refl

data Add (I : Set) : Set where
  old : I → Add I
  new : Add I

module Relative (V : Set) (E : Points.P V 2 → Set)
                (T : Points.Edges.Q V E 3 → Set) where
  open Points.Edges V E using (module Skeleton)
  module Decorated = Plan V E
  open Skeleton T

  record State : Set₁ where
    constructor state
    field
      plan : Profile
      actions : Decorated.Stage T plan

  initial : State
  initial = state blank (Decorated.start T blank)

  module At (S : State) where
    open State S
    open Profile plan
    open Decorated T plan
    open Stage actions
    open WithPlan.At V E T plan actions public

    -- A new label may be arbitrarily high. Only the fibre of its
    -- projection to the data over the three initial layers is bounded.
    module Step (d : ℕ) (U : B₀ d → Set)
                (H : (x : M d) → U (fst (fst x)) → Set)
                (bound : ∀ x a → isTwo (H x a)) where
      Label : M d → Set
      Label x = Σ (U (fst (fst x))) (H x)

      more : Profile
      more .Profile.Index = Add Index
      more .Profile.dim (old t) = dim t
      more .Profile.dim new = d
      more .Profile.Data (old t) = Data t
      more .Profile.Data new = U
      module Next = Decorated T more

      drop : Next.B k → B k
      drop (b , a) = b , λ t → a (old t)

      fresh : B k → Set
      fresh {k} b = (g : d ↪ k) → U (prefix g (fst b))

      insert : (b : B k) → fresh b → Next.B k
      insert b a .fst = fst b
      insert b a .snd (old t) = snd b t
      insert b a .snd new = a

      -- Restricting the new raw data and dropping them commute strictly.
      drop-base : (f : j ↪ k) (b : Next.B k) →
                  drop (Next.base f b) ≡ base f (drop b)
      drop-base f b = refl

      Evidence : (b : Next.B k) → F k (drop b) → Set
      Evidence {k} b x = (g : d ↪ k) (v : C g) →
        H (act v (drop b , x)) (snd b new g)

      G : Next.Family
      G k b = Σ (F k (drop b)) (Evidence b)

      group : (k : ℕ) (b : Next.B k) → isTwo (G k b)
      group k b = isTwoΣ (small k (drop b)) λ _ →
        isTwoΠ λ _ → isTwoΠ λ _ → bound _ _

      move : {f : j ↪ k} → C f → Next.Actions.R0 G f
      move {f = f} u b (x , a) = run u (drop b) x ,
        λ g v → a (f ∘ g) (u ⋆ v)

      -- Use pointwise paths so that precomposition acts strictly
      -- on the evidence even when congruence is defined by J.
      P′ : (f : j ↪ k) → Next.Actions.R0 G f → Set
      P′ {k = k} f v = Σ (C f) λ u →
        (b : Next.B k) (x : G k b) → move u b x ≡ v b x

      total′ : (f : j ↪ k) → isContr (Σ (Next.Actions.R0 G f) (P′ f))
      total′ {j} {k} f = swap (fst c) , λ t → cong swap
        (snd c (fst (snd t) , fst t , snd (snd t)))
        where
        dataAt : C f → Set
        dataAt u = MapsOut.P (G k) (λ b _ → G j (Next.base f b)) (move u)
        c : isContr (Σ (C f) dataAt)
        c = isContrΣ (unique f)
          (λ u → MapsOut.contract (G k) (λ b _ → G j (Next.base f b)) (move u))
        swap : Σ (C f) dataAt → Σ (Next.Actions.R0 G f) (P′ f)
        swap (u , v , p) = v , u , p

      module Raw0 = Next.Actions G

      test1 : Test isGroupoid Raw0.R0 Raw0.id0
      test1 = record
        { Good = P′
        ; witness = λ f v → isGroupoidΣ (isContr→isGroupoid (unique f))
            (λ u → isGroupoidΠ λ b → isGroupoidΠ λ x → group _ (Next.base f b) (move u b x) (v b x))
        ; total = total′
        ; identity = idC , λ _ _ → refl }

      module Raw1 = Raw0.Pass1 test1
      level1 : (f : j ↪ k) → isGroupoid (Raw1.R1 f)
      level1 = Raw1.bound1

      promote1 : {f : j ↪ k} → C f → Raw1.R1 f
      promote1 {f = f} u = Raw1.raw1 (move u)
        λ i g w a → (u ⋆ fst a) , λ b x → snd a (Next.base f b) (move u b x)

      preserve1 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
        Raw1.seq1 {f = f} {g} (promote1 u) (promote1 v) ≡ promote1 (u ⋆ v)
      preserve1 u v = refl

      test2 : Test isSet Raw1.R1 Raw1.id1
      test2 = record
        { Good = λ f v → Σ (C f) λ u → promote1 u ≡ v
        ; witness = λ f v → isSetΣ (isContr→isSet (unique f))
            (λ u → level1 f (promote1 u) v)
        ; total = λ f → graphContr (unique f) promote1
        ; identity = idC , refl }

      module Raw2 = Raw1.Pass2 test2
      level2 : (f : j ↪ k) → isSet (Raw2.R2 f)
      level2 = Raw2.bound2


      promote2 : {f : j ↪ k} → C f → Raw2.R2 f
      promote2 {f = f} u = Raw2.raw2 (promote1 u)
        λ i g w a → (u ⋆ fst a) , cong (Raw1.seq1 {f = f} {g} (promote1 u)) (snd a)

      -- Induction on the path held by a single continuation
      -- compares nested congruences with one congruence.
      preserve2 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
        Raw2.seq2 {f = f} {g} (promote2 u) (promote2 v) ≡ promote2 (u ⋆ v)
      preserve2 {f = f} {g} u v = cong (Raw2.raw2 (promote1 (u ⋆ v)))
        (funExt λ l → funExt λ h → funExt λ w → funExt (point l h w))
        where
        point : ∀ l (h : l ↪ _) (w : Raw1.R1 h) (a : Good test2 h w) →
          Raw2.cert2 (Raw2.seq2 {f = f} {g} (promote2 u) (promote2 v)) l h w a ≡
          Raw2.cert2 (promote2 (u ⋆ v)) l h w a
        point l h .(promote1 c) (c , refl) = refl

      promote-unit : ∀ {k} → Raw2.id2 {k} ≡ promote2 idC
      promote-unit = cong (Raw2.raw2 Raw1.id1)
        (funExt λ l → funExt λ h → funExt λ w → funExt (point l h w))
        where
        point : ∀ l (h : l ↪ _) (w : Raw1.R1 h) (a : Good test2 h w) →
          a ≡ Raw2.cert2 (promote2 idC) l h w a
        point l h .(promote1 c) (c , refl) = refl

      stage : Next.Stage
      stage = record
        { F = G ; small = group ; A1 = test1 ; A2 = test2
        ; chosen = λ f → promote2 (can f)
        ; unit = promote-unit ∙ cong promote2 (sym (snd (unique one) idC))
        ; mult = λ f g → preserve2 (can f) (can g)
            ∙ cong promote2 (sym (snd (unique (f ∘ g)) (can f ⋆ can g))) }

      nextState : State
      nextState = state more stage
      module Out = Next.Resolve stage

      -- Compare the packed matching object with ordinary labels.
      -- First uncurry the new coordinate of the data, then evaluate
      -- the remaining evidence at the canonical restrictions.
      Split : ℕ → Set
      Split k = Σ (B k) fresh

      take : Next.B k → Split k
      take b = drop b , snd b new

      put : Split k → Next.B k
      put a = insert (fst a) (snd a)

      take-put : (a : Split k) → take (put a) ≡ a
      take-put a = refl

      put-take : (b : Next.B k) → put (take b) ≡ b
      put-take (b , a) = cong (b ,_) (funExt λ { (old t) → refl ; new → refl })

      -- The homotopy from function extensionality need not compute
      -- on the old indices. Remove its projected loop first.
      vertical : (b : Next.B k) →
        Σ (put (take b) ≡ b) λ p → cong take p ≡ refl
      vertical b = sym back ∙ p ,
        cong-∙ take (sym back) p
        ∙ cong (_∙ cong take p) (round-trip take back ∙ cong sym projection)
        ∙ cancel (cong take p)
        where
        p = put-take b
        back = cong put (cong take p)
        projection : cong take back ≡ cong take p
        projection = compose-ap put take (cong take p) ∙ ap-id (cong take p)

      Bundle : Split k → Set
      Bundle {k} z = G k (put z)

      Unpacked : ℕ → Set
      Unpacked k = Σ (Split k) Bundle

      unpack : Out.M k → Unpacked k
      unpack (b , x) = take b , x

      repack : Unpacked k → Out.M k
      repack (z , x) = put z , x

      rearrange : Iso (Out.M k) (Unpacked k)
      rearrange .Iso.fun = unpack
      rearrange .Iso.inv = repack
      rearrange .Iso.rightInv x = refl
      rearrange .Iso.leftInv (b , x) =
        pair≡ (fst (vertical b))
          (commute take Bundle (fst (vertical b)) x ∙
           cong (λ p → subst Bundle p x) (snd (vertical b)))

      Usual : ℕ → Set
      Usual k = Σ (M k) λ x → (g : d ↪ k) → Label (act (can g) x)

      read : Out.M k → Usual k
      read (b , x , a) = (drop b , x) , λ g → snd b new g , a g (can g)

      write : Usual k → Out.M k
      write ((b , x) , a) = insert b (λ g → fst (a g)) , x ,
        λ g → Iso.inv (evaluate {B = λ v → H (act v (b , x)) (fst (a g))}
          (unique g)) (snd (a g))

      comparison : Iso (Out.M k) (Usual k)
      comparison .Iso.fun = read
      comparison .Iso.inv = write
      comparison .Iso.rightInv (x , a) = cong (x ,_) (funExt λ g →
        cong (fst (a g) ,_) (Iso.rightInv (evaluate
          {B = λ v → H (act v x) (fst (a g))} (unique g)) (snd (a g))))
      comparison .Iso.leftInv (b , x , a) =
        cong (λ t → put (take b) , x , t) (funExt λ g →
          Iso.leftInv (evaluate {B = λ v → H (act v (drop b , x)) (snd b new g)}
                       (unique g)) (a g))
        ∙ Iso.leftInv rearrange (b , x , a)

      usualFace : j ↪ k → Usual k → Usual j
      usualFace f (x , a) = act (can f) x , λ g →
        fst (a (f ∘ g)) ,
        subst (λ v → H (act v x) (fst (a (f ∘ g))))
              (snd (unique (f ∘ g)) (can f ⋆ can g)) (snd (a (f ∘ g)))

      natural : (f : j ↪ k) (y : Out.M k) →
        usualFace f (read y) ≡ read (Out.act (Out.can f) y)
      natural f (b , x , a) = cong (act (can f) (drop b , x) ,_) (funExt λ g →
        cong (snd b new (f ∘ g) ,_)
          (section-ap (λ v → H (act v (drop b , x)) (snd b new (f ∘ g)))
            (a (f ∘ g)) (snd (unique (f ∘ g)) (can f ⋆ can g))))

      forget : Out.M k → M k
      forget (b , x , _) = drop b , x

      forget-face : (f : j ↪ k) (y : Out.M k) →
        forget (Out.act (Out.can f) y) ≡ act (can f) (forget y)
      forget-face f y = refl

    -- In particular we can choose a completely arbitrary small family
    -- on any 3-type-valued observation of the full matching object.
    module Observe (d : ℕ) (Z : B₀ d → Set)
                   (level : ∀ b (u v : Z b) → isTwo (u ≡ v))
                   (view : (x : M d) → Z (fst (fst x)))
                   (Y : (b : B₀ d) → Z b → Set) where
      U : B₀ d → Set
      U b = Σ (Z b) (Y b)

      open Step d U (λ x a → view x ≡ fst a)
        (λ x a → level _ (view x) (fst a)) public

      Value : M d → Set
      Value x = Y (fst (fst x)) (view x)

      decode : (x : M d) → Label x → Value x
      decode x ((.(view x) , u) , refl) = u

      encode : (x : M d) → Value x → Label x
      encode x u = (view x , u) , refl

      exact : (x : M d) → Iso (Label x) (Value x)
      exact x .Iso.fun = decode x
      exact x .Iso.inv = encode x
      exact x .Iso.rightInv u = refl
      exact x .Iso.leftInv ((.(view x) , u) , refl) = refl

    Extension : ℕ → Set₁
    Extension d = Σ (B₀ d → Set) λ U →
      Σ ((x : M d) → U (fst (fst x)) → Set) λ H →
        (x : M d) (a : U (fst (fst x))) → isTwo (H x a)

    extend : (d : ℕ) → Extension d → State
    extend d (U , H , h) = Step.nextState d U H h

    -- Directly check that any family on a 3-type observation is
    -- accepted as input to the recursive step, in every dimension.
    observe : (d : ℕ) (Z : B₀ d → Set) →
             (∀ b (u v : Z b) → isTwo (u ≡ v)) →
             ((x : M d) → Z (fst (fst x))) →
             ((b : B₀ d) → Z b → Set) → Extension d
    observe d Z h view Y = (λ b → Σ (Z b) (Y b)) ,
      (λ x a → view x ≡ fst a) , (λ x a → h _ (view x) (fst a))

    arbitrary : (d : ℕ) → (B₀ d → Set) → Extension d
    arbitrary d U = U , (λ x a → ⊤ {lzero}) ,
      λ _ _ → isContr→isTwo (tt , λ _ → refl)

  open Decorated T blank using (arity)
  Tower : ℕ → Set₁
  result : (n : ℕ) → Tower n → State
  Tower zero = ⊤ {lsuc lzero}
  Tower (suc n) = Σ (Tower n) λ t → At.Extension (result n t) (arity n)
  result zero t = initial
  result (suc n) (t , e) = At.extend (result n t) (arity n) e

  truncate : (n : ℕ) → Tower (suc n) → Tower n
  truncate n = fst

  module Final (n : ℕ) (t : Tower n) where
    open At (result n t) public

    face : j ↪ k → M k → M j
    face f = act (can f)

    identity : (x : M k) → face one x ≡ x
    identity x = cong (λ u → act u x) (snd (unique one) idC)

    law : (f : j ↪ k) (g : i ↪ j) (x : M k) →
          face (f ∘ g) x ≡ face g (face f x)
    law f g x = cong (λ u → act u x) (alpha f g)

    travel : Route j k → M k → M j
    travel r = act (eval r)

    routes : (r s : Route j k) → target r ≡ target s → travel r ≡ travel s
    routes r s p = cong (λ (w : Over (target r)) → act (snd w))
      (isContr→isProp (overContr (target r))
        (liftRoute (target r) r refl) (liftRoute (target r) s p))

  -- Example with an unbounded number of arbitrary higher families.
  fullData : ((d : ℕ) → B₀ d → Set) → (n : ℕ) → Tower n
  fullData U zero = tt
  fullData U (suc n) = fullData U n ,
    At.arbitrary (result n (fullData U n)) (arity n) (U (arity n))

  -- The successor used by the internal recursion. All the equations
  -- below check on a variable n and an arbitrary preceding tower t.
  module Successor (n : ℕ) (t : Tower n) where
    open Final n t

    snoc : Extension (arity n) → Tower (suc n)
    snoc e = t , e

    prefix-law : (e : Extension (arity n)) → truncate n (snoc e) ≡ t
    prefix-law e = refl


  -- Terminal extensions realise every finite choice in an infinite
  -- thread. Later arbitrary data can be prescribed instead.
  Infinite : Set₁
  Infinite = Threads Tower truncate

  continue : (U : (d : ℕ) → B₀ d → Set) (n : ℕ) → Tower n → Tower (suc n)
  continue U n t = t , At.arbitrary (result n t) (arity n) (U (arity n))

  cover : (U : (d : ℕ) → B₀ d → Set) (n : ℕ) (t : Tower n) →
          Σ Infinite λ a → fst a n ≡ t
  cover U = realise Tower truncate (continue U) (λ n t → refl)
