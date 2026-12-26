{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTwo (ua : Univalence) where

-- Cayley-style tests after C. B. Aberlé, in intensional type theory.
-- Only small univalence is a parameter. The first promotion computes
-- on pairs. The second uses J and funExt for its comparison.
open import BookLevels ua using (isTwo; isTwoΠ; isTwoΣ; isContr→isTwo)
open import BookSST ua using (_↪_; one; _∘_; module Points; Iso; iso; evaluate; section-ap; module MapsOut)
import BookSST as Base
open FromUA ua

private
  variable i j k l d : ℕ
  Unit = ⊤ {lzero}
  isContrUnit : isContr Unit
  isContrUnit = tt , λ _ → refl

record Test (bound : Set → Set) (A : ∀ {j k} → j ↪ k → Set)
            (ι : ∀ {k} → A (one {k})) : Set₁ where
  field
    Good : ∀ {j k} (f : j ↪ k) → A f → Set
    witness : ∀ {j k} (f : j ↪ k) v → bound (Good f v)
    total : ∀ {j k} (f : j ↪ k) → isContr (Σ (A f) (Good f))
    identity : ∀ {k} → Good (one {k}) ι
open Test

-- Evaluating a certificate at the identity embeds it as a retract
-- of a family over the contractible total test space.
evalGroupoid : {A : Set} (P D : A → Set) →
                isContr (Σ A P) → ((u : A) → isGroupoid (D u)) →
                ((v : Σ A D) → P (fst v)) → isGroupoid (Σ A D)
evalGroupoid {A} P D c d ε = isGroupoidRetract into out (λ _ → refl)
  (isGroupoidΣ (isContr→isGroupoid c) λ a → d (fst a))
  where
  into : Σ A D → Σ (Σ A P) (λ a → D (fst a))
  into v = (fst v , ε v) , snd v
  out : Σ (Σ A P) (λ a → D (fst a)) → Σ A D
  out v = fst (fst v) , snd v

-- Evaluating a certificate at the identity embeds it as a retract
-- of a family over the contractible total test space.
evalSet : {A : Set} (P D : A → Set) →
                isContr (Σ A P) → ((u : A) → isSet (D u)) →
                ((v : Σ A D) → P (fst v)) → isSet (Σ A D)
evalSet {A} P D c d ε = isSetRetract into out (λ _ → refl)
  (isSetΣ (isContr→isSet c) λ a → d (fst a))
  where
  into : Σ A D → Σ (Σ A P) (λ a → D (fst a))
  into v = (fst v , ε v) , snd v
  out : Σ (Σ A P) (λ a → D (fst a)) → Σ A D
  out v = fst (fst v) , snd v

graphContr : {A D : Set} → isContr A → (u : A → D) →
             isContr (Σ D (λ v → Σ A λ a → u a ≡ v))
graphContr c u = isContrRetract
  (λ { (v , a , p) → a , v , p })
  (λ { (a , v , p) → v , a , p }) (λ _ → refl)
  (isContrΣ c λ a → isContrSingl (u a))


module Plan (V : Set) (E : Base.Points.P ua V 2 → Set)
            (T : Base.Points.Edges.Q ua V E 3 → Set)
            (sheet : Points.Edges.Skeleton.Profile V E T) where
  open Points.Edges.Decorated V E T sheet public using (B; base; Family)

  module Actions (F : Family) where
    R0 : j ↪ k → Set
    R0 {j} {k} f = (b : B k) → F k b → F j (base f b)
    id0 : R0 (one {k})
    id0 _ x = x
    seq0 : {f : j ↪ k} {g : i ↪ j} → R0 f → R0 g → R0 (f ∘ g)
    seq0 {f = f} u v b x = v (base f b) (u b x)

    module Pass1 (A1 : Test isGroupoid R0 id0) where
      Stable1 : (f : j ↪ k) → R0 f → Set
      Stable1 {j} f u = (i : ℕ) (g : i ↪ j) (v : R0 g) → Good A1 g v →
        Good A1 (f ∘ g) (seq0 {f = f} {g} u v)

      record R1 {j k : ℕ} (f : j ↪ k) : Set where
        constructor raw1
        field
          prev1 : R0 f
          cert1 : Stable1 f prev1
      open R1 public

      id1 : R1 (one {k})
      id1 = raw1 id0 λ _ _ _ a → a

      seq1 : {f : j ↪ k} {g : i ↪ j} → R1 f → R1 g → R1 (f ∘ g)
      seq1 {f = f} {g} u v = raw1 (seq0 {f = f} {g} (prev1 u) (prev1 v))
        λ l h w a → cert1 u l (g ∘ h) (seq0 {f = g} {h} (prev1 v) w) (cert1 v l h w a)

      bound1 : (f : j ↪ k) → isGroupoid (R1 f)
      bound1 {j} f = isGroupoidRetract
        (λ u → prev1 u , cert1 u) (λ u → raw1 (fst u) (snd u)) (λ _ → refl)
        (evalGroupoid (Good A1 f) (Stable1 f) (total A1 f)
        (λ _ → isGroupoidΠ λ _ → isGroupoidΠ λ _ →
               isGroupoidΠ λ _ → isGroupoidΠ λ _ → witness A1 _ _)
        (λ u → snd u j one id0 (identity A1)))

      module Pass2 (A2 : Test isSet R1 id1) where
        Stable2 : (f : j ↪ k) → R1 f → Set
        Stable2 {j} f u = (i : ℕ) (g : i ↪ j) (v : R1 g) → Good A2 g v →
          Good A2 (f ∘ g) (seq1 {f = f} {g} u v)

        record R2 {j k : ℕ} (f : j ↪ k) : Set where
          constructor raw2
          field
            prev2 : R1 f
            cert2 : Stable2 f prev2
        open R2 public

        id2 : R2 (one {k})
        id2 = raw2 id1 λ _ _ _ a → a

        seq2 : {f : j ↪ k} {g : i ↪ j} → R2 f → R2 g → R2 (f ∘ g)
        seq2 {f = f} {g} u v = raw2 (seq1 {f = f} {g} (prev2 u) (prev2 v))
          λ l h w a → cert2 u l (g ∘ h) (seq1 {f = g} {h} (prev2 v) w) (cert2 v l h w a)

        bound2 : (f : j ↪ k) → isSet (R2 f)
        bound2 {j} f = isSetRetract
          (λ u → prev2 u , cert2 u) (λ u → raw2 (fst u) (snd u)) (λ _ → refl)
          (evalSet (Good A2 f) (Stable2 f) (total A2 f)
          (λ _ → isSetΠ λ _ → isSetΠ λ _ →
                 isSetΠ λ _ → isSetΠ λ _ → witness A2 _ _)
          (λ u → snd u j one id1 (identity A2)))

  record Stage : Set₁ where
    field
      F : Family
      small : ∀ k b → isTwo (F k b)
    open Actions F
    field A1 : Test isGroupoid R0 id0
    open Pass1 A1
    field A2 : Test isSet R1 id1
    open Pass2 A2
    field
      chosen : ∀ {j k} (f : j ↪ k) → R2 f
      unit : ∀ {k} → id2 ≡ chosen (one {k})
      mult : ∀ {i j k} (f : j ↪ k) (g : i ↪ j) →
             seq2 {f = f} {g} (chosen f) (chosen g) ≡ chosen (f ∘ g)

  module Initial where
    open Actions (λ _ _ → Unit)
    contr0 : (f : j ↪ k) → isContr (R0 f)
    contr0 f = isContrΠ λ _ → isContrΠ λ _ → isContrUnit

    A1 : Test isGroupoid R0 id0
    A1 = record
      { Good = λ _ _ → Unit
      ; witness = λ _ _ → isContr→isGroupoid isContrUnit
      ; total = λ f → isContrΣ (contr0 f) λ _ → isContrUnit
      ; identity = tt }
    open Pass1 A1

    contr1 : (f : j ↪ k) → isContr (R1 f)
    contr1 f = isContrRetract
      (λ u → prev1 u , cert1 u) (λ u → raw1 (fst u) (snd u)) (λ _ → refl)
      (isContrΣ (contr0 f) λ _ →
       isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrUnit)

    A2 : Test isSet R1 id1
    A2 = record
      { Good = λ _ _ → Unit
      ; witness = λ _ _ → isContr→isSet isContrUnit
      ; total = λ f → isContrΣ (contr1 f) λ _ → isContrUnit
      ; identity = tt }
    open Pass2 A2

    contr2 : (f : j ↪ k) → isContr (R2 f)
    contr2 f = isContrRetract
      (λ u → prev2 u , cert2 u) (λ u → raw2 (fst u) (snd u)) (λ _ → refl)
      (isContrΣ (contr1 f) λ _ →
       isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrUnit)

    start : Stage
    start = record
      { F = λ _ _ → Unit
      ; small = λ _ _ → isContr→isTwo isContrUnit
      ; A1 = A1
      ; A2 = A2
      ; chosen = λ _ → raw2 (raw1 (λ _ x → x) (λ _ _ _ a → a)) (λ _ _ _ a → a)
      ; unit = refl
      ; mult = λ _ _ → refl }
  open Initial public using (start)

  module Resolve (S : Stage) where
    open Stage S
    open Actions F
    open Pass1 A1
    open Pass2 A2

    M : ℕ → Set
    M k = Σ (B k) (F k)

    -- The last test compares candidates in a set of actions.
    Stable : (f : j ↪ k) → R2 f → Set
    Stable {j} f u = (i : ℕ) (g : i ↪ j) (v : R2 g) → v ≡ chosen g →
                      seq2 {f = f} {g} u v ≡ chosen (f ∘ g)

    record C {j k : ℕ} (f : j ↪ k) : Set where
      constructor pack
      field
        first : R2 f
        cert : Stable f first
    open C public

    run : {f : j ↪ k} → C f → R0 f
    run u = prev1 (prev2 (first u))

    idC : C (one {k})
    idC = pack id2 (λ _ _ _ h → h)

    infixr 18 _⋆_
    _⋆_ : {f : j ↪ k} {g : i ↪ j} → C f → C g → C (f ∘ g)
    _⋆_ {f = f} {g} u v = pack (seq2 {f = f} {g} (first u) (first v))
      λ l h w a → cert u l (g ∘ h) (seq2 {f = g} {h} (first v) w) (cert v l h w a)

    can : (f : j ↪ k) → C f
    can f = pack (chosen f) λ i g v h →
      cong (seq2 {f = f} {g} (chosen f)) h ∙ mult f g

    unique : (f : j ↪ k) → isContr (C f)
    unique {j} f = can f , contract
      where
      prop : (v : R2 f) → isProp (Stable f v)
      prop v = isPropΠ λ _ → isPropΠ λ g → isPropΠ λ u → isPropΠ λ _ →
               bound2 (f ∘ g) (seq2 {f = f} {g} v u) (chosen (f ∘ g))
      contract : (u : C f) → can f ≡ u
      contract u = sameFirst (can f) u (sym (cert u j one id2 unit))
        where
        sameFirst : (a b : C f) → first a ≡ first b → a ≡ b
        sameFirst (pack a x) (pack .a y) refl = cong (pack a) (prop a x y)


    act : {f : j ↪ k} → C f → M k → M j
    act {f = f} u (b , x) = base f b , run u b x

    strict : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) (x : M k) →
             act (u ⋆ v) x ≡ act v (act u x)
    strict u v x = refl

    strict-assoc : {f : j ↪ k} {g : i ↪ j} {h : d ↪ i}
                   (u : C f) (v : C g) (w : C h) →
                   (u ⋆ v) ⋆ w ≡ u ⋆ (v ⋆ w)
    strict-assoc u v w = refl

    -- At each face, evaluating a coherent family at the chosen action
    -- is an equivalence. Its inverse transports along the contraction.
    module Layer (d : ℕ) (Y : M d → Set) where
      Labels : M k → Set
      Labels {k} x = (g : d ↪ k) (v : C g) → Y (act v x)

      Usual : M k → Set
      Usual {k} x = (g : d ↪ k) → Y (act (can g) x)

      compare : (x : M k) → Iso (Labels x) (Usual x)
      compare x .Iso.fun a g = a g (can g)
      compare x .Iso.inv a g =
        Iso.inv (evaluate {B = λ v → Y (act v x)} (unique g)) (a g)
      compare x .Iso.rightInv a = funExt λ g →
        Iso.rightInv (evaluate {B = λ v → Y (act v x)} (unique g)) (a g)
      compare x .Iso.leftInv a = funExt λ g →
        Iso.leftInv (evaluate {B = λ v → Y (act v x)} (unique g)) (a g)

      N : ℕ → Set
      N k = Σ (M k) Labels

      next : {f : j ↪ k} → C f → N k → N j
      next {f = f} u (x , a) = act u x , λ g v → a (f ∘ g) (u ⋆ v)

      next-comp : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) (x : N k) →
                  next (u ⋆ v) x ≡ next v (next u x)
      next-comp u v x = refl

      next-unit : (x : N k) → next idC x ≡ x
      next-unit x = refl

      -- Agreement with the transported restriction on usual labels.
      natural : (f : j ↪ k) (x : M k) (a : Labels x) (g : d ↪ j) →
        subst (λ v → Y (act v x)) (snd (unique (f ∘ g)) (can f ⋆ can g))
          (Iso.fun (compare x) a (f ∘ g))
        ≡ Iso.fun (compare (act (can f) x)) (snd (next (can f) (x , a))) g
      natural f x a g = section-ap (λ v → Y (act v x))
        (a (f ∘ g)) (snd (unique (f ∘ g)) (can f ⋆ can g))

      -- The fibre of a new stage, keeping the base literally fixed.
      G : (k : ℕ) → B k → Set
      G k b = Σ (F k b) λ x → Labels (b , x)

      move : {f : j ↪ k} → C f → (b : B k) → G k b → G j (base f b)
      move {f = f} u b (x , a) = run u b x , λ g v → a (f ∘ g) (u ⋆ v)

      module Growing (h : (x : M d) → isTwo (Y x)) where
        group : (k : ℕ) (b : B k) → isTwo (G k b)
        group k b = isTwoΣ (small k b)
          (λ _ → isTwoΠ λ _ → isTwoΠ λ _ → h _)

        module Raw0 = Actions G

        -- Express the first path pointwise. Whiskering it amounts
        -- to precomposing the argument, even with ordinary identity types.
        P′ : (f : j ↪ k) → Raw0.R0 f → Set
        P′ {k = k} f v = Σ (C f) λ u →
          (b : B k) (x : G k b) → move u b x ≡ v b x

        total′ : (f : j ↪ k) → isContr (Σ (Raw0.R0 f) (P′ f))
        total′ {j} {k} f = swap (fst c) , λ t → cong swap
          (snd c (fst (snd t) , fst t , snd (snd t)))
          where
          dataAt : C f → Set
          dataAt u = MapsOut.P (G k) (λ b _ → G j (base f b)) (move u)
          c : isContr (Σ (C f) dataAt)
          c = isContrΣ (unique f)
            (λ u → MapsOut.contract (G k) (λ b _ → G j (base f b)) (move u))
          swap : Σ (C f) dataAt → Σ (Raw0.R0 f) (P′ f)
          swap (u , v , p) = v , u , p


        test1 : Test isGroupoid Raw0.R0 Raw0.id0
        test1 = record
          { Good = P′
          ; witness = λ f v → isGroupoidΣ (isContr→isGroupoid (unique f))
              (λ u → isGroupoidΠ λ b → isGroupoidΠ λ x → group _ _ (move u b x) (v b x))
          ; total = total′
          ; identity = idC , λ _ _ → refl }

        module Raw1 = Raw0.Pass1 test1
        level1 : (f : j ↪ k) → isGroupoid (Raw1.R1 f)
        level1 = Raw1.bound1

        promote1 : {f : j ↪ k} → C f → Raw1.R1 f
        promote1 {f = f} u = Raw1.raw1 (move u)
          λ i g w a → (u ⋆ fst a) , λ b x → snd a (base f b) (move u b x)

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

        stage : Stage
        stage = record
          { F = G ; small = group ; A1 = test1 ; A2 = test2
          ; chosen = λ f → promote2 (can f)
          ; unit = promote-unit ∙ cong promote2 (sym (snd (unique one) idC))
          ; mult = λ f g → preserve2 (can f) (can g)
              ∙ cong promote2 (sym (snd (unique (f ∘ g)) (can f ⋆ can g))) }

      extend : ((x : M d) → isTwo (Y x)) → Stage
      extend = Growing.stage

      -- A further arbitrary dependent layer, using the SAME C.
      module Top (e : ℕ) (Z : N e → Set) where
        More : N k → Set
        More {k} x = (g : e ↪ k) (v : C g) → Z (next v x)

        top : ℕ → Set
        top k = Σ (N k) More

        pull : {f : j ↪ k} → C f → top k → top j
        pull {f = f} u (x , a) = next u x , λ g v → a (f ∘ g) (u ⋆ v)

        pull-comp : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) (x : top k) →
                    pull (u ⋆ v) x ≡ pull v (pull u x)
        pull-comp u v x = refl

        pull-unit : (x : top k) → pull idC x ≡ x
        pull-unit x = refl

        top-compare : (x : N k) (g : e ↪ k) →
                      Iso ((v : C g) → Z (next v x)) (Z (next (can g) x))
        top-compare x g = evaluate {B = λ v → Z (next v x)} (unique g)

  module Repack (S : Stage) (d : ℕ) (Y : Resolve.M S d → Set)
                (h : (x : Resolve.M S d) → isTwo (Y x)) where
    open Resolve S
    open Layer d Y
    open Growing h
    -- The recursively packed matching object is just a
    -- reassociation of N. Check also its action, pointwise.
    packN : N k → Resolve.M stage k
    packN ((b , x) , a) = b , x , a

    unpackN : Resolve.M stage k → N k
    unpackN (b , x , a) = (b , x) , a

    agrees : Iso (N k) (Resolve.M stage k)
    agrees = iso packN unpackN (λ _ → refl) (λ _ → refl)

    compatible : (f : j ↪ k) (x : N k) →
      packN (next (can f) x) ≡ Resolve.act stage (Resolve.can stage f) (packN x)
    compatible f x = refl

  -- The n-th extension adds faces with n + 4 vertices. The preceding
  -- tower is literally the first projection of its extension.
  arity : ℕ → ℕ
  arity zero = 4
  arity (suc n) = suc (arity n)

  Tower : ℕ → Set₁
  result : (n : ℕ) → Tower n → Stage

  Tower zero = ⊤ {lsuc lzero}
  Tower (suc n) = Σ (Tower n) λ t →
    Resolve.M (result n t) (arity n) → Σ Set isTwo

  result zero t = start
  result (suc n) (t , Y) = Resolve.Layer.extend (result n t)
    (arity n) (λ x → fst (Y x)) (λ x → snd (Y x))

  module Finished (n : ℕ) (t : Tower n) where
    open Resolve (result n t) public
    Caps : Set₁
    Caps = Σ (M (arity n) → Set) λ Y → Layer.N (arity n) Y (suc (arity n)) → Set


module Over (V : Set) (E : Points.P V 2 → Set)
            (T : Points.Edges.Q V E 3 → Set) =
  Plan V E T (Points.Edges.Skeleton.blank V E T)

-- Arity is the number of vertices. From arity four up the new
-- families have 2-type fibres, with arbitrary dependence on the
-- full boundary. No restriction is made on the first three families.
SST : ℕ → Set₁
SST zero = ⊤ {lsuc lzero}
SST 1 = Set
SST 2 = Σ Set (λ V → Points.P V 2 → Set)
SST (suc (suc (suc n))) =
  Σ Set λ V → Σ (Points.P V 2 → Set) λ E →
  Σ (Points.Edges.Q V E 3 → Set) λ T → Over.Tower V E T n

truncate : (n : ℕ) → SST (suc n) → SST n
truncate zero _ = tt
truncate 1 (V , E) = V
truncate 2 (V , E , T , _) = V , E
truncate (suc (suc (suc n))) (V , E , T , t , _) = V , E , T , t

-- The first unrestricted pair above the groupoid block. These extra
-- layers do not enter the recursive call defining SST.
Capped : ℕ → Set₁
Capped n = Σ (SST (suc (suc (suc n)))) λ { (V , E , T , t) →
  Over.Finished.Caps V E T n t }
