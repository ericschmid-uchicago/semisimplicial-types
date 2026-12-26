{-# OPTIONS --safe --without-K #-}
open import UAFoundation
module BookTri (ua : Univalence) where

-- BookTwo with a third test. Fibres are 3-types, the three tests
-- have 2-type, groupoid and set witnesses, and the last action types
-- are sets. The second promotion is multiplicative only up to a path.
-- The third promotion stores that path in its certificates, and its
-- own multiplication law is the associativity of those paths.
open import BookLevels ua using (isTwo; isTwoΠ; isTwoΣ; isContr→isTwo)
open import BookThreeLevels ua using (isThree; isThreeΠ; isThreeΣ; isTwo→isThree; isTwoRetract)
open import BookSST ua using (_↪_; one; _∘_; module Points; Iso; iso; evaluate; section-ap; module MapsOut)
import BookSST as Base
open import BookTwo ua using (Test; graphContr; evalGroupoid; evalSet)
open import BookCoherence ua using (compose-ap; cong-∙)
open Test
open FromUA ua

private
  variable i j k l d : ℕ
  Unit = ⊤ {lzero}
  isContrUnit : isContr Unit
  isContrUnit = tt , λ _ → refl

evalTwo : {A : Set} (P D : A → Set) →
          isContr (Σ A P) → ((u : A) → isTwo (D u)) →
          ((v : Σ A D) → P (fst v)) → isTwo (Σ A D)
evalTwo {A} P D c d ε = isTwoRetract into out (λ _ → refl)
  (isTwoΣ (isContr→isTwo c) λ a → d (fst a))
  where
  into : Σ A D → Σ (Σ A P) (λ a → D (fst a))
  into v = (fst v , ε v) , snd v
  out : Σ (Σ A P) (λ a → D (fst a)) → Σ A D
  out v = fst (fst v) , snd v

-- Paths between functions of four arguments are determined by
-- their values. This uses the computation rule of funExt.
module Four {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
            {D : (a : A) (b : B a) → C a b → Set}
            {X : (a : A) (b : B a) (c : C a b) → D a b c → Set} where
  Fn = (a : A) (b : B a) (c : C a b) (d : D a b c) → X a b c d

  at : {F G : Fn} → F ≡ G → (a : A) (b : B a) (c : C a b) (d : D a b c) →
       F a b c d ≡ G a b c d
  at e a b c d = cong (λ F → F a b c d) e

  ext : {F G : Fn} → ((a : A) (b : B a) (c : C a b) (d : D a b c) →
        F a b c d ≡ G a b c d) → F ≡ G
  ext p = funExt λ a → funExt λ b → funExt λ c → funExt (p a b c)

  private
    nest : {F G : Fn} (e : F ≡ G) (a : A) (b : B a) (c : C a b) (d : D a b c) →
      cong (λ s → s d) (cong (λ s → s c) (cong (λ s → s b) (cong (λ s → s a) e)))
      ≡ at e a b c d
    nest refl a b c d = refl

    one-level : {I : Set} {P : I → Set} {f g : (x : I) → P x} (e e′ : f ≡ g) →
      ((x : I) → cong (λ s → s x) e ≡ cong (λ s → s x) e′) → e ≡ e′
    one-level {f = f} e e′ h = eta e ∙ cong funExt (funExt h) ∙ sym (eta e′)
      where
      eta : {g′ : _} (q : f ≡ g′) → q ≡ funExt (λ x → cong (λ s → s x) q)
      eta refl = sym (funExt-refl f)

  beta : {F G : Fn} (p : (a : A) (b : B a) (c : C a b) (d : D a b c) →
         F a b c d ≡ G a b c d) (a : A) (b : B a) (c : C a b) (d : D a b c) →
         at (ext p) a b c d ≡ p a b c d
  beta p a b c d = sym (nest (ext p) a b c d)
    ∙ cong (λ q → cong (λ s → s d) (cong (λ s → s c) (cong (λ s → s b) q)))
        (funExt-β (λ a → funExt λ b → funExt λ c → funExt (p a b c)) a)
    ∙ cong (λ q → cong (λ s → s d) (cong (λ s → s c) q))
        (funExt-β (λ b → funExt λ c → funExt (p a b c)) b)
    ∙ cong (cong (λ s → s d)) (funExt-β (λ c → funExt (p a b c)) c)
    ∙ funExt-β (p a b c) d

  unique : {F G : Fn} (e e′ : F ≡ G) →
    ((a : A) (b : B a) (c : C a b) (d : D a b c) → at e a b c d ≡ at e′ a b c d) →
    e ≡ e′
  unique e e′ h = one-level e e′ λ a → one-level _ _ λ b → one-level _ _ λ c →
    one-level _ _ λ d → nest e a b c d ∙ h a b c d ∙ sym (nest e′ a b c d)

private
  -- Transport of a point of a graph along a path in the parameter.
  graph-move : {A Y Z : Set} (P : A → Y) (s : Z → Y) {z z′ : Z} (p : z ≡ z′)
    (c : A) (q : P c ≡ s z) →
    subst (λ t → Σ A (λ a → P a ≡ s t)) p (c , q) ≡ (c , q ∙ cong s p)
  graph-move P s refl c q = cong (c ,_) (sym (∙-reflʳ q))

  -- From the square a ∙ b = c ∙ d to the form used by a certificate.
  to-cert : {X Y : Set} (S : Y → X) {y₁ y₂ : Y} (p : y₁ ≡ y₂) {D₀ B₁ : X}
    (b : S y₂ ≡ D₀) (c : S y₁ ≡ B₁) (d : B₁ ≡ D₀) →
    cong S p ∙ b ≡ c ∙ d →
    (sym b ∙ cong S (sym p ∙ refl)) ∙ c ≡ sym d ∙ refl
  to-cert S refl .refl refl refl refl = refl

  to-unit : {X : Set} {s t r : X} (x : s ≡ t) (y : t ≡ r) (q : s ≡ r) →
    x ∙ y ≡ q → x ≡ q ∙ sym y
  to-unit refl refl .refl refl = refl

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

    module Pass1 (A1 : Test isTwo R0 id0) where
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

      bound1 : (f : j ↪ k) → isTwo (R1 f)
      bound1 {j} f = isTwoRetract
        (λ u → prev1 u , cert1 u) (λ u → raw1 (fst u) (snd u)) (λ _ → refl)
        (evalTwo (Good A1 f) (Stable1 f) (total A1 f)
        (λ _ → isTwoΠ λ _ → isTwoΠ λ _ →
               isTwoΠ λ _ → isTwoΠ λ _ → witness A1 _ _)
        (λ u → snd u j one id0 (identity A1)))

      module Pass2 (A2 : Test isGroupoid R1 id1) where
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

        bound2 : (f : j ↪ k) → isGroupoid (R2 f)
        bound2 {j} f = isGroupoidRetract
          (λ u → prev2 u , cert2 u) (λ u → raw2 (fst u) (snd u)) (λ _ → refl)
          (evalGroupoid (Good A2 f) (Stable2 f) (total A2 f)
          (λ _ → isGroupoidΠ λ _ → isGroupoidΠ λ _ →
                 isGroupoidΠ λ _ → isGroupoidΠ λ _ → witness A2 _ _)
          (λ u → snd u j one id1 (identity A2)))

        module Pass3 (A3 : Test isSet R2 id2) where
          Stable3 : (f : j ↪ k) → R2 f → Set
          Stable3 {j} f u = (i : ℕ) (g : i ↪ j) (v : R2 g) → Good A3 g v →
            Good A3 (f ∘ g) (seq2 {f = f} {g} u v)

          record R3 {j k : ℕ} (f : j ↪ k) : Set where
            constructor raw3
            field
              prev3 : R2 f
              cert3 : Stable3 f prev3
          open R3 public

          id3 : R3 (one {k})
          id3 = raw3 id2 λ _ _ _ a → a

          seq3 : {f : j ↪ k} {g : i ↪ j} → R3 f → R3 g → R3 (f ∘ g)
          seq3 {f = f} {g} u v = raw3 (seq2 {f = f} {g} (prev3 u) (prev3 v))
            λ l h w a → cert3 u l (g ∘ h) (seq2 {f = g} {h} (prev3 v) w) (cert3 v l h w a)

          bound3 : (f : j ↪ k) → isSet (R3 f)
          bound3 {j} f = isSetRetract
            (λ u → prev3 u , cert3 u) (λ u → raw3 (fst u) (snd u)) (λ _ → refl)
            (evalSet (Good A3 f) (Stable3 f) (total A3 f)
            (λ _ → isSetΠ λ _ → isSetΠ λ _ →
                   isSetΠ λ _ → isSetΠ λ _ → witness A3 _ _)
            (λ u → snd u j one id2 (identity A3)))

  record Stage : Set₁ where
    field
      F : Family
      small : ∀ k b → isThree (F k b)
    open Actions F
    field A1 : Test isTwo R0 id0
    open Pass1 A1
    field A2 : Test isGroupoid R1 id1
    open Pass2 A2
    field A3 : Test isSet R2 id2
    open Pass3 A3
    field
      chosen : ∀ {j k} (f : j ↪ k) → R3 f
      unit : ∀ {k} → id3 ≡ chosen (one {k})
      mult : ∀ {i j k} (f : j ↪ k) (g : i ↪ j) →
             seq3 {f = f} {g} (chosen f) (chosen g) ≡ chosen (f ∘ g)

  module Initial where
    open Actions (λ _ _ → Unit)
    contr0 : (f : j ↪ k) → isContr (R0 f)
    contr0 f = isContrΠ λ _ → isContrΠ λ _ → isContrUnit

    A1 : Test isTwo R0 id0
    A1 = record
      { Good = λ _ _ → Unit
      ; witness = λ _ _ → isContr→isTwo isContrUnit
      ; total = λ f → isContrΣ (contr0 f) λ _ → isContrUnit
      ; identity = tt }
    open Pass1 A1

    contr1 : (f : j ↪ k) → isContr (R1 f)
    contr1 f = isContrRetract
      (λ u → prev1 u , cert1 u) (λ u → raw1 (fst u) (snd u)) (λ _ → refl)
      (isContrΣ (contr0 f) λ _ →
       isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrUnit)

    A2 : Test isGroupoid R1 id1
    A2 = record
      { Good = λ _ _ → Unit
      ; witness = λ _ _ → isContr→isGroupoid isContrUnit
      ; total = λ f → isContrΣ (contr1 f) λ _ → isContrUnit
      ; identity = tt }
    open Pass2 A2

    contr2 : (f : j ↪ k) → isContr (R2 f)
    contr2 f = isContrRetract
      (λ u → prev2 u , cert2 u) (λ u → raw2 (fst u) (snd u)) (λ _ → refl)
      (isContrΣ (contr1 f) λ _ →
       isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrΠ λ _ → isContrUnit)

    A3 : Test isSet R2 id2
    A3 = record
      { Good = λ _ _ → Unit
      ; witness = λ _ _ → isContr→isSet isContrUnit
      ; total = λ f → isContrΣ (contr2 f) λ _ → isContrUnit
      ; identity = tt }
    open Pass3 A3

    start : Stage
    start = record
      { F = λ _ _ → Unit
      ; small = λ _ _ → isTwo→isThree (isContr→isTwo isContrUnit)
      ; A1 = A1
      ; A2 = A2
      ; A3 = A3
      ; chosen = λ _ → raw3 (raw2 (raw1 (λ _ x → x) (λ _ _ _ a → a)) (λ _ _ _ a → a))
                            (λ _ _ _ a → a)
      ; unit = refl
      ; mult = λ _ _ → refl }
  open Initial public using (start)

  module Resolve (S : Stage) where
    open Stage S
    open Actions F
    open Pass1 A1
    open Pass2 A2
    open Pass3 A3

    M : ℕ → Set
    M k = Σ (B k) (F k)

    -- The last test compares candidates in a set of actions.
    Stable : (f : j ↪ k) → R3 f → Set
    Stable {j} f u = (i : ℕ) (g : i ↪ j) (v : R3 g) → v ≡ chosen g →
                      seq3 {f = f} {g} u v ≡ chosen (f ∘ g)

    record C {j k : ℕ} (f : j ↪ k) : Set where
      constructor pack
      field
        first : R3 f
        cert : Stable f first
    open C public

    run : {f : j ↪ k} → C f → R0 f
    run u = prev1 (prev2 (prev3 (first u)))

    idC : C (one {k})
    idC = pack id3 (λ _ _ _ h → h)

    infixr 18 _⋆_
    _⋆_ : {f : j ↪ k} {g : i ↪ j} → C f → C g → C (f ∘ g)
    _⋆_ {f = f} {g} u v = pack (seq3 {f = f} {g} (first u) (first v))
      λ l h w a → cert u l (g ∘ h) (seq3 {f = g} {h} (first v) w) (cert v l h w a)

    can : (f : j ↪ k) → C f
    can f = pack (chosen f) λ i g v h →
      cong (seq3 {f = f} {g} (chosen f)) h ∙ mult f g

    unique : (f : j ↪ k) → isContr (C f)
    unique {j} f = can f , contract
      where
      prop : (v : R3 f) → isProp (Stable f v)
      prop v = isPropΠ λ _ → isPropΠ λ g → isPropΠ λ u → isPropΠ λ _ →
               bound3 (f ∘ g) (seq3 {f = f} {g} v u) (chosen (f ∘ g))
      contract : (u : C f) → can f ≡ u
      contract u = sameFirst (can f) u (sym (cert u j one id3 unit))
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

      natural : (f : j ↪ k) (x : M k) (a : Labels x) (g : d ↪ j) →
        subst (λ v → Y (act v x)) (snd (unique (f ∘ g)) (can f ⋆ can g))
          (Iso.fun (compare x) a (f ∘ g))
        ≡ Iso.fun (compare (act (can f) x)) (snd (next (can f) (x , a))) g
      natural f x a g = section-ap (λ v → Y (act v x))
        (a (f ∘ g)) (snd (unique (f ∘ g)) (can f ⋆ can g))

      G : (k : ℕ) → B k → Set
      G k b = Σ (F k b) λ x → Labels (b , x)

      move : {f : j ↪ k} → C f → (b : B k) → G k b → G j (base f b)
      move {f = f} u b (x , a) = run u b x , λ g v → a (f ∘ g) (u ⋆ v)

      module Growing (h : (x : M d) → isThree (Y x)) where
        group : (k : ℕ) (b : B k) → isThree (G k b)
        group k b = isThreeΣ (small k b)
          (λ _ → isThreeΠ λ _ → isThreeΠ λ _ → h _)

        module Raw0 = Actions G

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

        test1 : Test isTwo Raw0.R0 Raw0.id0
        test1 = record
          { Good = P′
          ; witness = λ f v → isTwoΣ (isContr→isTwo (unique f))
              (λ u → isTwoΠ λ b → isTwoΠ λ x → group _ _ (move u b x) (v b x))
          ; total = total′
          ; identity = idC , λ _ _ → refl }

        module Raw1 = Raw0.Pass1 test1
        level1 : (f : j ↪ k) → isTwo (Raw1.R1 f)
        level1 = Raw1.bound1

        promote1 : {f : j ↪ k} → C f → Raw1.R1 f
        promote1 {f = f} u = Raw1.raw1 (move u)
          λ i g w a → (u ⋆ fst a) , λ b x → snd a (base f b) (move u b x)

        preserve1 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
          Raw1.seq1 {f = f} {g} (promote1 u) (promote1 v) ≡ promote1 (u ⋆ v)
        preserve1 u v = refl

        test2 : Test isGroupoid Raw1.R1 Raw1.id1
        test2 = record
          { Good = λ f v → Σ (C f) λ u → promote1 u ≡ v
          ; witness = λ f v → isGroupoidΣ (isContr→isGroupoid (unique f))
              (λ u → level1 f (promote1 u) v)
          ; total = λ f → graphContr (unique f) promote1
          ; identity = idC , refl }

        module Raw2 = Raw1.Pass2 test2
        level2 : (f : j ↪ k) → isGroupoid (Raw2.R2 f)
        level2 = Raw2.bound2

        promote2 : {f : j ↪ k} → C f → Raw2.R2 f
        promote2 {f = f} u = Raw2.raw2 (promote1 u)
          λ i g w a → (u ⋆ fst a) , cong (Raw1.seq1 {f = f} {g} (promote1 u)) (snd a)

        -- The comparison of certificates, at one continuation.
        point2 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g)
          (l : ℕ) (h : l ↪ i) (w : Raw1.R1 h) (a : Good test2 h w) →
          Raw2.cert2 (Raw2.seq2 {f = f} {g} (promote2 u) (promote2 v)) l h w a ≡
          Raw2.cert2 (promote2 (u ⋆ v)) l h w a
        point2 u v l h .(promote1 c) (c , refl) = refl

        certs2 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
          Raw2.cert2 (Raw2.seq2 {f = f} {g} (promote2 u) (promote2 v)) ≡
          Raw2.cert2 (promote2 (u ⋆ v))
        certs2 u v = Four.ext (point2 u v)

        preserve2 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
          Raw2.seq2 {f = f} {g} (promote2 u) (promote2 v) ≡ promote2 (u ⋆ v)
        preserve2 u v = cong (Raw2.raw2 (promote1 (u ⋆ v))) (certs2 u v)

        unit-point2 : ∀ {k} (l : ℕ) (h : l ↪ k) (w : Raw1.R1 h) (a : Good test2 h w) →
          a ≡ Raw2.cert2 (promote2 (idC {k})) l h w a
        unit-point2 l h .(promote1 c) (c , refl) = refl

        unit-certs2 : ∀ {k} → Raw2.cert2 (Raw2.id2 {k}) ≡ Raw2.cert2 (promote2 idC)
        unit-certs2 = Four.ext unit-point2

        promote-unit2 : ∀ {k} → Raw2.id2 {k} ≡ promote2 idC
        promote-unit2 = cong (Raw2.raw2 Raw1.id1) unit-certs2

        test3 : Test isSet Raw2.R2 Raw2.id2
        test3 = record
          { Good = λ f v → Σ (C f) λ u → promote2 u ≡ v
          ; witness = λ f v → isSetΣ (isContr→isSet (unique f))
              (λ u → level2 f (promote2 u) v)
          ; total = λ f → graphContr (unique f) promote2
          ; identity = idC , promote-unit2′ }
          where
          promote-unit2′ : ∀ {k} → promote2 (idC {k}) ≡ Raw2.id2
          promote-unit2′ = sym promote-unit2

        module Raw3 = Raw2.Pass3 test3
        level3 : (f : j ↪ k) → isSet (Raw3.R3 f)
        level3 = Raw3.bound3

        -- The third promotion keeps the multiplication path of the
        -- second one in its certificate.
        promote3 : {f : j ↪ k} → C f → Raw3.R3 f
        promote3 {f = f} u = Raw3.raw3 (promote2 u)
          λ i g w a → (u ⋆ fst a) ,
            sym (preserve2 u (fst a)) ∙
            cong (Raw2.seq2 {f = f} {g} (promote2 u)) (snd a)

        path3 : {f : j ↪ k} {x y : Raw2.R2 f} (p : x ≡ y)
          (σ : Raw3.Stable3 f x) (τ : Raw3.Stable3 f y) →
          ((l : ℕ) (h : l ↪ j) (w : Raw2.R2 h) (a : Good test3 h w) →
            subst (λ z → Good test3 (f ∘ h) (Raw2.seq2 {f = f} {h} z w)) p (σ l h w a)
            ≡ τ l h w a) →
          Raw3.raw3 x σ ≡ Raw3.raw3 y τ
        path3 refl σ τ e = cong (Raw3.raw3 _) (Four.ext e)

        -- Associativity of the multiplication paths of promote2.
        -- All four paths lie over one action in R1. On certificates
        -- both composites are reflexivity at every canonical witness.
        module Assoc {f : j ↪ k} {g : i ↪ j} {h : l ↪ i}
                     (u : C f) (v : C g) (c : C h) where
          X : Raw1.R1 (f ∘ g ∘ h)
          X = promote1 (u ⋆ v ⋆ c)

          Φ : Raw2.Stable2 (g ∘ h) (promote1 (v ⋆ c)) → Raw2.Stable2 (f ∘ g ∘ h) X
          Φ κ l′ h′ w a = Raw2.cert2 (promote2 u) l′ ((g ∘ h) ∘ h′)
            (Raw1.seq1 {f = g ∘ h} {h′} (promote1 (v ⋆ c)) w) (κ l′ h′ w a)

          Ψ : Raw2.Stable2 (f ∘ g) (promote1 (u ⋆ v)) → Raw2.Stable2 (f ∘ g ∘ h) X
          Ψ σ l′ h′ w a = σ l′ (h ∘ h′) (Raw1.seq1 {f = h} {h′} (promote1 c) w)
            (Raw2.cert2 (promote2 c) l′ h′ w a)

          E₁ = certs2 v c
          E₂ = certs2 u (v ⋆ c)
          E₃ = certs2 u v
          E₄ = certs2 (u ⋆ v) c

          both : {Z : Set} {z : Z} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
          both refl refl = refl

          pointwise : (l′ : ℕ) (h′ : l′ ↪ l) (w : Raw1.R1 h′) (a : Good test2 h′ w) →
            Four.at (cong Φ E₁ ∙ E₂) l′ h′ w a ≡ Four.at (cong Ψ E₃ ∙ E₄) l′ h′ w a
          pointwise l′ h′ .(promote1 c′) (c′ , refl) = left ∙ sym right
            where
            ev : Raw2.Stable2 (f ∘ g ∘ h) X → _
            ev F = F l′ h′ (promote1 c′) (c′ , refl)
            Θ = Raw2.cert2 (promote2 u) l′ ((g ∘ h) ∘ h′)
                  (Raw1.seq1 {f = g ∘ h} {h′} (promote1 (v ⋆ c)) (promote1 c′))
            left : cong ev (cong Φ E₁ ∙ E₂) ≡ refl
            left = cong-∙ ev (cong Φ E₁) E₂
              ∙ both
                  (compose-ap Φ ev E₁
                   ∙ sym (compose-ap (λ κ → κ l′ h′ (promote1 c′) (c′ , refl)) Θ E₁)
                   ∙ cong (cong Θ) (Four.beta (point2 v c) l′ h′ (promote1 c′) (c′ , refl)))
                  (Four.beta (point2 u (v ⋆ c)) l′ h′ (promote1 c′) (c′ , refl))
            right : cong ev (cong Ψ E₃ ∙ E₄) ≡ refl
            right = cong-∙ ev (cong Ψ E₃) E₄
              ∙ both
                  (compose-ap Ψ ev E₃
                   ∙ Four.beta (point2 u v) l′ (h ∘ h′) (promote1 (c ⋆ c′)) (c ⋆ c′ , refl))
                  (Four.beta (point2 (u ⋆ v) c) l′ h′ (promote1 c′) (c′ , refl))

          certs : cong Φ E₁ ∙ E₂ ≡ cong Ψ E₃ ∙ E₄
          certs = Four.unique _ _ pointwise

          SL : Raw2.R2 (g ∘ h) → Raw2.R2 (f ∘ g ∘ h)
          SL = Raw2.seq2 {f = f} {g ∘ h} (promote2 u)
          SR : Raw2.R2 (f ∘ g) → Raw2.R2 (f ∘ g ∘ h)
          SR z = Raw2.seq2 {f = f ∘ g} {h} z (promote2 c)

          whiskerL : cong SL (preserve2 v c) ≡ cong (Raw2.raw2 X) (cong Φ E₁)
          whiskerL = compose-ap (Raw2.raw2 (promote1 (v ⋆ c))) SL E₁
            ∙ sym (compose-ap Φ (Raw2.raw2 X) E₁)

          whiskerR : cong SR (preserve2 u v) ≡ cong (Raw2.raw2 X) (cong Ψ E₃)
          whiskerR = compose-ap (Raw2.raw2 (promote1 (u ⋆ v))) SR E₃
            ∙ sym (compose-ap Ψ (Raw2.raw2 X) E₃)

          law : cong SL (preserve2 v c) ∙ preserve2 u (v ⋆ c)
                ≡ cong SR (preserve2 u v) ∙ preserve2 (u ⋆ v) c
          law = cong (_∙ preserve2 u (v ⋆ c)) whiskerL
            ∙ sym (cong-∙ (Raw2.raw2 X) (cong Φ E₁) E₂)
            ∙ cong (cong (Raw2.raw2 X)) certs
            ∙ cong-∙ (Raw2.raw2 X) (cong Ψ E₃) E₄
            ∙ cong (_∙ preserve2 (u ⋆ v) c) (sym whiskerR)

        preserve3 : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
          Raw3.seq3 {f = f} {g} (promote3 u) (promote3 v) ≡ promote3 (u ⋆ v)
        preserve3 {f = f} {g} u v = path3 (preserve2 u v)
          (Raw3.cert3 (Raw3.seq3 {f = f} {g} (promote3 u) (promote3 v)))
          (Raw3.cert3 (promote3 (u ⋆ v))) point
          where
          point : (l : ℕ) (h : l ↪ _) (w : Raw2.R2 h) (a : Good test3 h w) →
            subst (λ z → Good test3 ((f ∘ g) ∘ h) (Raw2.seq2 {f = f ∘ g} {h} z w))
              (preserve2 u v)
              (Raw3.cert3 (Raw3.seq3 {f = f} {g} (promote3 u) (promote3 v)) l h w a)
            ≡ Raw3.cert3 (promote3 (u ⋆ v)) l h w a
          point l h .(promote2 c) (c , refl) =
            graph-move promote2 A.SR (preserve2 u v) (u ⋆ v ⋆ c) _
            ∙ cong (u ⋆ v ⋆ c ,_)
                (to-cert A.SL (preserve2 v c) (preserve2 u (v ⋆ c))
                  (cong A.SR (preserve2 u v)) (preserve2 (u ⋆ v) c) A.law)
            where module A = Assoc u v c

        -- The unit law of the multiplication paths.
        module UnitLaw {h : l ↪ k} (c : C h) where
          X : Raw1.R1 h
          X = promote1 c

          Ψ : Raw2.Stable2 one (Raw1.id1 {k}) → Raw2.Stable2 h X
          Ψ σ l′ h′ w a = σ l′ (h ∘ h′) (Raw1.seq1 {f = h} {h′} (promote1 c) w)
            (Raw2.cert2 (promote2 c) l′ h′ w a)

          both : {Z : Set} {z : Z} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
          both refl refl = refl

          pointwise : (l′ : ℕ) (h′ : l′ ↪ l) (w : Raw1.R1 h′) (a : Good test2 h′ w) →
            Four.at (cong Ψ unit-certs2 ∙ certs2 idC c) l′ h′ w a ≡ refl
          pointwise l′ h′ .(promote1 c′) (c′ , refl) =
            cong-∙ ev (cong Ψ unit-certs2) (certs2 idC c)
            ∙ both
                (compose-ap Ψ ev unit-certs2
                 ∙ Four.beta unit-point2 l′ (h ∘ h′) (promote1 (c ⋆ c′)) (c ⋆ c′ , refl))
                (Four.beta (point2 idC c) l′ h′ (promote1 c′) (c′ , refl))
            where
            ev : Raw2.Stable2 h X → _
            ev F = F l′ h′ (promote1 c′) (c′ , refl)

          certs : cong Ψ unit-certs2 ∙ certs2 idC c ≡ refl
          certs = Four.unique _ refl pointwise

          SR : Raw2.R2 (one {k}) → Raw2.R2 h
          SR z = Raw2.seq2 {f = one} {h} z (promote2 c)

          whisker : cong SR promote-unit2 ≡ cong (Raw2.raw2 X) (cong Ψ unit-certs2)
          whisker = compose-ap (Raw2.raw2 Raw1.id1) SR unit-certs2
            ∙ sym (compose-ap Ψ (Raw2.raw2 X) unit-certs2)

          law : cong SR promote-unit2 ∙ preserve2 idC c ≡ refl
          law = cong (_∙ preserve2 idC c) whisker
            ∙ sym (cong-∙ (Raw2.raw2 X) (cong Ψ unit-certs2) (certs2 idC c))
            ∙ cong (cong (Raw2.raw2 X)) certs

        promote-unit3 : ∀ {k} → Raw3.id3 {k} ≡ promote3 idC
        promote-unit3 {k} = path3 promote-unit2 (λ _ _ _ a → a)
          (Raw3.cert3 (promote3 idC)) point
          where
          point : (l : ℕ) (h : l ↪ k) (w : Raw2.R2 h) (a : Good test3 h w) →
            subst (λ z → Good test3 (one ∘ h) (Raw2.seq2 {f = one} {h} z w))
              promote-unit2 a
            ≡ Raw3.cert3 (promote3 idC) l h w a
          point l h .(promote2 c) (c , refl) =
            graph-move promote2 U.SR promote-unit2 c refl
            ∙ cong (c ,_)
                (to-unit (cong U.SR promote-unit2) (preserve2 idC c) refl U.law
                 ∙ sym (∙-reflʳ (sym (preserve2 idC c))))
            where module U = UnitLaw c

        stage : Stage
        stage = record
          { F = G ; small = group ; A1 = test1 ; A2 = test2 ; A3 = test3
          ; chosen = λ f → promote3 (can f)
          ; unit = promote-unit3 ∙ cong promote3 {x = idC} {y = can one} (sym (snd (unique one) idC))
          ; mult = λ f g → preserve3 (can f) (can g)
              ∙ cong promote3 {x = can f ⋆ can g} {y = can (f ∘ g)}
                  (sym (snd (unique (f ∘ g)) (can f ⋆ can g))) }

      extend : ((x : M d) → isThree (Y x)) → Stage
      extend = Growing.stage

  -- The n-th extension adds faces with n + 4 vertices.
  arity : ℕ → ℕ
  arity zero = 4
  arity (suc n) = suc (arity n)

  Tower : ℕ → Set₁
  result : (n : ℕ) → Tower n → Stage

  Tower zero = ⊤ {lsuc lzero}
  Tower (suc n) = Σ (Tower n) λ t →
    Resolve.M (result n t) (arity n) → Σ Set isThree

  result zero t = start
  result (suc n) (t , Y) = Resolve.Layer.extend (result n t)
    (arity n) (λ x → fst (Y x)) (λ x → snd (Y x))

module Over (V : Set) (E : Points.P V 2 → Set)
            (T : Points.Edges.Q V E 3 → Set) =
  Plan V E T (Points.Edges.Skeleton.blank V E T)

-- From arity four up the new families have 3-type fibres, with
-- arbitrary dependence on the full boundary, by three tests and
-- without copying part of the boundary.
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
