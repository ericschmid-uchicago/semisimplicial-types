{-# OPTIONS --safe --without-K #-}
open import UAFoundation

-- The matching construction in ordinary intensional type theory.
-- Its only additional premise is univalence for small types.
-- Inspired by C. B. Aberlé, Coherence from Cayley,
-- https://github.com/cbaberle/coherence-from-cayley.
module BookSST (ua : Univalence) where

open FromUA ua

private
  variable
    d i j k l : ℕ

data Empty : Set where
data Fin : ℕ → Set where
  z : Fin (suc k)
  s : Fin k → Fin (suc k)

_<_ : Fin k → Fin k → Set
z < z = Empty
z < s y = ⊤ {lzero}
s x < z = Empty
s x < s y = x < y

order-prop : (x y : Fin k) → isProp (x < y)
order-prop z z ()
order-prop z (s y) a b = refl
order-prop (s x) z ()
order-prop (s x) (s y) = order-prop x y

record Iso (A B : Set) : Set where
  constructor iso
  field
    fun : A → B
    inv : B → A
    rightInv : (y : B) → fun (inv y) ≡ y
    leftInv : (x : A) → inv (fun x) ≡ x

section-ap : {A : Set} (B : A → Set) (f : (x : A) → B x) {x y : A}
             (p : x ≡ y) → subst B p (f x) ≡ f y
section-ap B f refl = refl

evaluate : {A : Set} {B : A → Set} (h : isContr A) →
           Iso ((x : A) → B x) (B (fst h))
evaluate {B = B} h = iso (λ f → f (fst h)) (λ b x → subst B (snd h x) b)
  (λ b → cong (λ p → subst B p b) (isProp→isSet (isContr→isProp h) _ _ _ refl))
  (λ f → funExt λ x → section-ap B f (snd h x))

-- A pair of a map and a pointwise homotopy from a fixed map
-- is equivalent to a product of singletons, even for higher fibres.
module MapsOut {A : Set} (B : A → Set) (D : (a : A) → B a → Set)
               (f : (a : A) (b : B a) → D a b) where
  P = Σ ((a : A) (b : B a) → D a b) λ g → (a : A) (b : B a) → f a b ≡ g a b
  Q = (a : A) (b : B a) → Σ (D a b) (λ d → f a b ≡ d)

  contract : isContr P
  contract = out (fst c) , λ p → cong out (snd c (into p))
    where
    c : isContr Q
    c = isContrΠ λ a → isContrΠ λ b → isContrSingl (f a b)
    into : P → Q
    into (g , p) a b = (g a b , p a b)
    out : Q → P
    out h = (λ a b → fst (h a b)) , (λ a b → snd (h a b))

-- Compose the witnesses of strict monotonicity as functions too.
infixr 19 _∘_
infix 4 _↪_
_↪_ : ℕ → ℕ → Set
j ↪ k = Σ (Fin j → Fin k) λ f →
  (x y : Fin j) → x < y → f x < f y

one : k ↪ k
one = (λ x → x) , (λ x y h → h)

_∘_ : j ↪ k → i ↪ j → i ↪ k
f ∘ g = (λ x → fst f (fst g x)) ,
        (λ x y h → snd f (fst g x) (fst g y) (snd g x y h))

assoc : (f : j ↪ k) (g : i ↪ j) (h : d ↪ i) →
        (f ∘ g) ∘ h ≡ f ∘ (g ∘ h)
assoc f g h = refl

-- Boundaries with unrestricted vertices, edges and triangles.
module Points (V : Set) where
  P : ℕ → Set
  P k = 1 ↪ k → V

  p : j ↪ k → P k → P j
  p f x g = x (f ∘ g)

  module Edges (E : P 2 → Set) where
    Q : ℕ → Set
    Q k = Σ (P k) λ x → (g : 2 ↪ k) → E (p g x)

    q : j ↪ k → Q k → Q j
    q f (x , y) = p f x , λ g → y (f ∘ g)

    module Skeleton (T : Q 3 → Set) where
      B₀ : ℕ → Set
      B₀ k = Σ (Q k) λ x → (g : 3 ↪ k) → T (q g x)

      prefix : j ↪ k → B₀ k → B₀ j
      prefix f (x , y) = q f x , λ g → y (f ∘ g)

      prefix-comp : (f : j ↪ k) (g : i ↪ j) (b : B₀ k) →
                  prefix (f ∘ g) b ≡ prefix g (prefix f b)
      prefix-comp f g b = refl


      -- The index lists extra, unrestricted label families over the
      -- vertex, edge and triangle prefix. Each has its own arity.
      record Profile : Set₁ where
        field
          Index : Set
          dim : Index → ℕ
          Data : (i : Index) → B₀ (dim i) → Set
      open Profile

      blank : Profile
      blank = record { Index = Empty ; dim = λ () ; Data = λ () }

    module Decorated (T : Q 3 → Set) (sheet : Skeleton.Profile T) where
      open Skeleton T
      open Profile sheet

      Extra : B₀ k → Set
      Extra {k} b = (a : Index) (g : dim a ↪ k) → Data a (prefix g b)

      B : ℕ → Set
      B k = Σ (B₀ k) Extra

      base : j ↪ k → B k → B j
      base f (b , a) = prefix f b , λ t g → a t (f ∘ g)

      base-comp : (f : j ↪ k) (g : i ↪ j) (b : B k) →
                  base (f ∘ g) b ≡ base g (base f b)
      base-comp f g b = refl

      Family : Set₁
      Family = (k : ℕ) → B k → Set

      module Maps (F : Family) where
        Map : j ↪ k → Set
        Map {j} {k} f = (b : B k) → F k b → F j (base f b)

        seqMap : {f : j ↪ k} {g : i ↪ j} → Map f → Map g → Map (f ∘ g)
        seqMap {f = f} u v b x = v (base f b) (u b x)

        -- A test can remember a whole set of witnesses. Only its
        -- total space, with the map allowed to vary, must contract.
        record Test : Set₁ where
          field
            Good : ∀ {j k} (f : j ↪ k) → Map f → Set
            witnessSet : ∀ {j k} (f : j ↪ k) u → isSet (Good f u)
            total : ∀ {j k} (f : j ↪ k) → isContr (Σ (Map f) (Good f))
            identity : ∀ {k} → Good (one {k}) (λ _ x → x)

        module First (A : Test) where
          open Test A

          Stable : (f : j ↪ k) → Map f → Set
          Stable {j} f u = (i : ℕ) (g : i ↪ j) (v : Map g) → Good g v →
                             Good (f ∘ g) (seqMap {f = f} {g} u v)

          record R {j k : ℕ} (f : j ↪ k) : Set where
            constructor raw
            field
              run₁ : Map f
              cert₁ : Stable f run₁
          open R public

          idR : R (one {k})
          idR = raw (λ _ x → x) (λ _ _ _ h → h)

          infixr 18 _◇_
          _◇_ : {f : j ↪ k} {g : i ↪ j} → R f → R g → R (f ∘ g)
          _◇_ {f = f} {g} u v = raw (seqMap {f = f} {g} (run₁ u) (run₁ v))
            λ l h w a → cert₁ u l (g ∘ h) (seqMap {f = g} {h} (run₁ v) w)
                          (cert₁ v l h w a)

          -- Testing at the identity exhibits R as a retract of a set.
          rawSet : (f : j ↪ k) → isSet (R f)
          rawSet {j} f = isSetRetract into out (λ _ → refl)
            (isSetΣ (isContr→isSet (total f)) λ _ →
              isSetΠ λ _ → isSetΠ λ _ → isSetΠ λ _ → isSetΠ λ _ → witnessSet _ _)
            where
            D = Σ (Σ (Map f) (Good f)) (λ t → Stable f (fst t))
            into : R f → D
            into u = (run₁ u , cert₁ u j one (λ _ x → x) identity) , cert₁ u
            out : D → R f
            out ((v , _) , h) = raw v h

      -- The raw actions need only preserve the laws up to paths.
      record Stage : Set₁ where
        field
          F : Family
          small : ∀ k b → isGroupoid (F k b)
          tests : Maps.Test F
        open Maps.First F tests
        field
          chosen : ∀ {j k} (f : j ↪ k) → R f
          unit : ∀ {k} → idR ≡ chosen (one {k})
          mult : ∀ {i j k} (f : j ↪ k) (g : i ↪ j) →
                 chosen f ◇ chosen g ≡ chosen (f ∘ g)

      start : Stage
      start = record
        { F = λ _ _ → ⊤ {lzero} ; small = λ _ _ → isContr→isGroupoid (tt , λ _ → refl)
        ; tests = record
          { Good = λ _ _ → ⊤ {lzero} ; witnessSet = λ _ _ → isContr→isSet (tt , λ _ → refl)
          ; total = λ _ → isContrΣ (isContrΠ λ _ → isContrΠ λ _ → (tt , λ _ → refl))
                                    (λ _ → (tt , λ _ → refl))
          ; identity = tt }
        ; chosen = λ _ → Maps.First.raw (λ _ x → x) (λ _ _ _ h → h)
        ; unit = refl ; mult = λ _ _ → refl }

      module Resolve (S : Stage) where
        open Stage S
        open Maps F
        open First tests

        M : ℕ → Set
        M k = Σ (B k) (F k)

        -- Second pass. Certifying a raw action now takes values in
        -- propositions, since R is a set even for groupoid fibres.
        Stable₂ : (f : j ↪ k) → R f → Set
        Stable₂ {j} f u = (i : ℕ) (g : i ↪ j) (v : R g) → v ≡ chosen g →
                           u ◇ v ≡ chosen (f ∘ g)

        record C {j k : ℕ} (f : j ↪ k) : Set where
          constructor pack
          field
            first : R f
            cert : Stable₂ f first
        open C public

        run : {f : j ↪ k} → C f → Map f
        run u = run₁ (first u)

        idC : C (one {k})
        idC = pack idR (λ _ _ _ h → h)

        infixr 18 _⋆_
        _⋆_ : {f : j ↪ k} {g : i ↪ j} → C f → C g → C (f ∘ g)
        _⋆_ {g = g} u v = pack (first u ◇ first v)
          λ l h w a → cert u l (g ∘ h) (first v ◇ w) (cert v l h w a)

        can : (f : j ↪ k) → C f
        can f = pack (chosen f) λ i g v h → cong (chosen f ◇_) h ∙ mult f g

        unique : (f : j ↪ k) → isContr (C f)
        unique {j} f = can f , contract
          where
          prop : (v : R f) → isProp (Stable₂ f v)
          prop v = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ →
                   rawSet _ _ _
          contract : (u : C f) → can f ≡ u
          contract u = sameFirst (can f) u (sym (cert u j one idR unit))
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

          module Growing (h : (x : M d) → isGroupoid (Y x)) where
            group : (k : ℕ) (b : B k) → isGroupoid (G k b)
            group k b = isGroupoidΣ (small k b)
                (λ _ → isGroupoidΠ λ _ → isGroupoidΠ λ _ → h _)

            -- Use pointwise paths so that precomposition acts strictly
            -- on the evidence even when congruence is defined by J.
            P′ : (f : j ↪ k) → Maps.Map G f → Set
            P′ {k = k} f v = Σ (C f) λ u →
              (b : B k) (x : G k b) → move u b x ≡ v b x

            total′ : (f : j ↪ k) → isContr (Σ (Maps.Map G f) (P′ f))
            total′ {j} {k} f = swap (fst c) , λ t → cong swap
              (snd c (fst (snd t) , fst t , snd (snd t)))
              where
              dataAt : C f → Set
              dataAt u = MapsOut.P (G k) (λ b _ → G j (base f b)) (move u)
              c : isContr (Σ (C f) dataAt)
              c = isContrΣ (unique f)
                (λ u → MapsOut.contract (G k) (λ b _ → G j (base f b)) (move u))
              swap : Σ (C f) dataAt → Σ (Maps.Map G f) (P′ f)
              swap (u , v , p) = v , u , p

            test′ : Maps.Test G
            test′ = record
              { Good = P′
              ; witnessSet = λ f v → isSetΣ (isContr→isSet (unique f))
                  (λ u → isSetΠ λ b → isSetΠ λ x → group _ _ (move u b x) (v b x))
              ; total = total′
              ; identity = idC , λ _ _ → refl }

            module Raw = Maps.First G test′

            promote : {f : j ↪ k} → C f → Raw.R f
            promote {f = f} u = Raw.raw (move u)
              λ i g w a → (u ⋆ fst a) , λ b x → snd a (base f b) (move u b x)

            promote-mult : {f : j ↪ k} {g : i ↪ j} (u : C f) (v : C g) →
              Raw._◇_ (promote u) (promote v) ≡ promote (u ⋆ v)
            promote-mult u v = refl

            stage : Stage
            stage = record
              { F = G ; small = group ; tests = test′
              ; chosen = λ f → promote (can f)
              ; unit = cong promote (sym (snd (unique one) idC))
              ; mult = λ f g → cong promote (sym (snd (unique (f ∘ g)) (can f ⋆ can g)))
              }

          extend : ((x : M d) → isGroupoid (Y x)) → Stage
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
                    (h : (x : Resolve.M S d) → isGroupoid (Y x)) where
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
        Resolve.M (result n t) (arity n) → Σ Set isGroupoid

      result zero t = start
      result (suc n) (t , Y) = Resolve.Layer.extend (result n t)
        (arity n) (λ x → fst (Y x)) (λ x → snd (Y x))

      module Finished (n : ℕ) (t : Tower n) where
        open Resolve (result n t) public
        Caps : Set₁
        Caps = Σ (M (arity n) → Set) λ Y → Layer.N (arity n) Y (suc (arity n)) → Set

    -- With no extra families, the additional function space is
    -- contractible. Keep the original public module for this case.
    module Triangles (T : Q 3 → Set) where
      open Decorated T (Skeleton.blank T) public

      no-extra : (b : Skeleton.B₀ T k) → isContr (Extra b)
      no-extra b = isContrΠ λ ()

      plain-base : Iso (B k) (Skeleton.B₀ T k)
      plain-base .Iso.fun = fst
      plain-base .Iso.inv b = b , fst (no-extra b)
      plain-base .Iso.rightInv b = refl
      plain-base .Iso.leftInv (b , a) = cong (b ,_) (snd (no-extra b) a)

-- Arity is the number of vertices. From arity four up the new
-- families have groupoid fibres, with arbitrary dependence on the
-- full boundary. No restriction is made on the first three families.
SST : ℕ → Set₁
SST zero = ⊤ {lsuc lzero}
SST 1 = Set
SST 2 = Σ Set (λ V → Points.P V 2 → Set)
SST (suc (suc (suc n))) =
  Σ Set λ V → Σ (Points.P V 2 → Set) λ E →
  Σ (Points.Edges.Q V E 3 → Set) λ T → Points.Edges.Triangles.Tower V E T n

truncate : (n : ℕ) → SST (suc n) → SST n
truncate zero _ = tt
truncate 1 (V , E) = V
truncate 2 (V , E , T , _) = V , E
truncate (suc (suc (suc n))) (V , E , T , t , _) = V , E , T , t

-- The first unrestricted pair above the groupoid block. These extra
-- layers do not enter the recursive call defining SST.
Capped : ℕ → Set₁
Capped n = Σ (SST (suc (suc (suc n)))) λ { (V , E , T , t) →
  Points.Edges.Triangles.Finished.Caps V E T n t }
