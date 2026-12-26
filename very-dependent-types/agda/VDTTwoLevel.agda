{-# OPTIONS --safe --without-K --two-level #-}
------------------------------------------------------------------------
-- EVIDENCE ABOUT THE EXTENSION, NOT A PROOF IN HoTT.
--
-- The three constants Spec, M, res of the note (Section 3), for the
-- index structure of the semisimplex category, defined by ONE recursion
-- on a natural number in Agda's two-level mode.  The equation that the
-- note adds as a conversion rule,
--
--     res (res m f) g  =  res m (f · g)                      (VD-assoc)
--
-- is here a STRICT equality (an inductive family in SSet), proved by
-- the same recursion, and the clause for res at a successor transports
-- along it.  No postulate, no rewrite rule.  The single hypothesis is
-- function extensionality for the strict equality, a MODULE PARAMETER.
--
-- What this checks: the mutual recursion of Theorem 5.3 of the note
-- (interpretation in two-level type theory) is well typed, with the
-- rules of the note holding up to strict equality.
-- What it does not check: anything about the theory with the
-- conversion rule itself.
------------------------------------------------------------------------
module VDTTwoLevel where

open import Agda.Primitive

-- the OUTER (exo-) natural numbers.  Agda's two-level mode refuses to
-- eliminate the fibrant ℕ into SSet ("Cannot eliminate fibrant type ℕ
-- unless target type is also fibrant"), and the strict equality below
-- lives in SSet, so the recursion must be on the outer numbers.  The
-- passage to the inner numbers is axiom (A1) of the note and is not
-- available, hence not checked, here.
data ℕ : SSet where
  zero : ℕ
  suc  : ℕ → ℕ

record ⊤ {ℓ} : Set ℓ where
  constructor tt

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public
infixr 4 _,_

data ⊥ : Set where

data Maybe (A : Set) : Set where
  fz : Maybe A
  fs : A → Maybe A

Fin : ℕ → Set
Fin zero    = ⊥
Fin (suc k) = Maybe (Fin k)

_<_ : ∀ {k} → Fin k → Fin k → Set
_<_ {suc k} fz     fz     = ⊥
_<_ {suc k} fz     (fs y) = ⊤ {lzero}
_<_ {suc k} (fs x) fz     = ⊥
_<_ {suc k} (fs x) (fs y) = x < y

-- strictly monotone maps, composition definitionally associative
infix 4 _↪_
_↪_ : ℕ → ℕ → Set
j ↪ k = Σ (Fin j → Fin k) λ f → (x y : Fin j) → x < y → fst-lt f x y
  where
  fst-lt : (Fin j → Fin k) → Fin j → Fin j → Set
  fst-lt f x y = f x < f y

-- H i j : the j-dimensional faces of the i-simplex
H : ℕ → ℕ → Set
H i j = suc j ↪ suc i

infixr 19 _·_
_·_ : ∀ {i j k} → H i j → H j k → H i k
f · g = (λ x → fst f (fst g x)) ,
        (λ x y h → snd f (fst g x) (fst g y) (snd g x y h))

-- strict equality on fibrant types, valued in SSet
infix 4 _≡ˢ_
data _≡ˢ_ {a} {A : Set a} (x : A) : A → SSet a where
  reflˢ : x ≡ˢ x

·-assoc : ∀ {i j k l} (f : H i j) (g : H j k) (h : H k l) →
          (f · g) · h ≡ˢ f · (g · h)
·-assoc f g h = reflˢ

symˢ : ∀ {a} {A : Set a} {x y : A} → x ≡ˢ y → y ≡ˢ x
symˢ reflˢ = reflˢ

trˢ : ∀ {a b} {A : Set a} (B : A → Set b) {x y : A} → x ≡ˢ y → B x → B y
trˢ B reflˢ u = u

-- uniqueness of strict identity proofs, in the form used below
trˢ-uip : ∀ {a b} {A : Set a} (B : A → Set b) {x : A} (p : x ≡ˢ x) (u : B x) →
          trˢ B p u ≡ˢ u
trˢ-uip B reflˢ u = reflˢ

Σ-≡ˢ : ∀ {a b} {A : Set a} {B : A → Set b} {x y : A} {u : B x} {v : B y}
       (p : x ≡ˢ y) → trˢ B p u ≡ˢ v → _≡ˢ_ {A = Σ A B} (x , u) (y , v)
Σ-≡ˢ reflˢ reflˢ = reflˢ

Funextˢ : SSet₁
Funextˢ = {A : Set} {B : A → Set} {f g : (x : A) → B x} →
          ((x : A) → f x ≡ˢ g x) → f ≡ˢ g

module Tower (funextˢ : Funextˢ) where

  Spec  : ℕ → Set₁
  M     : (r : ℕ) → Spec r → ℕ → Set
  res   : (r : ℕ) (F : Spec r) {i j : ℕ} → M r F i → H i j → M r F j
  assoc : (r : ℕ) (F : Spec r) {i j k : ℕ} (m : M r F i) (f : H i j) (g : H j k) →
          res r F (res r F m f) g ≡ˢ res r F m (f · g)

  Spec zero    = ⊤
  Spec (suc r) = Σ (Spec r) λ F → M r F r → Set

  M zero    _       i = ⊤
  M (suc r) (F , A) i = Σ (M r F i) λ m → (f : H i r) → A (res r F m f)

  res zero    _       _       _ = tt
  res (suc r) (F , A) (m , c) f =
    res r F m f , λ g → trˢ A (symˢ (assoc r F m f g)) (c (f · g))

  -- transport in a family of functions, pointwise
  private
    trˢ-Π : ∀ {X : Set} {K : Set} (P : X → K → Set) {x y : X} (p : x ≡ˢ y)
            (c : (h : K) → P x h) (h : K) →
            trˢ (λ x′ → (h : K) → P x′ h) p c h ≡ˢ trˢ (λ x′ → P x′ h) p (c h)
    trˢ-Π P reflˢ c h = reflˢ

    transˢ : ∀ {a} {A : Set a} {x y z : A} → x ≡ˢ y → y ≡ˢ z → x ≡ˢ z
    transˢ reflˢ q = q

    -- the coherence that a path equality would have to provide and that
    -- the strict equality provides for free: any two composites of
    -- transports along strict equalities with the same endpoints agree
    coh : ∀ {X Y : Set} (A : Y → Set) (ρ : X → Y) {x y : X} (p : x ≡ˢ y)
          {a b : Y} (q₁ : ρ x ≡ˢ b) (q₂ : b ≡ˢ a) (q₃ : ρ y ≡ˢ a) (u : A a) →
          trˢ (λ x′ → A (ρ x′)) p (trˢ A (symˢ q₁) (trˢ A (symˢ q₂) u))
          ≡ˢ trˢ A (symˢ q₃) u
    coh A ρ reflˢ q₁ reflˢ reflˢ u = trˢ-uip A (symˢ q₁) u

  assoc zero    _       _       _ _ = reflˢ
  assoc (suc r) (F , A) {k = k} (m , c) f g =
    Σ-≡ˢ (assoc r F m f g) (funextˢ pt)
    where
    pt : (h : H k r) →
         trˢ (λ m′ → (h : H k r) → A (res r F m′ h)) (assoc r F m f g)
             (λ h → trˢ A (symˢ (assoc r F (res r F m f) g h))
                      (trˢ A (symˢ (assoc r F m f (g · h))) (c (f · (g · h))))) h
         ≡ˢ trˢ A (symˢ (assoc r F m (f · g) h)) (c ((f · g) · h))
    pt h = transˢ (trˢ-Π (λ m′ h → A (res r F m′ h)) (assoc r F m f g) _ h)
                  (coh A (λ m′ → res r F m′ h) (assoc r F m f g)
                       (assoc r F (res r F m f) g h) (assoc r F m f (g · h))
                       (assoc r F m (f · g) h) (c (f · (g · h))))

  ----------------------------------------------------------------------
  -- The first unfoldings, by computation.
  ----------------------------------------------------------------------
  data _≡_ {a} {A : Set a} (x : A) : A → Set a where
    refl : x ≡ x

  one two three : ℕ
  one   = suc zero
  two   = suc one
  three = suc two

  -- the defining equation of the tower, at a variable r
  step : (r : ℕ) → Spec (suc r) ≡ Σ (Spec r) (λ F → M r F r → Set)
  step r = refl

  module _ (V : Set) (E : M one (tt , λ _ → V) one → Set) where
    S₁ : Spec one
    S₁ = tt , λ _ → V

    S₂ : Spec two
    S₂ = S₁ , E

    -- M 1: the two endpoints
    M1 : M one S₁ one ≡ Σ ⊤ (λ _ → (v : H one zero) → V)
    M1 = refl

    -- M 2: three vertices and, over the endpoints of each of the three
    -- edges, an element of E
    M2 : M two S₂ two ≡
         Σ (Σ ⊤ (λ _ → (v : H two zero) → V))
           (λ b → (e : H two one) → E (tt , λ v → snd b (e · v)))
    M2 = refl
