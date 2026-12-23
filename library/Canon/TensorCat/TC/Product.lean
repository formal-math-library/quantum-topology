/-
The Deligne tensor product of finite tensor categories and of finite bimodule categories,
as relations: the monoidal product of objects and of 1-morphisms of the 3-category of
finite tensor categories.
-/
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.TC.Vect
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal product of finite tensor categories and of finite bimodule categories

The monoidal product of the 3-category of finite tensor categories is the Deligne tensor
product. No construction of it is chosen here. Instead:

* `TensorCat.FinTensorCat.Product C D E` is a presentation of the finite tensor category
  `E` as a Deligne tensor product of `C` and `D`: a monoidal functor `C × D ⥤ E` that is
  universal among functors right exact and linear in each variable.
* `TensorCat.FinBimodCat.ExternalProduct M N TA TB P` is a presentation of the bimodule
  category `P` as the product of the bimodule categories `M` and `N`: a universal functor
  `M × N → P` that carries the componentwise actions on `M × N` to the actions on `P` of
  the products presented by `TA` and `TB`.
* `TensorCat.FinTensorCat.Product.IsAssociative`, `TensorCat.FinTensorCat.Product.IsRightUnit`
  and `TensorCat.FinTensorCat.Product.IsLeftUnit` say that presentations of one category as
  `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃`, or of `C` as `C ⊠ Vect` or as `Vect ⊠ C`,
  are the ones given by the associativity and unit constraints of the product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- A presentation of the finite tensor category `E` as a Deligne tensor product of the
finite tensor categories `C` and `D`: a functor `C × D ⥤ E`, `(c, d) ↦ c ⊠ d`, that is
universal among the functors out of `C × D` that are right exact and linear in each
variable, together with a monoidal structure on it for the componentwise tensor product of
`C × D`, so that `(c ⊠ d) ⊗ (c' ⊠ d') ≅ (c ⊗ c') ⊠ (d ⊗ d')` coherently. Two presentations differ by
a right exact linear monoidal equivalence
(`TensorCat.FinTensorCat.Product.exists_monoidalEquivalence`), and the tensor product of `E` is the
functor `(T_C ⊠ T_D) ∘ (23)` from which EGNO 4.6.1 constructs it
(`TensorCat.FinTensorCat.Product.exists_tensorIso`).

See more: dsps-dualizable-tensor-categories p.42
See more: egno-tensor-categories p.90 -/
structure FinTensorCat.Product (C D E : FinTensorCat.{w, v, u} k) where
  /-- The functor `(c, d) ↦ c ⊠ d`. -/
  functor : C.carrier × D.carrier ⥤ E.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is a universal right exact bilinear functor. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k (Functor.curry.obj functor)

namespace FinTensorCat.Product

open Functor.LaxMonoidal Functor.OplaxMonoidal

instance instMonoidal {C D E : FinTensorCat.{w, v, u} k} (T : Product C D E) :
    T.functor.Monoidal :=
  T.monoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k}

/-- Two presentations of the same finite tensor category `W`, one as `C₁ ⊠ (C₂ ⊠ C₃)` and
one as `(C₁ ⊠ C₂) ⊠ C₃`, are identified by the associativity constraint of the Deligne
tensor product: there are isomorphisms `c₁ ⊠ (c₂ ⊠ c₃) ≅ (c₁ ⊠ c₂) ⊠ c₃` in `W`, natural
in the three variables and compatible with the monoidal structures of the four functors. -/
def IsAssociative (T₁₂ : Product C₁ C₂ E₁₂) (T₂₃ : Product C₂ C₃ E₂₃)
    (T : Product C₁ E₂₃ W) (T' : Product E₁₂ C₃ W) : Prop :=
  ∃ φ : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (c₃ : C₃.carrier),
      T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
        T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃),
    (∀ {c₁ c₁' : C₁.carrier} {c₂ c₂' : C₂.carrier} {c₃ c₃' : C₃.carrier}
        (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (f₃ : c₃ ⟶ c₃'),
        T.functor.map (Prod.mkHom f₁ (T₂₃.functor.map (Prod.mkHom f₂ f₃))) ≫
            (φ c₁' c₂' c₃').hom =
          (φ c₁ c₂ c₃).hom ≫
            T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom f₁ f₂)) f₃)) ∧
    (∀ (c₁ c₁' : C₁.carrier) (c₂ c₂' : C₂.carrier) (c₃ c₃' : C₃.carrier),
        μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
            T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
              (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
          ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
            μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
              T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))) ∧
    ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
        (φ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom =
      ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier)))

/-- A presentation of a finite tensor category `C` as the product `C ⊠ Vect` is the one
given by the right unit constraint of the Deligne tensor product: there are isomorphisms
`c ⊠ k ≅ c`, natural in `c` and compatible with the monoidal structure of the presenting
functor, `k` being the unit object of the category of finite-dimensional vector spaces. -/
def IsRightUnit {C : FinTensorCat.{w, w, w + 1} k} (T : Product C (FinTensorCat.vect k) C) :
    Prop :=
  ∃ ψ : ∀ c : C.carrier, T.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier) ≅ c,
    (∀ {c c' : C.carrier} (f : c ⟶ c'),
        T.functor.map (Prod.mkHom f (𝟙 (𝟙_ (FinTensorCat.vect k).carrier))) ≫ (ψ c').hom =
          (ψ c).hom ≫ f) ∧
    (∀ c c' : C.carrier,
        μ T.functor (c, 𝟙_ (FinTensorCat.vect k).carrier)
              (c', 𝟙_ (FinTensorCat.vect k).carrier) ≫
            T.functor.map (Prod.mkHom (𝟙 (c ⊗ c'))
              (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).hom) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)

/-- A presentation of a finite tensor category `C` as the product `Vect ⊠ C` is the one
given by the left unit constraint of the Deligne tensor product: there are isomorphisms
`k ⊠ c ≅ c`, natural in `c` and compatible with the monoidal structure of the presenting
functor, `k` being the unit object of the category of finite-dimensional vector spaces. -/
def IsLeftUnit {C : FinTensorCat.{w, w, w + 1} k} (T : Product (FinTensorCat.vect k) C C) :
    Prop :=
  ∃ ψ : ∀ c : C.carrier, T.functor.obj (𝟙_ (FinTensorCat.vect k).carrier, c) ≅ c,
    (∀ {c c' : C.carrier} (f : c ⟶ c'),
        T.functor.map (Prod.mkHom (𝟙 (𝟙_ (FinTensorCat.vect k).carrier)) f) ≫ (ψ c').hom =
          (ψ c).hom ≫ f) ∧
    (∀ c c' : C.carrier,
        μ T.functor (𝟙_ (FinTensorCat.vect k).carrier, c)
              (𝟙_ (FinTensorCat.vect k).carrier, c') ≫
            T.functor.map (Prod.mkHom (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).hom
              (𝟙 (c ⊗ c'))) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)

end FinTensorCat.Product

section ExternalProduct

open Functor.OplaxMonoidal

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}

/-- A presentation of the finite bimodule category `P` as the Deligne tensor product of the
finite bimodule categories `M`, from `A₁` to `B₁`, and `N`, from `A₂` to `B₂`, where the
tensor categories `A` and `B` acting on `P` are presented as `A₁ ⊠ A₂` and `B₁ ⊠ B₂` by
`TA` and `TB`. It consists of
* a functor of two variables `(m, n) ↦ m ⊠ n` from `M × N` to `P` that is universal among
  the functors right exact and linear in each variable;
* isomorphisms `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)` and
  `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)`, natural in all variables, compatible
  with the associators and unitors of the actions through the monoidal structures of `TA`
  and `TB`, and with the middle associators of `M`, `N` and `P`.

This is the monoidal product of 1-morphisms of the 3-category of finite tensor categories.

Convention: the functor of two variables is given in curried form `M ⥤ N ⥤ P`.

See more: dsps-dualizable-tensor-categories p.42
See more: dsps-dualizable-tensor-categories p.67 -/
structure FinBimodCat.ExternalProduct (M : FinBimodCat k A₁ B₁) (N : FinBimodCat k A₂ B₂)
    (TA : FinTensorCat.Product A₁ A₂ A) (TB : FinTensorCat.Product B₁ B₂ B)
    (P : FinBimodCat k A B) where
  /-- The functor `(m, n) ↦ m ⊠ n`. -/
  functor : M.carrier ⥤ N.carrier ⥤ P.carrier
  /-- The functor is a universal right exact bilinear functor. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k functor
  /-- The isomorphism `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)`. -/
  leftIso (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (functor.obj (a₁ ⊙ₗ m)).obj (a₂ ⊙ₗ n) ≅ TA.functor.obj (a₁, a₂) ⊙ₗ (functor.obj m).obj n
  /-- The isomorphism `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)`. -/
  rightIso (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (functor.obj (m ⊙ᵣ b₁)).obj (n ⊙ᵣ b₂) ≅ (functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)
  leftIso_naturality {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} {m m' : M.carrier}
      {n n' : N.carrier} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n') :
    (functor.map (f₁ ⊙ₗₘ g)).app (a₂ ⊙ₗ n) ≫ (functor.obj (a₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) ≫
        (leftIso a₁' a₂' m' n').hom =
      (leftIso a₁ a₂ m n).hom ≫
        (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ ((functor.map g).app n ≫ (functor.obj m').map h))
  rightIso_naturality {m m' : M.carrier} {n n' : N.carrier} {b₁ b₁' : B₁.carrier}
      {b₂ b₂' : B₂.carrier} (g : m ⟶ m') (h : n ⟶ n') (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    (functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ b₂) ≫ (functor.obj (m' ⊙ᵣ b₁')).map (h ⊙ᵣₘ f₂) ≫
        (rightIso m' n' b₁' b₂').hom =
      (rightIso m n b₁ b₂).hom ≫
        (((functor.map g).app n ≫ (functor.obj m').map h) ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂))
  leftIso_associativity (a₁ a₁' : A₁.carrier) (a₂ a₂' : A₂.carrier) (m : M.carrier)
      (n : N.carrier) :
    (functor.map (αₗ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
        (functor.obj (a₁ ⊙ₗ a₁' ⊙ₗ m)).map (αₗ a₂ a₂' n).hom ≫
          (leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (leftIso a₁' a₂' m n).hom) =
      (leftIso (a₁ ⊗ a₁') (a₂ ⊗ a₂') m n).hom ≫
        (δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (functor.obj m).obj n) ≫
          (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) ((functor.obj m).obj n)).hom
  leftIso_unitality (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom ≫
        (η TA.functor ⊵ₗ (functor.obj m).obj n) ≫ (λₗ ((functor.obj m).obj n)).hom =
      (functor.map (λₗ m).hom).app (𝟙_ A₂.carrier ⊙ₗ n) ≫ (functor.obj m).map (λₗ n).hom
  rightIso_associativity (m : M.carrier) (n : N.carrier) (b₁ b₁' : B₁.carrier)
      (b₂ b₂' : B₂.carrier) :
    (functor.map (αᵣ m b₁ b₁').hom).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
        (functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).map (αᵣ n b₂ b₂').hom ≫
          (rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').hom ≫
            ((rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂')) =
      (rightIso m n (b₁ ⊗ b₁') (b₂ ⊗ b₂')).hom ≫
        ((functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂')) ≫
          (αᵣ ((functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))).hom
  rightIso_unitality (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom ≫
        ((functor.obj m).obj n ⊴ᵣ η TB.functor) ≫ (ρᵣ ((functor.obj m).obj n)).hom =
      (functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ B₂.carrier) ≫ (functor.obj m).map (ρᵣ n).hom
  middle (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier)
      (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (functor.map (BimoduleCategory.middleAssocIso a₁ m b₁).hom).app ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
        (functor.obj (a₁ ⊙ₗ m ⊙ᵣ b₁)).map (BimoduleCategory.middleAssocIso a₂ n b₂).hom ≫
          (leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (rightIso m n b₁ b₂).hom) =
      (rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) b₁ b₂).hom ≫
        ((leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) ≫
          (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂))).hom

end ExternalProduct

end TensorCat
