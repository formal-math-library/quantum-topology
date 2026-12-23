/-
Tests for tensor categories in locally presentable linear categories.
-/
import Canon.PrTensor.TensorCategory
import Canon.PrTensor.Basic.Sanity
import Canon.Lemmas.PrTensor.Tensor
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.TensorCat.TensorCategory

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section Link

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The named notion is the one on which the Morita theories of this folder are built,
`PrTensor.IsPrTensor`. That one states the linearity of the tensor product by the classes
`MonoidalPreadditive` and `MonoidalLinear` and its cocontinuity for the functors
`tensorLeft x` and `tensorRight x`. -/
theorem isTensorCategory_iff_isPrTensor : IsTensorCategory k A ↔ IsPrTensor k A := by
  constructor
  · rintro ⟨hA, hl, hr⟩
    have hl : ∀ x : A, IsCocontinuousLinear k (tensorLeft x) := hl
    have hr : ∀ y : A, IsCocontinuousLinear k (tensorRight y) := hr
    have hmp : MonoidalPreadditive A :=
      { whiskerLeft_zero := fun {x y z} => have := (hl x).1; (tensorLeft x).map_zero y z
        zero_whiskerRight := fun {x y z} => have := (hr x).1; (tensorRight x).map_zero y z
        whiskerLeft_add := fun {x y z} f g => have := (hl x).1; (tensorLeft x).map_add
        add_whiskerRight := fun {x y z} f g => have := (hr x).1; (tensorRight x).map_add }
    exact
      { locallyPresentable := hA
        monoidalPreadditiveB := hmp
        monoidalLinear :=
          { whiskerLeft_smul := fun x {y z} a f =>
              have := (hl x).1
              have := (hl x).2.1
              (tensorLeft x).map_smul a f
            smul_whiskerRight := fun a {x y} f z =>
              have := (hr z).1
              have := (hr z).2.1
              (tensorRight z).map_smul a f }
        preservesColimits_tensorLeft := fun x => (hl x).2.2
        preservesColimits_tensorRight := fun y => (hr y).2.2 }
  · exact fun h => ⟨h.locallyPresentable, h.isCocontinuousBilinear_curriedTensor⟩

end Link

section Vect

variable (k : Type u) [Field k]

/-- Vector spaces over a field with the usual tensor product form a tensor category. -/
theorem moduleCat_isTensorCategory : IsTensorCategory k (ModuleCat.{u} k) :=
  (isTensorCategory_iff_isPrTensor k _).2 (moduleCat_isPrTensor k)

/-- The example of the source: rational vector spaces with the tensor product over `ℚ`. -/
theorem moduleCat_rat_isTensorCategory : IsTensorCategory ℚ (ModuleCat.{0} ℚ) :=
  moduleCat_isTensorCategory ℚ

/-- A tensor category need not be rigid: the tensor category of vector spaces contains the
space of finitely supported sequences, which has neither a right dual nor a left dual. -/
theorem moduleCat_isTensorCategory_and_isEmpty_hasDual_finsupp :
    IsTensorCategory k (ModuleCat.{u} k) ∧
      IsEmpty (HasRightDual (ModuleCat.of k (ℕ →₀ k))) ∧
      IsEmpty (HasLeftDual (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨moduleCat_isTensorCategory k, isEmpty_hasRightDual_moduleCat_finsupp k,
    isEmpty_hasLeftDual_moduleCat_finsupp k⟩

/-- Finite-dimensional vector spaces, a rigid monoidal linear category, are not a tensor
category in this sense: the category is not locally presentable. -/
theorem not_isTensorCategory_fgModuleCat : ¬ IsTensorCategory k (FGModuleCat.{u} k) :=
  fun h => not_isPrTensor_fgModuleCat k ((isTensorCategory_iff_isPrTensor k _).1 h)

/-- Vector spaces with an idempotent endomorphism, with the tensor product of
representations of the monoid `WithZero Unit`, form a tensor category. It has a compact
projective object without duals. -/
theorem action_withZero_unit_isTensorCategory :
    IsTensorCategory k (Action (ModuleCat.{u} k) (WithZero Unit)) :=
  (isTensorCategory_iff_isPrTensor k _).2 (action_withZero_unit_isPrTensor k)

/-- A tensor category whose product is not symmetric: the functors from the unbounded
monotone maps `ℕ → ℕ` to vector spaces, with Day convolution. -/
theorem monotoneDay_isTensorCategory : IsTensorCategory k (PrTensorLemmas.MonotoneDay k) :=
  (isTensorCategory_iff_isPrTensor k _).2 (monotoneDay_isPrTensor_and_hasRightDual k).1

end Vect

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Modules over a commutative `k`-algebra, with the tensor product over the algebra, form a
tensor category over `k`. -/
theorem moduleCat_isTensorCategory_of_algebra : IsTensorCategory k (ModuleCat.{u} R) :=
  (isTensorCategory_iff_isPrTensor k _).2 (moduleCat_isPrTensor_of_algebra k R)

end CommAlgebra

section General

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The definition in the form of the source. Given a Deligne–Kelly product `T : A × A → P` of
a locally presentable linear monoidal category `A` with itself, `A` is a tensor category
exactly when its tensor product is, up to isomorphism, the composite of `T` with a
cocontinuous linear functor `P ⥤ A`, a 1-morphism of locally presentable categories out of
the product. -/
theorem isTensorCategory_iff_of_isDeligneKellyProduct [IsLocallyPresentable.{u} A]
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] (T : A ⥤ A ⥤ P)
    (hT : IsDeligneKellyProduct k T) :
    IsTensorCategory k A ↔ ∃ G : P ⥤ A, IsCocontinuousLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight A P A).obj G ≅ curriedTensor A) :=
  (isTensorCategory_iff_isPrTensor k A).trans (isPrTensor_iff_of_isDeligneKellyProduct k A T hT)

/-- In a tensor category the tensor product is additive and `k`-linear in the second
variable. -/
theorem whiskerLeft_smul_add_of_isTensorCategory (h : IsTensorCategory k A) (x : A) {y z : A}
    (a : k) (f g : y ⟶ z) : x ◁ (a • f + g) = a • x ◁ f + x ◁ g :=
  have : IsPrTensor k A := (isTensorCategory_iff_isPrTensor k A).1 h
  whiskerLeft_smul_add k A x a f g

/-- In a tensor category the tensor product is additive and `k`-linear in the first
variable. -/
theorem smul_add_whiskerRight_of_isTensorCategory (h : IsTensorCategory k A) (x : A) {y z : A}
    (a : k) (f g : y ⟶ z) : (a • f + g) ▷ x = a • f ▷ x + g ▷ x :=
  have : IsPrTensor k A := (isTensorCategory_iff_isPrTensor k A).1 h
  smul_add_whiskerRight k A x a f g

/-- In a tensor category the tensor product with a fixed object on the left sends a
coproduct of any small family to a coproduct. -/
theorem nonempty_isColimit_tensorLeft_mapCocone_of_isTensorCategory (h : IsTensorCategory k A)
    (x : A) {ι : Type u} {S : ι → A} (c : Cofan S) (hc : IsColimit c) :
    Nonempty (IsColimit ((tensorLeft x).mapCocone c)) :=
  have : IsPrTensor k A := (isTensorCategory_iff_isPrTensor k A).1 h
  nonempty_isColimit_tensorLeft_mapCocone k A x c hc

/-- In a tensor category the tensor product with a fixed object on the right sends a
coproduct of any small family to a coproduct. -/
theorem nonempty_isColimit_tensorRight_mapCocone_of_isTensorCategory (h : IsTensorCategory k A)
    (x : A) {ι : Type u} {S : ι → A} (c : Cofan S) (hc : IsColimit c) :
    Nonempty (IsColimit ((tensorRight x).mapCocone c)) :=
  have : IsPrTensor k A := (isTensorCategory_iff_isPrTensor k A).1 h
  nonempty_isColimit_tensorRight_mapCocone k A x c hc

/-- A cartesian monoidal structure on a linear category with a nonzero object, such as the
direct sum of vector spaces taken as monoidal product, never gives a tensor category: the
product with a nonzero object does not send zero maps to zero maps. -/
theorem not_isTensorCategory_of_cartesianMonoidalCategory (B : Type (u + 1)) [Category.{u} B]
    [Preadditive B] [Linear k B] [CartesianMonoidalCategory B] (x : B) (hx : ¬ IsZero x) :
    ¬ IsTensorCategory k B :=
  fun h => not_isPrTensor_of_cartesianMonoidalCategory k B x hx
    ((isTensorCategory_iff_isPrTensor k B).1 h)

end General

section OlderForm

variable (k : Type u) [Field k] (A : CategoryTheory.Pr.{u, u, u + 1} k) [MonoidalCategory A]

/-- For an object of the bicategory `CategoryTheory.Pr k` with a monoidal structure, the
condition `CategoryTheory.Pr.IsTensorCategory` of that development, that the tensor product
is cocontinuous and linear in each variable, is the notion of this file. -/
theorem pr_isTensorCategory_iff_isTensorCategory :
    CategoryTheory.Pr.IsTensorCategory k A ↔ IsTensorCategory k A := by
  constructor
  · intro h'
    have h := h'.isBilinearCocontinuous_tensor
    have hl : ∀ x : A, ∃ _ : (tensorLeft x).Additive,
        (tensorLeft x).Linear k ∧ PreservesColimitsOfSize.{u, u} (tensorLeft x) := h.1
    have hr : ∀ y : A, ∃ _ : (tensorRight y).Additive,
        (tensorRight y).Linear k ∧ PreservesColimitsOfSize.{u, u} (tensorRight y) := h.2
    exact ⟨inferInstance, fun x => let ⟨h1, h2, h3⟩ := hl x; ⟨h1, h2, h3⟩,
      fun y => let ⟨h1, h2, h3⟩ := hr y; ⟨h1, h2, h3⟩⟩
  · rintro ⟨-, hl, hr⟩
    have hl : ∀ x : A, IsCocontinuousLinear k (tensorLeft x) := hl
    have hr : ∀ y : A, IsCocontinuousLinear k (tensorRight y) := hr
    exact ⟨⟨fun x => let ⟨h1, h2, h3⟩ := hl x; ⟨h1, h2, h3⟩,
      fun y => let ⟨h1, h2, h3⟩ := hr y; ⟨h1, h2, h3⟩⟩⟩

end OlderForm

section Namesakes

variable (k : Type u) [Field k]

/-- The tensor categories of this file are not those of Etingof, Gelaki, Nikshych and Ostrik,
`TensorCat.IsTensor`, which are locally finite and rigid: the vector spaces of arbitrary
dimension form a tensor category here and not there, because the space of finitely supported
sequences has no dual. -/
theorem moduleCat_isTensorCategory_and_not_isTensor :
    IsTensorCategory k (ModuleCat.{u} k) ∧ ¬ TensorCat.IsTensor k (ModuleCat.{u} k) :=
  ⟨moduleCat_isTensorCategory k, fun h => by
    obtain ⟨r⟩ := h.rigid
    exact (isEmpty_hasRightDual_moduleCat_finsupp k).false inferInstance⟩

/-- Conversely, the finite-dimensional vector spaces form a tensor category in the sense of
`TensorCat.IsTensor` and not in the sense of this file: the category is not locally
presentable. -/
theorem fgModuleCat_isTensor_and_not_isTensorCategory :
    TensorCat.IsTensor k (FGModuleCat.{u} k) ∧ ¬ IsTensorCategory k (FGModuleCat.{u} k) :=
  ⟨inferInstance, not_isTensorCategory_fgModuleCat k⟩

/-- The same example separates the notion of this file from `TensorCat.IsTensorCategory`, the
multitensor categories whose unit object has the scalars as endomorphisms. -/
theorem moduleCat_isTensorCategory_and_not_tensorCat_isTensorCategory :
    IsTensorCategory k (ModuleCat.{u} k) ∧
      ¬ TensorCat.IsTensorCategory k (ModuleCat.{u} k) :=
  ⟨moduleCat_isTensorCategory k, fun h => by
    obtain ⟨r⟩ := h.1.rigid
    exact (isEmpty_hasRightDual_moduleCat_finsupp k).false inferInstance⟩

/-- It also separates it from `CategoryTheory.IsTensorCategory`, in which every object has a
right dual. -/
theorem moduleCat_isTensorCategory_and_not_categoryTheory_isTensorCategory :
    IsTensorCategory k (ModuleCat.{u} k) ∧
      ¬ CategoryTheory.IsTensorCategory k (ModuleCat.{u} k) :=
  ⟨moduleCat_isTensorCategory k, fun h =>
    (isEmpty_hasRightDual_moduleCat_finsupp k).false
      (h.nonempty_hasRightDual (ModuleCat.of k (ℕ →₀ k))).some⟩

end Namesakes

end PrTensor
