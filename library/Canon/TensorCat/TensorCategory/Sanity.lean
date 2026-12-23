/-
Tests for tensor categories.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.MultitensorCategory.Sanity
import Canon.TensorCat.TensorCategory

/-!
# Tests for tensor categories

* The notion is the class `TensorCat.IsTensor` (`iff_isTensor`): an isomorphism of algebras
  between the endomorphisms of the unit object and the field exists exactly when the structure
  map is a bijection, and exactly when these endomorphisms form a space of dimension one
  (`iff_finrank_end_unit`). For a linear abelian monoidal category with a bilinear tensor
  product it is also the class `CategoryTheory.IsTensorCategory` of the library of
  definitions (`iff_categoryTheory_isTensorCategory`).
* Examples: finite-dimensional vector spaces; the finite-dimensional representations of a
  group, among them, in characteristic two, those of the group of order two, which are not
  semisimple; the graded vector spaces `Vec_G^ω` of a group `G` with a 3-cocycle `ω`.
* Non-examples and values: the finite-dimensional vector spaces over a finite extension `K` of
  `k` are a multitensor category over `k`, and a tensor category exactly when `K = k`, so the
  complex vector spaces are not a tensor category over the real numbers; pairs of vector
  spaces are a multitensor category whose unit object has the endomorphisms `k × k`; the
  representations of the monoid `{0, 1}` satisfy every clause but rigidity.
* Properties: the unit object is not zero; every object has a right and a left dual; the
  tensor product is bilinear and exact in each variable; over an algebraically closed field,
  the case of the source, a multitensor category with simple unit object is a tensor category.
-/

namespace TensorCat

namespace TensorCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Link

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. Being a tensor category is the class `TensorCat.IsTensor`: the algebra of
endomorphisms of the unit object is isomorphic to the field exactly when its structure map
`k → End (𝟙_ C)`, `a ↦ a • 𝟙`, is a bijection. -/
theorem iff_isTensor : IsTensorCategory k C ↔ IsTensor k C := by
  constructor
  · rintro ⟨h, ⟨e⟩⟩
    refine { h with unit_end := ?_ }
    have : ⇑(algebraMap k (End (𝟙_ C))) = ⇑e.symm := by
      ext a
      rw [← e.symm.commutes a]
      rfl
    rw [this]
    exact e.symm.bijective
  · intro h
    exact ⟨h.toIsMultitensor,
      ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) h.unit_end).symm⟩⟩

/-- Property. A multitensor category is a tensor category exactly when the endomorphisms of
its unit object form a vector space of dimension one. -/
theorem iff_finrank_end_unit :
    IsTensorCategory k C ↔ IsMultitensor k C ∧ Module.finrank k (End (𝟙_ C)) = 1 := by
  constructor
  · rintro ⟨h, ⟨e⟩⟩
    exact ⟨h, by rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]⟩
  · rintro ⟨h, h1⟩
    refine (iff_isTensor k).2 { h with unit_end := ?_ }
    have hf : Module.Finite k (End (𝟙_ C)) := h.finite_hom (𝟙_ C) (𝟙_ C)
    have : Nontrivial (End (𝟙_ C)) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    have hinj : Function.Injective (Algebra.linearMap k (End (𝟙_ C))) :=
      (algebraMap k (End (𝟙_ C))).injective
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h1, Module.finrank_self])).1 hinj⟩

variable {k}

/-- Property. The unit object of a tensor category is not a zero object; so the category with
a single object and a single morphism is not a tensor category. -/
theorem not_isZero_unit (h : IsTensorCategory k C) : ¬ IsZero (𝟙_ C) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  intro hz
  have h1 : e (𝟙 (𝟙_ C)) = 1 := map_one e
  rw [hz.eq_of_src (𝟙 (𝟙_ C)) 0] at h1
  exact zero_ne_one ((map_zero e).symm.trans h1)

end Link

section Namesake

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Link. For a linear abelian monoidal category whose tensor product is bilinear, the notion
is the class `CategoryTheory.IsTensorCategory` of the library of definitions. The first asks
that the endomorphisms of the unit object be isomorphic to `k` as an algebra; the second that
`c ↦ c • 𝟙` be a bijection from `k` onto them. -/
theorem iff_categoryTheory_isTensorCategory :
    IsTensorCategory k C ↔ CategoryTheory.IsTensorCategory k C := by
  rw [iff_isTensor]
  have hmap : (fun c : k => c • 𝟙 (𝟙_ C)) = algebraMap k (End (𝟙_ C)) := by
    funext c
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro h
    exact
      { (MultitensorCategorySanity.iff_categoryTheory_isMultitensorCategory k C).1
          ((MultitensorCategorySanity.iff_isMultitensor k).2 h.toIsMultitensor) with
        bijective_smul_id_tensorUnit := hmap ▸ h.unit_end }
  · intro h
    exact
      { (MultitensorCategorySanity.iff_isMultitensor k).1
          ((MultitensorCategorySanity.iff_categoryTheory_isMultitensorCategory k C).2
            h.toIsMultitensorCategory) with
        unit_end := hmap ▸ h.bijective_smul_id_tensorUnit }

end Namesake

section General

variable {k : Type u} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a tensor category every object has a right dual and a left dual. -/
theorem exists_rightDual_and_leftDual (h : IsTensorCategory k C) (X : C) :
    (∃ Y : C, Nonempty (ExactPairing X Y)) ∧ ∃ Y : C, Nonempty (ExactPairing Y X) :=
  haveI := h.1
  ⟨BasicSanity.exists_rightDual (k := k) X, BasicSanity.exists_leftDual (k := k) X⟩

/-- Property. In a tensor category the tensor product of morphisms is bilinear. -/
theorem tensorHom_bilinear (h : IsTensorCategory k C) {W X Y Z : C} (a : k) (f f' : W ⟶ X)
    (g g' : Y ⟶ Z) :
    (a • f + f') ⊗ₘ g = a • (f ⊗ₘ g) + f' ⊗ₘ g ∧
      f ⊗ₘ (a • g + g') = a • (f ⊗ₘ g) + f ⊗ₘ g' :=
  haveI := h.1
  BasicSanity.tensorHom_bilinear a f f' g g'

/-- Property. In a tensor category the tensor product is exact in each variable: tensoring
with an object on either side preserves finite limits and finite colimits. -/
theorem tensor_biexact (h : IsTensorCategory k C) (X : C) :
    (PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)) ∧
      PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X) :=
  haveI := h.1
  BasicSanity.tensor_biexact (k := k) X

/-- Property. Over an algebraically closed field, a multitensor category whose unit object is
simple is a tensor category. -/
theorem of_simple_unit [IsAlgClosed k] (h : IsMultitensor k C) [Simple (𝟙_ C)] :
    IsTensorCategory k C :=
  (iff_isTensor k).2 BasicSanity.isTensor_of_simple_unit

end General

section Examples

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces over a field is a tensor
category. -/
theorem fgModuleCat : IsTensorCategory k (FGModuleCat.{u} k) :=
  (iff_isTensor k).2 BasicSanity.isTensor_fgModuleCat

/-- Example. The finite-dimensional representations of a group over a field form a tensor
category. -/
theorem fdRep (G : Type v) [Group G] : IsTensorCategory k (FDRep k G) :=
  (iff_isTensor k).2 (BasicSanity.isTensor_fdRep k G)

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two are a tensor category that is not semisimple: semisimplicity is not part
of the notion. -/
theorem fdRep_cyclicTwo [CharP k 2] :
    IsTensorCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨fdRep k _, BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

/-- Example. For every group `G` and every 3-cocycle `ω` on `G` with values in `kˣ`, the
category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associator twisted by
`ω` is a tensor category. -/
theorem vecG {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsTensorCategory k (VecG k ω) :=
  (iff_isTensor k).2 (BasicSanity.isTensor_vecG k ω)

/-- Value. The finite-dimensional vector spaces over a finite extension `K` of `k` are a
multitensor category over `k`, and they are a tensor category over `k` exactly when `K = k`:
the endomorphisms of the unit object are `K`. -/
theorem fgModuleCat_iff (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] :
    IsMultitensor k (FGModuleCat.{u} K) ∧
      (IsTensorCategory k (FGModuleCat.{u} K) ↔ Function.Bijective (algebraMap k K)) :=
  ⟨BasicSanity.isMultitensor_fgModuleCat_of_finite k K,
    (iff_isTensor k).trans (BasicSanity.isTensor_fgModuleCat_iff k K)⟩

/-- Non-example. The finite-dimensional complex vector spaces are a multitensor category over
the real numbers but not a tensor category over them: the endomorphisms of the unit object
are the complex numbers. -/
theorem not_real_complex :
    IsMultitensor ℝ (FGModuleCat.{0} ℂ) ∧ ¬ IsTensorCategory ℝ (FGModuleCat.{0} ℂ) :=
  ⟨BasicSanity.isMultifusion_real_complex.toIsMultitensor,
    fun h => BasicSanity.not_isTensor_real_complex ((iff_isTensor ℝ).1 h)⟩

/-- Non-example. Pairs of finite-dimensional vector spaces, with the componentwise tensor
product, are a multitensor category that is not a tensor category: the endomorphisms of the
unit object `(k, k)` are `k × k`. -/
theorem not_pairFGModuleCat :
    IsMultitensor k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ¬ IsTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  ⟨(BasicSanity.isMultifusion_pairFGModuleCat k).toIsMultitensor,
    fun h => BasicSanity.not_isTensor_pairFGModuleCat k ((iff_isTensor k).1 h)⟩

/-- Non-example. The finite-dimensional representations of the monoid `{0, 1}` under
multiplication are a locally finite linear abelian monoidal category whose unit object has
the field as its algebra of endomorphisms, but they are not a tensor category: the line on
which `0` acts by zero has no dual. -/
theorem not_fdRep_monoid :
    IsLocallyFinite k (FDRep k (ZMod 2)) ∧
      Nonempty (End (𝟙_ (FDRep k (ZMod 2))) ≃ₐ[k] k) ∧
      ¬ IsTensorCategory k (FDRep k (ZMod 2)) :=
  ⟨{ abelian := ⟨inferInstance, rfl⟩
     finite_hom := fun _ _ => inferInstance
     hasFiniteLength := fdRep_induction_simple_extension k (ZMod 2) .zero .step },
    ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ (FDRep k (ZMod 2)))))
      (fdRep_unit_end_bijective k (ZMod 2))).symm⟩,
    fun h => BasicSanity.not_isMultitensor_fdRep_monoid k h.1⟩

end Examples

end TensorCategorySanity

end TensorCat
