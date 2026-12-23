/-
Tests for finite tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.TensorCat.FiniteLinear.Sanity
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.MultitensorCategory.Sanity
import Canon.TensorCat.TC.Cells.Sanity

/-!
# Tests for finite tensor categories

* The notion in the words of its source: a rigid monoidal linear category, with a tensor
  product that is bilinear on morphisms, whose underlying linear category is finite abelian
  (`iff_rigid_bilinear`). The semisimple finite tensor categories are the multifusion
  categories (`and_isSemisimple_iff_isMultifusion`). For a linear abelian monoidal category
  with a bilinear tensor product the notion is also the class
  `CategoryTheory.IsFiniteTensorCategory` of the library of definitions
  (`iff_categoryTheory_isFiniteTensorCategory`). The categories bundled as
  `TensorCat.FinTensorCat` are, up to tensor equivalence, all of them
  (`iff_exists_finTensorCat`).
* Examples: finite-dimensional vector spaces; the representations of a finite group whose
  order is not zero in the field; the representations of the group of order two in
  characteristic two, which are not semisimple; the graded vector spaces `Vec_G^ω` for a finite
  group `G`, among them the `ℤ/p`-graded vector spaces in characteristic `p`; pairs of vector
  spaces, whose unit object is not simple.
* Non-examples: the representations of an infinite group of signs, a semisimple multitensor
  category with infinitely many simple objects; the graded vector spaces `Vec_G^ω` for an
  infinite group `G`; the finitely generated modules over the dual numbers, a finite abelian
  category with a bilinear tensor product that is not rigid.
* Properties: every object has a right and a left dual; there is a projective generator.
-/

namespace TensorCat

namespace FiniteTensorCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Link

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. A finite tensor category is a monoidal linear category whose underlying linear
category is finite abelian, which is rigid, and whose tensor product of morphisms is linear in
each variable. -/
theorem iff_rigid_bilinear :
    IsFiniteTensorCategory k C ↔ IsFiniteAbelian k C ∧ Nonempty (RigidCategory C) ∧
      ∀ {X Y X' Y' : C} (a : k) (f f' : X ⟶ Y) (g g' : X' ⟶ Y'),
        (a • f + f') ⊗ₘ g = a • (f ⊗ₘ g) + f' ⊗ₘ g ∧
          f ⊗ₘ (a • g + g') = a • (f ⊗ₘ g) + f ⊗ₘ g' := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨-, hr, hb⟩ := (MultitensorCategorySanity.iff_isMultitensor k).2 h₁
    exact ⟨h₂, hr, hb⟩
  · rintro ⟨h₁, hr, hb⟩
    exact ⟨(MultitensorCategorySanity.iff_isMultitensor k).1 ⟨h₁.toIsLocallyFinite, hr, hb⟩, h₁⟩

/-- Property. The semisimple finite tensor categories are the multifusion categories. -/
theorem and_isSemisimple_iff_isMultifusion :
    IsFiniteTensorCategory k C ∧ IsSemisimple C ↔ IsMultifusion k C :=
  ⟨fun h => { h.1.1, h.1.2, h.2 with }, fun h =>
    ⟨⟨h.toIsMultitensor, h.toIsFiniteAbelian⟩, h.toIsSemisimple⟩⟩

end Link

section Namesake

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Link. For a linear abelian monoidal category whose tensor product is bilinear, the notion
is the class `CategoryTheory.IsFiniteTensorCategory` of the library of definitions: a finite
linear abelian category, in the sense of `CategoryTheory.IsFiniteAbelian`, in which each
object has a dual on each side. -/
theorem iff_categoryTheory_isFiniteTensorCategory :
    IsFiniteTensorCategory k C ↔ CategoryTheory.IsFiniteTensorCategory k C := by
  constructor
  · rintro ⟨hm, hf⟩
    obtain ⟨hr⟩ := hm.rigid
    exact
      { (FiniteLinearSanity.iff_categoryTheory_isFiniteAbelian k).1
          ((FiniteLinearSanity.iff_isFiniteAbelian k).2 hf) with
        nonempty_hasLeftDual := fun X => ⟨inferInstance⟩
        nonempty_hasRightDual := fun X => ⟨inferInstance⟩ }
  · intro h
    have hf : IsFiniteAbelian k C := (FiniteLinearSanity.iff_isFiniteAbelian k).1
      ((FiniteLinearSanity.iff_categoryTheory_isFiniteAbelian k).2 h.toIsFiniteAbelian)
    exact
      ⟨{ hf.toIsLocallyFinite with
          rigid := ⟨{ rightDual := fun X => (h.nonempty_hasRightDual X).some
                      leftDual := fun X => (h.nonempty_hasLeftDual X).some }⟩
          monoidalPreadditiveB := inferInstance
          monoidalLinear := inferInstance }, hf⟩

end Namesake

/-- Link. The finite tensor categories are the monoidal linear categories that are tensor equivalent
to one of the categories bundled as `TensorCat.FinTensorCat`, the objects of the 3-category of
finite tensor categories. -/
theorem iff_exists_finTensorCat (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] :
    IsFiniteTensorCategory k C ↔
      ∃ T : FinTensorCat.{w, v, u} k, IsTensorEquivalent k C T.carrier := by
  constructor
  · exact fun h => ⟨FinTensorCat.ofIsMultitensor C h.1 h.2, IsTensorEquivalent.refl k C⟩
  · rintro ⟨T, h⟩
    exact ⟨h.isMultitensor_iff.2 T.isMultitensor, h.isFiniteAbelian_iff.2 T.isFiniteAbelian⟩

section General

variable {k : Type u} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a finite tensor category every object has a right dual and a left dual. -/
theorem exists_rightDual_and_leftDual (h : IsFiniteTensorCategory k C) (X : C) :
    (∃ Y : C, Nonempty (ExactPairing X Y)) ∧ ∃ Y : C, Nonempty (ExactPairing Y X) :=
  haveI := h.1
  ⟨BasicSanity.exists_rightDual (k := k) X, BasicSanity.exists_leftDual (k := k) X⟩

/-- Property. A finite tensor category has a projective generator: a projective object that
maps onto every simple object. -/
theorem exists_projective_generator (h : IsFiniteTensorCategory k C) :
    ∃ P : C, Projective P ∧ ∀ S : C, Simple S → ∃ f : P ⟶ S, Epi f :=
  haveI := h.2
  BasicSanity.exists_projective_generator (k := k)

end General

section Examples

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces over a field is a finite tensor
category. -/
theorem fgModuleCat : IsFiniteTensorCategory k (FGModuleCat.{u} k) :=
  ⟨BasicSanity.isMultitensor_fgModuleCat, BasicSanity.isFiniteAbelian_fgModuleCat⟩

/-- Example (Maschke). The finite-dimensional representations of a finite group whose order
is not zero in `k` are a finite tensor category. -/
theorem fdRep_of_finite (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsFiniteTensorCategory k (FDRep k G) :=
  ⟨(BasicSanity.isFusion_fdRep_of_finite k G).toIsMultitensor,
    (BasicSanity.isFusion_fdRep_of_finite k G).toIsFiniteAbelian⟩

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two are a finite tensor category that is not semisimple. -/
theorem fdRep_cyclicTwo [CharP k 2] :
    IsFiniteTensorCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨⟨(BasicSanity.isTensor_fdRep k _).toIsMultitensor,
    BasicSanity.isFiniteAbelian_fdRep_cyclicTwo k⟩, BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

/-- Example and non-example. For a group `G` and a 3-cocycle `ω` on `G` with values in `kˣ`,
the category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associator twisted
by `ω` is a finite tensor category exactly when `G` is finite. So the `ℤ`-graded vector spaces
are a multitensor category that is not a finite tensor category. -/
theorem vecG_iff {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsFiniteTensorCategory k (VecG k ω) ↔ Finite G :=
  ⟨fun h => (BasicSanity.isFiniteAbelian_vecG_iff k ω).1 h.2, fun h =>
    ⟨(BasicSanity.isTensor_vecG k ω).toIsMultitensor,
      (BasicSanity.isFiniteAbelian_vecG_iff k ω).2 h⟩⟩

/-- Example. The `ℤ/p`-graded vector spaces, with any associator, are a finite tensor
category, in every characteristic: also when `p` is a prime and the characteristic of `k`. -/
theorem vecG_zmod (p : ℕ) [NeZero p]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) :
    IsFiniteTensorCategory k (VecG k ω) :=
  (vecG_iff k ω).2 inferInstance

/-- Example. Pairs of finite-dimensional vector spaces, with the componentwise tensor
product, are a finite tensor category; its unit object `(k, k)` is not simple. -/
theorem pairFGModuleCat :
    IsFiniteTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :=
  ⟨⟨(BasicSanity.isMultifusion_pairFGModuleCat k).toIsMultitensor,
    (BasicSanity.isMultifusion_pairFGModuleCat k).toIsFiniteAbelian⟩,
    pairFGModuleCat_not_simple_unit⟩

/-- Non-example. Over a field of characteristic other than two, the finite-dimensional
representations of the infinite group `ℕ → ℤˣ` of sequences of signs are a multitensor
category, and semisimple, but not a finite tensor category: they have infinitely many simple
objects. -/
theorem not_fdRep_signs (h2 : ringChar k ≠ 2) :
    IsMultitensor k (FDRep k (ℕ → ℤˣ)) ∧ ¬ IsFiniteTensorCategory k (FDRep k (ℕ → ℤˣ)) :=
  ⟨(BasicSanity.isTensor_fdRep k _).toIsMultitensor, fun h =>
    BasicSanity.not_isFiniteAbelian_fdRep_signs k h2 h.2⟩

/-- Non-example. The finitely generated modules over the dual numbers `k[ε]`, with the tensor
product over `k[ε]`, are a finite abelian category over `k`, but not a finite tensor category:
they are not rigid. Tensoring with a dualizable object is exact, but tensoring with the module
`(ε)` does not preserve the monomorphism `(ε) ⟶ k[ε]`. -/
theorem not_dualNumber :
    IsFiniteAbelian k (FGModuleCat.{u} (DualNumber k)) ∧
      ¬ IsFiniteTensorCategory k (FGModuleCat.{u} (DualNumber k)) := by
  have := FiniteModules.finite_dualNumber k
  refine ⟨BasicSanity.isFiniteAbelian_fgModuleCat_algebra k (DualNumber k), fun h => ?_⟩
  obtain ⟨_⟩ := h.1.rigid
  have hl : HasLeftDual (epsObj k) := inferInstance
  have := hl.exact
  have := (tensorRightAdjunction hl.leftDual (epsObj k)).isRightAdjoint
  have := mono_epsIncl k
  exact not_mono_epsIncl_whiskerRight k
    (inferInstanceAs (Mono ((tensorRight (epsObj k)).map (epsIncl k))))

end Examples

end FiniteTensorCategorySanity

end TensorCat
