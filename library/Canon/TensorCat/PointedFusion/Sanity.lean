/-
Tests for pointed fusion categories.
-/
import Canon.TensorCat.PointedFusion
import Canon.TensorCat.Invertible.Sanity
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for pointed fusion categories

* The clauses: a fusion category all of whose simple objects are invertible; over an
  algebraically closed field, the setting of the source, a multifusion category whose unit
  object is simple and whose simple objects are invertible.
* The other form of the sources: a fusion category is pointed exactly when every simple object
  has Frobenius–Perron dimension `1`, and, over an algebraically closed field, exactly when
  its Frobenius–Perron dimension is its rank.
* Examples: finite-dimensional vector spaces; the vector spaces graded by a group `G`, with
  the associator of any 3-cocycle, exactly when `G` is finite. For the group of order two the
  category has two classes of simple objects, and every simple object is its own inverse.
* Non-examples: the complex representations of the dihedral group of order six form a fusion
  category that is not pointed; the rational vector spaces graded by the integers form a
  category all of whose simple objects are invertible that is not a fusion category.
* The second description in the library: `CategoryTheory.IsPointedFusionCategory`, a class on
  abelian linear rigid monoidal categories, holds exactly when the category is a pointed fusion
  category.
* Properties: the pointed fusion categories over an algebraically closed field are, up to
  tensor equivalence, the categories of vector spaces graded by a finite group with the
  associator of a 3-cocycle; the notion passes along tensor equivalences; in a pointed fusion
  category the simple objects are closed under tensor products and have simple inverses.
-/

namespace TensorCat

namespace PointedFusionSanity

open CategoryTheory MonoidalCategory Module

universe w v u v₂ u₂

/-! ### The clauses, and the form with Frobenius–Perron dimensions -/

section Clauses

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The clauses spelled out: a pointed fusion category is a fusion category in which every
simple object is invertible. -/
theorem isPointedFusion_iff_forall_simple_isInvertible :
    IsPointedFusion k C ↔ IsFusion k C ∧ ∀ X : C, Simple X → IsInvertible X :=
  Iff.rfl

/-- **The source's setting.** Over an algebraically closed field, a pointed fusion category is
a multifusion category whose unit object is simple and whose simple objects are invertible. -/
theorem isPointedFusion_iff_simple_unit [IsAlgClosed k] :
    IsPointedFusion k C ↔
      IsMultifusion k C ∧ Simple (𝟙_ C) ∧ ∀ X : C, Simple X → IsInvertible X := by
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h.toIsMultifusion, IsFusion.simple_unit (k := k) C, hp⟩
  · rintro ⟨h, h1, hp⟩
    refine ⟨{ h with unit_end := ?_ }, hp⟩
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    have hf : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (𝟙_ C)
    have hf' : Module.Finite k (End (𝟙_ C)) := hf
    have h2 : finrank k (End (𝟙_ C)) = 1 := finrank_endomorphism_simple_eq_one k (𝟙_ C)
    have : Nontrivial (End (𝟙_ C)) := ⟨⟨𝟙 _, 0, id_nonzero (𝟙_ C)⟩⟩
    have hinj : Function.Injective (Algebra.linearMap k (End (𝟙_ C))) :=
      (algebraMap k (End (𝟙_ C))).injective
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h2, finrank_self])).1 hinj⟩

/-- **The form with dimensions.** A fusion category is pointed exactly when every simple object
has Frobenius–Perron dimension `1`. -/
theorem isPointedFusion_iff_forall_simple_FPdim_eq_one :
    IsPointedFusion k C ↔ IsFusion k C ∧ ∀ X : C, Simple X → FPdim X = 1 := by
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, (FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k).1 hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, (FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k).2 hp⟩

/-- Over an algebraically closed field, a fusion category is pointed exactly when its
Frobenius–Perron dimension, the sum of the squares of the dimensions of its simple objects, is
its number of classes of simple objects. -/
theorem isPointedFusion_iff_FPdimCat_eq_rank [IsAlgClosed k] [h : IsFusion k C] :
    IsPointedFusion k C ↔ FPdimCat k C = rank C :=
  ⟨fun hp => (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hp.2,
    fun hd => ⟨h, (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).2 hd⟩⟩

end Clauses

/-! ### Examples -/

section Examples

/-- The category of finite-dimensional vector spaces over a field is a pointed fusion
category. -/
theorem isPointedFusion_fgModuleCat (k : Type u) [Field k] :
    IsPointedFusion k (FGModuleCat.{u} k) :=
  ⟨fgModuleCat_isFusion, isPointed_fgModuleCat k⟩

/-- The category of vector spaces graded by a group `G`, with the associator of any 3-cocycle,
is a pointed fusion category exactly when `G` is finite. -/
theorem isPointedFusion_vecG_iff (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : IsPointedFusion k (VecG k ω) ↔ Finite G := by
  constructor
  · rintro ⟨h, -⟩
    have : Finite (SimpleClass (VecG k ω)) := SimpleClass.finite_of_isFiniteAbelian k _
    exact Finite.of_equiv _ (VecG.simpleClassEquiv k ω).symm
  · intro hG
    exact ⟨VecG.isFusion, VecG.isPointed k ω⟩

/-- **The source's example.** The rational vector spaces graded by the group of order two form
a pointed fusion category with two classes of simple objects, and every simple object is its
own inverse. -/
theorem isPointedFusion_vecG_zmod_two :
    IsPointedFusion ℚ
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) ∧
      rank (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) = 2 ∧
      ∀ X : VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ),
        Simple X → Nonempty (X ⊗ X ≅ 𝟙_ _) := by
  refine ⟨(isPointedFusion_vecG_iff ℚ _).2 inferInstance, ?_, fun X hX => ?_⟩
  · rw [VecG.rank_eq, Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨e₁⟩ := VecG.nonempty_unit_iso_single (k := ℚ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ))
    obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
    obtain ⟨e₂⟩ := VecG.nonempty_single_tensor_single_iso (k := ℚ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) (X.deg i) (X.deg i)
    have hsq : X.deg i * X.deg i = 1 := by
      generalize X.deg i = g
      revert g
      decide
    let a := (asIso (VecG.incl X i)).symm
    exact ⟨(a ⊗ᵢ a) ≪≫ e₂ ≪≫ eqToIso (by rw [hsq]) ≪≫ e₁.symm⟩

/-- The complex representations of the dihedral group of order six form a fusion category that
is not pointed: the plane representation is simple and not invertible. -/
theorem not_isPointedFusion_fdRep_dihedralThree :
    IsFusion ℂ (FDRep ℂ (DihedralGroup 3)) ∧
      ¬ IsPointedFusion ℂ (FDRep ℂ (DihedralGroup 3)) :=
  ⟨fdRep_isFusion ℂ (DihedralGroup 3), fun h => not_isPointed_fdRep_dihedralThree h.2⟩

/-- The rational vector spaces graded by the integers form a category in which every simple
object is invertible, but not a pointed fusion category: it has infinitely many classes of
simple objects. -/
theorem not_isPointedFusion_vecG_int :
    IsPointed (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)) ∧
      ¬ IsPointedFusion ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)) :=
  ⟨isPointed_vecG ℚ _, fun h =>
    haveI : Finite (Multiplicative ℤ) := (isPointedFusion_vecG_iff ℚ _).1 h
    not_finite (Multiplicative ℤ)⟩

end Examples

/-! ### Properties -/

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- A category that is tensor equivalent to a pointed fusion category is one. -/
theorem isPointedFusion_of_isTensorEquivalent (h : IsTensorEquivalent k C D)
    (hC : IsPointedFusion k C) : IsPointedFusion k D :=
  haveI := hC.1
  ⟨h.isFusion, IsPointed.of_isTensorEquivalent' h hC.2⟩

/-- In a pointed fusion category the tensor product of two simple objects is simple. -/
theorem simple_tensorObj_of_isPointedFusion (h : IsPointedFusion k C) {X Y : C} (hX : Simple X)
    (hY : Simple Y) : Simple (X ⊗ Y) :=
  haveI := h.1
  haveI := IsFusion.simple_unit (k := k) C
  simple_tensorObj_of_isPointed h.2 hX hY

/-- In a pointed fusion category every simple object has a simple two-sided inverse for the
tensor product: the classes of simple objects form a group. -/
theorem exists_simple_tensorIso_of_isPointedFusion (h : IsPointedFusion k C) {X : C}
    (hX : Simple X) :
    ∃ Y : C, Simple Y ∧ Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  haveI := h.1
  haveI := IsFusion.simple_unit (k := k) C
  exists_simple_tensorIso_of_isPointed h.2 hX

/-- **Pointed fusion categories are the categories of graded vector spaces.** Over an
algebraically closed field, a category is a pointed fusion category exactly when it is tensor
equivalent to the category of finite-dimensional `G`-graded vector spaces with the associator
of a 3-cocycle `ω`, for some finite group `G`. -/
theorem isPointedFusion_iff_exists_isTensorEquivalent_vecG {k : Type u₂} [Field k]
    [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] :
    IsPointedFusion k D ↔ ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (ω : groupCohomology.mulCocycles₃ G kˣ), IsTensorEquivalent k (VecG k ω) D := by
  constructor
  · rintro ⟨h, hp⟩
    exact exists_isTensorEquivalent_vecG_of_isPointed hp
  · rintro ⟨G, _, _, ω, h⟩
    exact isPointedFusion_of_isTensorEquivalent h ((isPointedFusion_vecG_iff k ω).2 inferInstance)

end Properties

end PointedFusionSanity

end TensorCat
