/-
Tests for invertible objects and pointed categories.
-/
import Canon.TensorCat.Invertible
import Canon.TensorCat.VecG
import Canon.Lemmas.CategoryTheory.NatEndofunctor
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.RepDihedral
import Canon.Lemmas.TensorCat.RepPGroup
import Canon.Lemmas.TensorCat.TensorInverseModule
import Canon.Lemmas.TensorCat.TensorInverseVec
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for invertible objects and pointed categories

* Invertibility of `X` is the existence of a two-sided inverse for the tensor product, it
  can be read off from any right dual, and it says that the class of `X` is a unit of
  Mathlib's monoid of isomorphism classes.
* The unit object is invertible; invertible objects are closed under tensor products, duals
  and isomorphisms, so they form a monoidal subcategory; monoidal functors preserve them.
* Values: a vector space or a group representation is invertible exactly in dimension one;
  an element of a monoid, seen as an object of the discrete monoidal category, is invertible
  exactly when it is a unit; a module over a commutative ring is invertible exactly when it
  is so in Mathlib's sense; an endofunctor is invertible exactly when it is an equivalence.
  The rational plane, the plane representation of the dihedral group of order six, and the
  predecessor and successor functors of the natural numbers are not invertible.
* Finite-dimensional vector spaces form a pointed category; representations of a group form
  one exactly when the simple ones are one-dimensional, which holds for a finite `p`-group
  in characteristic `p` and fails for the complex representations of the dihedral group of
  order six.
* In the category of `G`-graded vector spaces with associator twisted by a 3-cocycle, the
  objects `δ_g` are invertible, and over a field the category is pointed.
* A fusion category over an algebraically closed field is pointed exactly when it is tensor
  equivalent to such a category of graded vector spaces of a finite group.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe v u v₂ u₂

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object is invertible exactly when it has a two-sided inverse for the tensor product,
up to isomorphism. -/
theorem isInvertible_iff_exists_tensorIso (X : C) :
    IsInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  exists_exactPairing_isIso_iff X

/-- Invertibility can be tested on any right dual: the choice of the dual and of its
evaluation and coevaluation does not matter. -/
theorem isInvertible_iff_of_exactPairing (X Y : C) [ExactPairing X Y] :
    IsInvertible X ↔ IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  constructor
  · intro h
    obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
    exact ExactPairing.isIso_of_tensorIso e₁ e₂
  · intro h
    exact ⟨Y, inferInstance, h⟩

/-- In a category where every object has a chosen right dual `Xᘁ`, an object is invertible
exactly when the evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C` and the coevaluation `𝟙_ C ⟶ X ⊗ Xᘁ` of that
dual are isomorphisms. -/
theorem isInvertible_iff_rightDual [RightRigidCategory C] (X : C) :
    IsInvertible X ↔ IsIso (ε_ X Xᘁ) ∧ IsIso (η_ X Xᘁ) :=
  isInvertible_iff_of_exactPairing X Xᘁ

/-- An object is invertible exactly when its class is a unit of the monoid of isomorphism
classes of objects under the tensor product. -/
theorem isInvertible_iff_isUnit_toSkeleton (X : C) : IsInvertible X ↔ IsUnit (toSkeleton X) :=
  (isInvertible_iff_exists_tensorIso X).trans (isUnit_toSkeleton_iff X).symm

/-- The unit object is invertible. -/
theorem isInvertible_tensorUnit : IsInvertible (𝟙_ C) :=
  (isInvertible_iff_exists_tensorIso _).2 ⟨𝟙_ C, ⟨λ_ _⟩, ⟨λ_ _⟩⟩

/-- The tensor product of two invertible objects is invertible. -/
theorem isInvertible_tensorObj {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) :
    IsInvertible (X ⊗ Y) := by
  obtain ⟨X', ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 hX
  obtain ⟨Y', ⟨f₁⟩, ⟨f₂⟩⟩ := (isInvertible_iff_exists_tensorIso Y).1 hY
  exact (isInvertible_iff_exists_tensorIso _).2
    ⟨Y' ⊗ X', ⟨tensorIsoUnitTensor e₁ f₁⟩, ⟨tensorIsoUnitTensor f₂ e₂⟩⟩

/-- An object isomorphic to an invertible object is invertible. -/
theorem isInvertible_of_iso {X X' : C} (i : X ≅ X') (h : IsInvertible X) : IsInvertible X' := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  exact (isInvertible_iff_exists_tensorIso _).2
    ⟨Y, ⟨tensorIsoUnitOfIso i.symm e₁⟩, ⟨tensorIsoUnitOfIso' i.symm e₂⟩⟩

/-- The invertible objects contain the unit object and are closed under tensor products:
they form a monoidal subcategory. -/
theorem isMonoidal_isInvertible : ObjectProperty.IsMonoidal (fun X : C => IsInvertible X) :=
  { prop_unit := isInvertible_tensorUnit
    prop_tensor := fun _ _ hX hY => isInvertible_tensorObj hX hY }

/-- A right inverse of an invertible object is invertible. -/
theorem isInvertible_of_tensorIso {X Y : C} (h : IsInvertible X) (e : X ⊗ Y ≅ 𝟙_ C) :
    IsInvertible Y := by
  obtain ⟨Y', ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  exact isInvertible_of_iso (tensorInverseIso e e₂).symm
    ((isInvertible_iff_exists_tensorIso Y').2 ⟨X, ⟨e₂⟩, ⟨e₁⟩⟩)

/-- The right dual of an invertible object is invertible. -/
theorem isInvertible_rightDual {X : C} [HasRightDual X] (h : IsInvertible X) :
    IsInvertible Xᘁ := by
  have := ((isInvertible_iff_of_exactPairing X Xᘁ).1 h).2
  exact isInvertible_of_tensorIso h (asIso (η_ X Xᘁ)).symm

/-- The left dual and the right dual of an invertible object are isomorphic. -/
theorem nonempty_leftDual_iso_rightDual_of_isInvertible {X : C} [HasLeftDual X]
    [HasRightDual X] (h : IsInvertible X) : Nonempty ((ᘁX) ≅ Xᘁ) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  obtain ⟨i⟩ := ExactPairing.nonempty_leftDual_iso_of_tensorIso (Z := (ᘁX)) e₁ e₂
  obtain ⟨j⟩ := ExactPairing.nonempty_rightDual_iso_of_tensorIso (Z := Xᘁ) e₁ e₂
  exact ⟨i ≪≫ j.symm⟩

/-- The left dual of an invertible object is invertible. -/
theorem isInvertible_leftDual {X : C} [HasLeftDual X] (h : IsInvertible X) :
    IsInvertible (ᘁX) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  obtain ⟨i⟩ := ExactPairing.nonempty_leftDual_iso_of_tensorIso (Z := (ᘁX)) e₁ e₂
  exact isInvertible_of_iso i.symm (isInvertible_of_tensorIso h e₁)

/-- A monoidal functor sends invertible objects to invertible objects. -/
theorem isInvertible_map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {X : C} (h : IsInvertible X) : IsInvertible (F.obj X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  exact (isInvertible_iff_exists_tensorIso _).2
    ⟨F.obj Y, ⟨Functor.Monoidal.mapTensorIsoUnit F e₁⟩, ⟨Functor.Monoidal.mapTensorIsoUnit F e₂⟩⟩

/-- Tensoring on the left with an invertible object is an equivalence of categories. -/
theorem isEquivalence_tensorLeft_of_isInvertible {X : C} (h : IsInvertible X) :
    (tensorLeft X).IsEquivalence := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  exact isEquivalence_tensorLeft_of_tensorIso e₁ e₂

/-- When the unit object is simple, every invertible object is simple. -/
theorem simple_of_isInvertible [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)] {X : C}
    (h : IsInvertible X) : Simple X := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 h
  exact simple_of_tensorIso_unit e₁ e₂

/-- In a pointed category with simple unit object, the invertible objects are exactly the
simple objects. -/
theorem isInvertible_iff_simple_of_isPointed [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)]
    (h : IsPointed C) (X : C) : IsInvertible X ↔ Simple X :=
  ⟨fun hX => simple_of_isInvertible hX, h X⟩

/-- In a pointed category with simple unit object, the simple objects are closed under
tensor products. -/
theorem simple_tensorObj_of_isPointed [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)]
    (h : IsPointed C) {X Y : C} (hX : Simple X) (hY : Simple Y) : Simple (X ⊗ Y) :=
  simple_of_isInvertible (isInvertible_tensorObj (h X hX) (h Y hY))

/-- In a pointed category with simple unit object, every simple object has a simple
two-sided inverse for the tensor product: with the previous test, the isomorphism classes
of simple objects form a group. -/
theorem exists_simple_tensorIso_of_isPointed [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)]
    (h : IsPointed C) {X : C} (hX : Simple X) :
    ∃ Y : C, Simple Y ∧ Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isInvertible_iff_exists_tensorIso X).1 (h X hX)
  exact ⟨Y, simple_of_isInvertible (isInvertible_of_tensorIso (h X hX) e₁), ⟨e₁⟩, ⟨e₂⟩⟩

/-- In a category where every object has a chosen right dual, being pointed means that the
evaluation and the coevaluation of every simple object are isomorphisms. -/
theorem isPointed_iff_rightDual [Limits.HasZeroMorphisms C] [RightRigidCategory C] :
    IsPointed C ↔ ∀ X : C, Simple X → IsIso (ε_ X Xᘁ) ∧ IsIso (η_ X Xᘁ) :=
  forall_congr' fun X => imp_congr_right fun _ => isInvertible_iff_rightDual X

end General

section End

variable (D : Type u) [Category.{v} D]

attribute [local instance] endofunctorMonoidalCategory

/-- Among the endofunctors of a category, with composition as tensor product, the invertible
objects are the equivalences. -/
theorem isInvertible_endofunctor_iff (F : D ⥤ D) : IsInvertible F ↔ F.IsEquivalence :=
  (isInvertible_iff_exists_tensorIso F).trans (Functor.isEquivalence_iff_exists_tensorIso D F).symm

/-- The endofunctor `n ↦ n - 1` of the natural numbers is not invertible, although it has a
right dual whose evaluation is an isomorphism. -/
theorem natPredFunctor_not_isInvertible : ¬ IsInvertible natPredFunctor := fun h =>
  natPredFunctor_not_isEquivalence ((isInvertible_endofunctor_iff ℕ natPredFunctor).1 h)

/-- The endofunctor `n ↦ n + 1` of the natural numbers is not invertible, although it has a
right inverse. -/
theorem natSuccFunctor_not_isInvertible : ¬ IsInvertible natSuccFunctor := fun h =>
  natSuccFunctor_not_isEquivalence ((isInvertible_endofunctor_iff ℕ natSuccFunctor).1 h)

end End

section Monoid

/-- In the discrete monoidal category of a monoid `M`, whose objects are the elements of `M`
with the product as tensor product, the invertible objects are the units of `M`. -/
theorem isInvertible_discrete_iff {M : Type u} [Monoid M] (X : Discrete M) :
    IsInvertible X ↔ IsUnit X.as := by
  rw [isInvertible_iff_exists_tensorIso, isUnit_iff_exists]
  constructor
  · rintro ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩
    exact ⟨Y.as, Discrete.eq_of_hom e₁.hom, Discrete.eq_of_hom e₂.hom⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨Discrete.mk b, ⟨Discrete.eqToIso h₁⟩, ⟨Discrete.eqToIso h₂⟩⟩

/-- A module over a commutative ring is an invertible object of the category of modules
exactly when it is an invertible module in Mathlib's sense. -/
theorem moduleCat_isInvertible_iff (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    IsInvertible M ↔ Module.Invertible R M :=
  (isInvertible_iff_exists_tensorIso M).trans (moduleCat_exists_tensorInverse_iff R M)

end Monoid

section Vec

variable {k : Type u} [Field k]

/-- A finite-dimensional vector space is invertible exactly when it has dimension one. -/
theorem fgModuleCat_isInvertible_iff (V : FGModuleCat.{u} k) :
    IsInvertible V ↔ finrank k V = 1 :=
  (isInvertible_iff_exists_tensorIso V).trans (fgModuleCat_exists_tensorInverse_iff V)

/-- The rational plane is not an invertible vector space, although it has a dual. -/
theorem fgModuleCat_rat_plane_not_isInvertible :
    ¬ IsInvertible (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  rw [fgModuleCat_isInvertible_iff]
  change finrank ℚ (Fin 2 → ℚ) ≠ 1
  simp

/-- Finite-dimensional vector spaces form a pointed category: the simple objects are the
lines. -/
theorem isPointed_fgModuleCat (k : Type u) [Field k] : IsPointed (FGModuleCat.{u} k) :=
  fun V hV => (fgModuleCat_isInvertible_iff V).2 ((fgModuleCat_simple_iff_finrank_eq_one V).1 hV)

/-- Finite-dimensional rational vector spaces form a pointed category. -/
theorem isPointed_fgModuleCat_rat : IsPointed (FGModuleCat ℚ) :=
  isPointed_fgModuleCat ℚ

end Vec

section Rep

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- The invertible objects among the finite-dimensional representations of a group are
exactly the one-dimensional representations. -/
theorem fdRep_isInvertible_iff (V : FDRep k G) : IsInvertible V ↔ finrank k V = 1 :=
  (isInvertible_iff_exists_tensorIso V).trans (fdRep_exists_tensorInverse_iff V)

/-- The finite-dimensional representations of a group form a pointed category exactly when
every simple representation is one-dimensional. -/
theorem fdRep_isPointed_iff :
    IsPointed (FDRep k G) ↔ ∀ V : FDRep k G, Simple V → finrank k V = 1 :=
  forall_congr' fun V => imp_congr_right fun _ => fdRep_isInvertible_iff V

/-- Over a field of characteristic `p`, the finite-dimensional representations of a finite
`p`-group form a pointed category. -/
theorem isPointed_fdRep_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]
    (hG : IsPGroup p G) : IsPointed (FDRep k G) :=
  fdRep_isPointed_iff.2 fun V hV => by
    have := hV
    exact fdRep_finrank_eq_one_of_simple_of_isPGroup p hG V

/-- The plane representation of the dihedral group of order six is simple but not
invertible. -/
theorem dihedralThreeRep_not_isInvertible : ¬ IsInvertible (FDRep.of dihedralThreeRep) := by
  rw [fdRep_isInvertible_iff, dihedralThreeRep_finrank]
  decide

/-- The complex representations of the dihedral group of order six do not form a pointed
category. -/
theorem not_isPointed_fdRep_dihedralThree : ¬ IsPointed (FDRep ℂ (DihedralGroup 3)) :=
  fun h => dihedralThreeRep_not_isInvertible (h _ dihedralThreeRep_simple)

end Rep

section VecG

variable {G : Type v} [Group G]

/-- In the category of `G`-graded vector spaces with associator twisted by a 3-cocycle, the
one-dimensional object `δ_g` is invertible, with inverse `δ_{g⁻¹}`. -/
theorem isInvertible_vecG_single (k : Type u) [CommRing k]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (g : G) : IsInvertible (VecG.single k ω g) := by
  refine (isInvertible_iff_exists_tensorIso _).2 ⟨VecG.single k ω g⁻¹, ⟨?_⟩, ⟨?_⟩⟩
  · exact VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (mul_inv_cancel g).symm) (fun _ => 1)
  · exact VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel g).symm) (fun _ => 1)

/-- Over a field, the category of `G`-graded vector spaces with associator twisted by a
3-cocycle is pointed: a simple object has a basis vector `i`, the inclusion of `δ_g` for the
degree `g` of `i` is a split monomorphism, hence an isomorphism, and `δ_g` is invertible. -/
theorem isPointed_vecG (k : Type u) [Field k] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsPointed (VecG k ω) := by
  classical
  intro X hX
  obtain ⟨i⟩ : Nonempty X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (VecG.hom_ext fun i => isEmptyElim i)
  let incl : VecG.single k ω (X.deg i) ⟶ X :=
    VecG.ofMat (Matrix.of fun _ j => if i = j then 1 else 0) (fun _ j h => by
      by_cases hij : i = j
      · exact absurd (congrArg X.deg hij) h
      · simp [hij])
  let proj : X ⟶ VecG.single k ω (X.deg i) :=
    VecG.ofMat (Matrix.of fun j _ => if j = i then 1 else 0) (fun j _ h => by
      by_cases hij : j = i
      · exact absurd (congrArg X.deg hij) h
      · simp [hij])
  have hsplit : incl ≫ proj = 𝟙 _ := by
    apply VecG.hom_ext
    intro a b
    rw [VecG.mat_comp_apply, VecG.mat_id]
    change ∑ x : X.ι, (if i = x then (1 : k) else 0) * (if x = i then 1 else 0) =
      (1 : Matrix PUnit PUnit k) a b
    simp
  have hmono : Mono incl := (SplitMono.mk proj hsplit).mono
  have hne : incl ≠ 0 := by
    intro h
    have h1 : VecG.mat incl PUnit.unit i = 0 := by rw [h]; rfl
    change (if i = i then (1 : k) else 0) = 0 at h1
    simp at h1
  have : IsIso incl := isIso_of_mono_of_nonzero hne
  exact isInvertible_of_iso (asIso incl) (isInvertible_vecG_single k ω (X.deg i))

end VecG

section Classification

/-- A fusion category over an algebraically closed field is pointed exactly when it is tensor
equivalent to the category of finite-dimensional `G`-graded vector spaces with associator
twisted by a 3-cocycle `ω`, for some finite group `G`. -/
theorem isPointed_iff_exists_isTensorEquivalent_vecG {k : Type u₂} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] :
    IsPointed D ↔ ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (ω : groupCohomology.mulCocycles₃ G kˣ), IsTensorEquivalent k (VecG k ω) D :=
  ⟨exists_isTensorEquivalent_vecG_of_isPointed,
    fun ⟨_, _, _, ω, h⟩ => IsPointed.of_isTensorEquivalent' h (isPointed_vecG k ω)⟩

end Classification

end TensorCat
