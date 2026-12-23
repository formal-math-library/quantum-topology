/-
Tests for the type of fusion subcategories of a fusion category.
-/
import Canon.TensorCat.FusionSubcategory
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Graded
import Canon.TensorCat.Subcategory.Sanity
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.SubcategoryRep
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Tests for fusion subcategories as objects

Examples: the whole category; the representations of a finite group on which the elements of
a set act trivially, inside all representations; the trivial component of a grading; the
centralizer of a class of objects of a braided fusion category.
Non-examples: the empty class; the nonzero vector spaces, which contain the unit object and are
closed under tensor products and direct sums but not under direct summands; the vector spaces
of dimension at most one, closed under tensor products and direct summands but not under
direct sums; a component of non-trivial degree of a grading.
Values: finite-dimensional vector spaces have exactly one fusion subcategory; the
representations of the group with two elements have exactly two, and they are different.
Properties: a fusion subcategory is determined by its class of objects; it contains the unit
object, tensor products, direct sums, subobjects, quotients and, over an algebraically closed
field, duals; it is itself a fusion category and is determined by the simple objects that it
contains; two fusion subcategories meet in a fusion subcategory.
-/

namespace TensorCat.FusionSubcategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion Witnesses.neZero_card_intUnits

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- Link. The fusion subcategories are the classes of objects that satisfy
`TensorCat.IsFusionSubcategory`. -/
theorem exists_obj_eq_iff (P : ObjectProperty C) :
    (∃ K : FusionSubcategory k C, K.obj = P) ↔ IsFusionSubcategory k P :=
  ⟨fun ⟨K, h⟩ => h ▸ K.isFusionSubcategory, fun h => ⟨⟨P, h⟩, rfl⟩⟩

/-- Property. A fusion subcategory is determined by its objects. -/
theorem eq_of_obj_eq (K L : FusionSubcategory k C) (h : K.obj = L.obj) : K = L := by
  cases K
  cases L
  cases h
  rfl

/-- Example. The whole category is a fusion subcategory. -/
theorem exists_obj_eq_top : ∃ K : FusionSubcategory k C, K.obj = ⊤ :=
  (exists_obj_eq_iff k _).2 (SubcategorySanity.isFusionSubcategory_top k)

/-- Non-example. No fusion subcategory is empty: the unit object belongs to each. -/
theorem obj_ne_bot (K : FusionSubcategory k C) : K.obj ≠ ⊥ := fun h =>
  SubcategorySanity.not_isFusionSubcategory_bot k (h ▸ K.isFusionSubcategory)

/-- Property. A fusion subcategory contains the unit object. -/
theorem obj_unit (K : FusionSubcategory k C) : K.obj (𝟙_ C) :=
  K.isFusionSubcategory.prop_unit

/-- Property. A fusion subcategory contains the tensor product of two of its objects. -/
theorem obj_tensor (K : FusionSubcategory k C) {X Y : C} (hX : K.obj X) (hY : K.obj Y) :
    K.obj (X ⊗ Y) :=
  K.isFusionSubcategory.prop_tensor X Y hX hY

/-- Property. A direct sum of two objects lies in a fusion subcategory exactly when both
summands do. -/
theorem obj_biprod_iff (K : FusionSubcategory k C) {X Y : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : K.obj b.pt ↔ K.obj X ∧ K.obj Y :=
  have := K.isFusionSubcategory
  SubcategorySanity.prop_biprod_iff k K.obj b hb

/-- Property, the closure condition of the source. An object of the ambient category that is
isomorphic to a direct summand of an object of a fusion subcategory belongs to it: if
`X ⊕ Y ≅ Z` and `Z` belongs to it, so does `X`. -/
theorem obj_of_iso_summand (K : FusionSubcategory k C) {X Y Z : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (e : b.pt ≅ Z) (hZ : K.obj Z) : K.obj X := by
  have := K.isFusionSubcategory
  exact ((SubcategorySanity.prop_biprod_iff k K.obj b hb).1
    (SubcategorySanity.prop_of_iso k K.obj e.symm hZ)).1

/-- Property. A fusion subcategory contains every subobject of each of its objects. -/
theorem obj_of_mono (K : FusionSubcategory k C) {X Y : C} (f : Y ⟶ X) [Mono f]
    (hX : K.obj X) : K.obj Y :=
  have := K.isFusionSubcategory
  SubcategorySanity.prop_of_mono k K.obj f hX

/-- Property. A fusion subcategory contains every quotient of each of its objects. -/
theorem obj_of_epi (K : FusionSubcategory k C) {X Y : C} (f : X ⟶ Y) [Epi f]
    (hX : K.obj X) : K.obj Y :=
  have := K.isFusionSubcategory
  SubcategorySanity.prop_of_epi k K.obj f hX

/-- Property. The common objects of two fusion subcategories form a fusion subcategory. -/
theorem exists_obj_eq_inf (K L : FusionSubcategory k C) :
    ∃ M : FusionSubcategory k C, M.obj = K.obj ⊓ L.obj :=
  have := K.isFusionSubcategory
  have := L.isFusionSubcategory
  (exists_obj_eq_iff k _).2 (SubcategorySanity.isFusionSubcategory_inf k K.obj L.obj)

/-- Example. The component of degree `1` of a grading of a fusion category by a group is a
fusion subcategory. -/
theorem exists_obj_eq_component_one {G : Type w} [Group G] (γ : Grading G C) :
    ∃ K : FusionSubcategory k C, K.obj = γ.component 1 :=
  (exists_obj_eq_iff k _).2 (SubcategorySanity.isFusionSubcategory_component_one k γ)

/-- Non-example. A component of degree other than `1` of a grading is not a fusion
subcategory. -/
theorem obj_ne_component {G : Type w} [Group G] (γ : Grading G C) {g : G} (hg : g ≠ 1)
    (K : FusionSubcategory k C) : K.obj ≠ γ.component g := fun h =>
  have := IsFusion.simple_unit k C
  SubcategorySanity.not_isFusionSubcategory_component k γ hg (Simple.not_isZero (𝟙_ C))
    (h ▸ K.isFusionSubcategory)

end General

section Braided

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [BraidedCategory C]

/-- Example. The centralizer of a class of objects of a braided fusion category is a fusion
subcategory. -/
theorem exists_obj_eq_centralizer (P : ObjectProperty C) :
    ∃ K : FusionSubcategory k C, K.obj = centralizer P :=
  (exists_obj_eq_iff k _).2 (SubcategorySanity.isFusionSubcategory_centralizer k P)

end Braided

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Property. Over an algebraically closed field a fusion subcategory contains every dual of
each of its objects, on both sides. -/
theorem obj_dual_iff (K : FusionSubcategory k C) {X Y : C} [ExactPairing X Y] :
    K.obj X ↔ K.obj Y :=
  have := K.isFusionSubcategory
  ⟨fun hX => SubcategorySanity.prop_rightDual k K.obj hX,
    fun hY => SubcategorySanity.prop_leftDual k K.obj hY⟩

/-- Property. Over an algebraically closed field a fusion subcategory is itself a fusion
category, with the structures of the ambient category: if `P` is its class of objects, the
full subcategory on `P` is a fusion category. -/
theorem isFusion_fullSubcategory (K : FusionSubcategory k C) (P : ObjectProperty C)
    [P.IsMonoidal] (h : K.obj = P) : IsFusion k P.FullSubcategory := by
  subst h
  have := K.isFusionSubcategory
  exact SubcategorySanity.isFusion_fullSubcategory k K.obj

/-- Property. Over an algebraically closed field two fusion subcategories with the same
simple objects are equal. -/
theorem eq_of_forall_simple (K L : FusionSubcategory k C)
    (h : ∀ S : C, Simple S → (K.obj S ↔ L.obj S)) : K = L := by
  have := K.isFusionSubcategory
  have := L.isFusionSubcategory
  refine eq_of_obj_eq k K L (funext fun Z => propext ?_)
  rw [SubcategorySanity.prop_iff_forall_simple k K.obj Z,
    SubcategorySanity.prop_iff_forall_simple k L.obj Z]
  exact ⟨fun hK S hS hf => (h S hS).1 (hK S hS hf), fun hL S hS hf => (h S hS).2 (hL S hS hf)⟩

end AlgClosed

section Rep

/-- Example. Inside the representations of a finite group `G`, over a field in which the
order of `G` is not zero, the representations on which every element of a set `N` acts as the
identity form a fusion subcategory: the representations of the quotient by the normal
subgroup that `N` generates. -/
theorem exists_obj_eq_trivialOn {k G : Type u} [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (N : Set G) :
    ∃ K : FusionSubcategory k (Action (FGModuleCat.{u} k) G),
      K.obj = fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V :=
  (exists_obj_eq_iff k _).2 (SubcategorySanity.isFusionSubcategory_trivialOn N)

/-- Value. Over a field in which `2 ≠ 0`, the representations of the group `{1, -1}` have
exactly two fusion subcategories: the representations on which `-1` acts as the identity, and
all representations. -/
theorem obj_rep_two (k : Type) [Field k] [NeZero (2 : k)]
    (K : FusionSubcategory k (Action (FGModuleCat.{0} k) ℤˣ)) :
    K.obj = (fun X => X.ρ (-1) = 𝟙 X.V) ∨ K.obj = ⊤ :=
  (SubcategorySanity.isFusionSubcategory_rep_two_iff k K.obj).1 K.isFusionSubcategory

/-- Value. The two fusion subcategories of the rational representations of the group
`{1, -1}` both occur and are different. -/
theorem exists_obj_ne_rep_two :
    ∃ K L : FusionSubcategory ℚ (Action (FGModuleCat.{0} ℚ) ℤˣ),
      K.obj = (fun X => X.ρ (-1) = 𝟙 X.V) ∧ L.obj = ⊤ ∧ K ≠ L := by
  obtain ⟨h, X, hX⟩ := SubcategorySanity.trivialOn_neg_one_ne_top
  obtain ⟨L, hL⟩ := exists_obj_eq_top ℚ (C := Action (FGModuleCat.{0} ℚ) ℤˣ)
  refine ⟨⟨_, h⟩, L, rfl, hL, fun hKL => hX ?_⟩
  have h2 : (fun X : Action (FGModuleCat.{0} ℚ) ℤˣ => X.ρ (-1) = 𝟙 X.V) = ⊤ := by
    rw [← hL, ← hKL]
  exact (congrFun h2 X).mpr trivial

end Rep

section Vec

variable (k : Type u) [Field k]

/-- Value. Finite-dimensional vector spaces have only one fusion subcategory, the whole
category. -/
theorem obj_vec (K : FusionSubcategory k (FGModuleCat.{u} k)) : K.obj = ⊤ :=
  (SubcategorySanity.isFusionSubcategory_vec_iff k K.obj).1 K.isFusionSubcategory

/-- Non-example. The nonzero vector spaces contain the unit object and are closed under
tensor products and direct sums, but they are not the objects of a fusion subcategory: a zero
space is a direct summand of the unit object. -/
theorem obj_ne_not_isZero (K : FusionSubcategory k (FGModuleCat.{u} k)) :
    K.obj ≠ fun X => ¬ IsZero X := fun h =>
  SubcategorySanity.not_isFusionSubcategory_not_isZero k (h ▸ K.isFusionSubcategory)

/-- Non-example. The vector spaces of dimension at most one contain the unit object and are
closed under tensor products and direct summands, but they are not the objects of a fusion
subcategory: the direct sum of two lines has dimension two. -/
theorem obj_ne_finrank_le_one (K : FusionSubcategory k (FGModuleCat.{u} k)) :
    K.obj ≠ fun X : FGModuleCat.{u} k => Module.finrank k X ≤ 1 := fun h =>
  SubcategorySanity.not_isFusionSubcategory_finrank_le_one k (h ▸ K.isFusionSubcategory)

end Vec

end TensorCat.FusionSubcategorySanity
