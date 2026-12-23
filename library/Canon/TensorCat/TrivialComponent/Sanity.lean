/-
Tests for the trivial component of a grading.
-/
import Canon.TensorCat.TrivialComponent
import Canon.TensorCat.FaithfulExtension
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.GroupGradingBridge
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.Vec

/-!
# Tests for the trivial component of a grading

* Properties: the trivial component is a tensor subcategory: it contains the unit object and the
  zero objects and is closed under tensor products, finite direct sums, direct summands and,
  when the tensor product is additive, duals. It acts on every component from both sides. A
  non-zero homogeneous object of another degree does not lie in it, and in a faithful grading
  the other components differ from it. A category with a faithful grading is an extension of
  its trivial component in the sense of `TensorCat.IsFaithfulExtension`.
* Examples: for the grading concentrated in degree `1` the trivial component is everything,
  the zero objects included;
  for the parity grading of the representations of the group with two elements it consists of
  the representations on which the non-trivial element acts trivially, it is tensor equivalent
  to the vector spaces, and some non-zero representation is not in it; for the grading of the
  pointed category of a group `G` by `G` it consists of the object with label `1`.
* Link: for a grading given as a `CategoryTheory.MonoidalCategory.GroupGrading` the trivial
  component is `GroupGrading.trivialComponent`, and a subcategory of which the category is an
  extension in the sense of `CategoryTheory.MonoidalCategory.IsGradedExtension` is a trivial
  component.
-/

namespace TensorCat

namespace TrivialComponentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v₁ u₁ u

section Properties

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- The trivial component contains the unit object. -/
theorem unit_mem_trivialComponent (γ : Grading G C) : γ.trivialComponent (𝟙_ C) :=
  γ.unit_mem

/-- The trivial component is closed under tensor products. -/
theorem tensor_mem_trivialComponent (γ : Grading G C) {X Y : C} (hX : γ.trivialComponent X)
    (hY : γ.trivialComponent Y) : γ.trivialComponent (X ⊗ Y) := by
  have h := γ.tensor_mem hX hY
  rwa [mul_one] at h

/-- The trivial component is a monoidal subcategory. -/
theorem isMonoidal_trivialComponent (γ : Grading G C) : γ.trivialComponent.IsMonoidal where
  prop_unit := unit_mem_trivialComponent γ
  prop_tensor _ _ hX hY := tensor_mem_trivialComponent γ hX hY

/-- The trivial component contains the zero objects. -/
theorem trivialComponent_of_isZero (γ : Grading G C) {X : C} (hX : IsZero X) :
    γ.trivialComponent X :=
  γ.of_isZero 1 hX

/-- The trivial component is closed under finite direct sums. -/
theorem biproduct_mem_trivialComponent (γ : Grading G C) {n : ℕ} {Y : Fin n → C} (b : Bicone Y)
    (hb : b.IsBilimit) (hY : ∀ i, γ.trivialComponent (Y i)) : γ.trivialComponent b.pt :=
  γ.biproduct_mem 1 b hb hY

/-- The trivial component is closed under direct summands. -/
theorem trivialComponent_of_retract (γ : Grading G C) {X A : C} (i : A ⟶ X) (r : X ⟶ A)
    (hir : i ≫ r = 𝟙 A) (hX : γ.trivialComponent X) : γ.trivialComponent A :=
  γ.of_retract i r hir hX

/-- When the tensor product is additive, the trivial component is closed under right and left
duals. -/
theorem dual_mem_trivialComponent [MonoidalPreadditive C] (γ : Grading G C) {X : C}
    (hX : γ.trivialComponent X) :
    (∀ [HasRightDual X], γ.trivialComponent Xᘁ) ∧ ∀ [HasLeftDual X], γ.trivialComponent (ᘁX) :=
  ⟨γ.rightDual_mem hX, γ.leftDual_mem hX⟩

/-- The trivial component acts on every component from the left and from the right. -/
theorem tensor_mem_component_of_trivialComponent (γ : Grading G C) {g : G} {X Y : C}
    (hX : γ.trivialComponent X) (hY : γ.component g Y) :
    γ.component g (X ⊗ Y) ∧ γ.component g (Y ⊗ X) := by
  have h1 := γ.tensor_mem hX hY
  have h2 := γ.tensor_mem hY hX
  rw [one_mul] at h1
  rw [mul_one] at h2
  exact ⟨h1, h2⟩

/-- A non-zero homogeneous object of a degree other than `1` is not in the trivial component. -/
theorem not_trivialComponent_of_component (γ : Grading G C) {g : G} (hg : g ≠ 1) {X : C}
    (hX : γ.component g X) (h0 : ¬ IsZero X) : ¬ γ.trivialComponent X :=
  fun h => h0 (γ.isZero_of_mem_of_mem hg hX h)

/-- In a faithful grading the components of the degrees other than `1` differ from the trivial
component. -/
theorem component_ne_trivialComponent (γ : Grading G C) (hγ : γ.IsFaithful) {g : G}
    (hg : g ≠ 1) : γ.component g ≠ γ.trivialComponent := by
  intro h
  obtain ⟨X, hX, h0⟩ := hγ g
  exact not_trivialComponent_of_component γ hg hX h0 (h ▸ hX)

/-- A category with a faithful grading by `G` is a `G`-extension of the trivial component of
the grading. -/
theorem isFaithfulExtension_trivialComponent (k : Type w') [Field k] [Linear k C]
    (γ : Grading G C) (hγ : γ.IsFaithful) :
    haveI := isMonoidal_trivialComponent γ
    IsFaithfulExtension k γ γ.trivialComponent.FullSubcategory := by
  have := isMonoidal_trivialComponent γ
  exact ⟨hγ, IsTensorEquivalent.refl k (γ.component 1).FullSubcategory⟩

end Properties

section Trivial

variable (G : Type w) [Group G] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- The grading of a category with additive tensor product by any group, with all objects in
degree `1` and only the zero objects in the other degrees. -/
def trivialGrading : Grading G C where
  component := GradedFamily.trivialFamily G C
  tensor_mem := GradedFamily.trivialFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
  unit_mem := GradedFamily.trivialFamily_unit_mem
  exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
  biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  monoidalPreadditive := inferInstance

/-- For the grading concentrated in degree `1` the trivial component is the whole category. -/
theorem trivialComponent_trivialGrading (X : C) : (trivialGrading G C).trivialComponent X :=
  Or.inl rfl

/-- For the grading of the rational vector spaces by the group with two elements that is
concentrated in degree `1`, every space, the zero space included, lies in the trivial
component. -/
theorem trivialComponent_trivialGrading_fgModuleCat_rat (X : FGModuleCat.{0} ℚ) :
    (trivialGrading ℤˣ (FGModuleCat.{0} ℚ)).trivialComponent X :=
  trivialComponent_trivialGrading ℤˣ (FGModuleCat.{0} ℚ) X

end Trivial

section Parity

variable (k : Type u) [Field k]

/-- When `2 ≠ 0` in `k`, the grading of the representations of the group with two elements by
that group: the even representations in degree `1`, the odd ones in degree `-1`. -/
def parityGrading (h2 : (2 : k) ≠ 0) : Grading ℤˣ (FDRep k ℤˣ) where
  component := RepParity.parity k
  tensor_mem := RepParity.parity_tensor
  eq_zero_of_ne := RepParity.hom_eq_zero_of_parity_ne h2
  unit_mem := RepParity.parity_unit
  exists_decomposition := RepParity.exists_parity_decomposition h2
  biproduct_mem := fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _
      (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
      (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
      (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
  monoidalPreadditive := inferInstance

/-- The trivial component of the parity grading consists of the representations on which the
non-trivial element `-1` of the group acts trivially. -/
theorem trivialComponent_parityGrading_iff (h2 : (2 : k) ≠ 0) (V : FDRep k ℤˣ) :
    (parityGrading k h2).trivialComponent V ↔ ∀ v : V, V.ρ (-1) v = v := by
  refine forall_congr' fun v => ?_
  rw [RepParity.signChar_one, one_smul]

/-- Some non-zero representation, on which `-1` acts by `-1`, is not in the trivial component of
the parity grading. -/
theorem exists_not_trivialComponent_parityGrading (h2 : (2 : k) ≠ 0) :
    ∃ V : FDRep k ℤˣ, (∀ v : V, V.ρ (-1) v = -v) ∧ ¬ IsZero V ∧
      ¬ (parityGrading k h2).trivialComponent V := by
  obtain ⟨V, hV, h0⟩ := RepParity.exists_parity_not_isZero k (-1)
  refine ⟨V, fun v => ?_, h0, not_trivialComponent_of_component (parityGrading k h2)
    (by decide) hV h0⟩
  rw [hV v, RepParity.signChar_neg_one, neg_smul, one_smul]

/-- The trivial component of the parity grading is tensor equivalent to the vector spaces: the
representations of the group with two elements are an extension of the vector spaces. -/
theorem isTensorEquivalent_vec_trivialComponent_parityGrading (h2 : (2 : k) ≠ 0) :
    haveI := isMonoidal_trivialComponent (parityGrading k h2)
    IsTensorEquivalent k (FGModuleCat.{u} k)
      (parityGrading k h2).trivialComponent.FullSubcategory := by
  have := isMonoidal_trivialComponent (parityGrading k h2)
  exact RepParity.isTensorEquivalent_vec_even k

/-- For the rational representations of the group with two elements, the trivial component of
the parity grading consists of the representations on which `-1` acts trivially. -/
theorem trivialComponent_parityGrading_rat_iff (V : FDRep ℚ ℤˣ) :
    (parityGrading ℚ two_ne_zero).trivialComponent V ↔ ∀ v : V, V.ρ (-1) v = v :=
  trivialComponent_parityGrading_iff ℚ two_ne_zero V

end Parity

section Pointed

variable (k : Type w) [CommRing k] [Nontrivial k] (G : Type u) [Group G]

/-- The grading of the skeletal pointed category of a group `G` by `G`: the object of label `g`
has degree `g`. -/
def pointedGrading : Grading G (PointedSkel k G) where
  component := GradedFamily.pointedFamily k G
  tensor_mem := GradedFamily.pointedFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.pointedFamily_eq_zero_of_ne
  unit_mem := GradedFamily.pointedFamily_unit_mem
  exists_decomposition := GradedFamily.pointedFamily_exists_decomposition
  biproduct_mem := GradedFamily.pointedFamily_biproduct_mem
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.pointedFamily_biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ GradedFamily.pointedFamily_biproduct_mem
      GradedFamily.pointedFamily_eq_zero_of_ne GradedFamily.pointedFamily_exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ GradedFamily.pointedFamily_biproduct_mem
      GradedFamily.pointedFamily_eq_zero_of_ne GradedFamily.pointedFamily_exists_decomposition
  monoidalPreadditive := inferInstance

/-- The trivial component of the grading of the pointed category of `G` consists of the object
with label `1`. -/
theorem trivialComponent_pointedGrading_iff (X : PointedSkel k G) :
    (pointedGrading k G).trivialComponent X ↔ X.as = 1 :=
  Iff.rfl

end Pointed

section GroupGrading

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- A grading given as a `GroupGrading` is a grading with the same components, and its trivial
component `GroupGrading.trivialComponent` is the trivial component of that grading. -/
theorem trivialComponent_toGrading (γ : MonoidalCategory.GroupGrading G C) :
    γ.toGrading.trivialComponent = γ.trivialComponent :=
  rfl

/-- For a `GroupGrading` with the components of the grading `γ`, the trivial components
agree. -/
theorem trivialComponent_eq_of_component_eq (γ : Grading G C)
    (γ' : MonoidalCategory.GroupGrading G C) (h : γ'.component = γ.component) :
    γ.trivialComponent = γ'.trivialComponent :=
  (congrFun h 1).symm

/-- A subcategory of which the category is an extension by `G` in the sense of
`IsGradedExtension` is the trivial component of a grading by `G`. -/
theorem exists_trivialComponent_eq_of_isGradedExtension {D : ObjectProperty C}
    (h : MonoidalCategory.IsGradedExtension G D) : ∃ γ : Grading G C, γ.trivialComponent = D := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨γ.toGrading, rfl⟩

end GroupGrading

end TrivialComponentSanity

end TensorCat
