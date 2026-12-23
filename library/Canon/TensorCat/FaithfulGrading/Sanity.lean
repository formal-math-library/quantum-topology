import Canon.TensorCat.FaithfulGrading
import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.TensorCat.Graded.Sanity

/-!
# Tests for `TensorCat.Grading.HasNonzeroComponents`

The condition is `TensorCat.Grading.IsFaithful`: every component contains a non-zero object.
The parity grading of the representations of the group with two elements and the grading of the
pointed category of a group by that group are faithful. The grading concentrated in degree `1`
is not faithful for a non-trivial group, and the vector spaces have no faithful grading by a
non-trivial group at all. In a faithful grading different degrees have different components,
and every grading by the trivial group of a category with a non-zero object is faithful.
-/

namespace TensorCat.FaithfulGradingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ u₁ u

section General

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- No component is zero exactly when every component contains a non-zero object, the
condition `TensorCat.Grading.IsFaithful`. -/
theorem hasNonzeroComponents_iff_isFaithful (γ : Grading G C) :
    γ.HasNonzeroComponents ↔ γ.IsFaithful := by
  constructor
  · intro h g
    by_contra hg
    exact h g fun X hX => by
      by_contra hX0
      exact hg ⟨X, hX, hX0⟩
  · intro h g hg
    obtain ⟨X, hX, hX0⟩ := h g
    exact hX0 (hg X hX)

/-- In a faithful grading different degrees have different components. -/
theorem component_injective_of_hasNonzeroComponents (γ : Grading G C) :
    γ.HasNonzeroComponents → Function.Injective γ.component :=
  fun h => GradedSanity.component_injective_of_isFaithful γ
    ((hasNonzeroComponents_iff_isFaithful γ).1 h)

/-- In a faithful grading, for two different degrees there are non-zero homogeneous objects of
these degrees that are not isomorphic. -/
theorem exists_not_iso_of_hasNonzeroComponents (γ : Grading G C) {g h : G} :
    γ.HasNonzeroComponents → g ≠ h →
      ∃ X Y : C, γ.component g X ∧ γ.component h Y ∧ ¬ IsZero X ∧ ¬ IsZero Y ∧
        IsEmpty (X ≅ Y) := by
  intro hγ hgh
  obtain ⟨X, Y, hX, hY, hX0, hY0, -, hiso⟩ :=
    GradedSanity.exists_not_iso_of_isFaithful γ ((hasNonzeroComponents_iff_isFaithful γ).1 hγ) hgh
  exact ⟨X, Y, hX, hY, hX0, hY0, hiso⟩

/-- Every grading by the trivial group of a category with a non-zero object is faithful. -/
theorem hasNonzeroComponents_of_subsingleton [Subsingleton G] (γ : Grading G C) {X : C} :
    ¬ IsZero X → γ.HasNonzeroComponents :=
  fun hX => (hasNonzeroComponents_iff_isFaithful γ).2 (GradedSanity.isFaithful_of_subsingleton γ hX)

end General

/-- The grading with all objects in degree `1` is not faithful when the group is not
trivial: its other components contain only zero objects. -/
theorem not_hasNonzeroComponents_trivialGrading (G : Type w) [Group G] [Nontrivial G]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : ¬ (GradedSanity.trivialGrading G C).HasNonzeroComponents :=
  fun h => GradedSanity.trivialGrading_not_isFaithful G C
    ((hasNonzeroComponents_iff_isFaithful _).1 h)

/-- The parity grading of the representations of the group with two elements, even
representations in degree `1` and odd ones in degree `-1`, is faithful. -/
theorem hasNonzeroComponents_parityGrading (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    (GradedSanity.parityGrading k h2).HasNonzeroComponents :=
  (hasNonzeroComponents_iff_isFaithful _).2 (GradedSanity.parityGrading_isFaithful k h2)

/-- The grading of the pointed category of a group `G` by `G` is faithful. -/
theorem hasNonzeroComponents_pointedGrading (k : Type w) [CommRing k] [Nontrivial k]
    (G : Type u) [Group G] : (GradedSanity.pointedGrading k G).HasNonzeroComponents :=
  (hasNonzeroComponents_iff_isFaithful _).2 (GradedSanity.pointedGrading_isFaithful k G)

/-- The vector spaces have no faithful grading by a non-trivial group. -/
theorem not_hasNonzeroComponents_fgModuleCat (k : Type u) [Field k] (G : Type w) [Group G]
    [Nontrivial G] (γ : Grading G (FGModuleCat.{u} k)) : ¬ γ.HasNonzeroComponents :=
  fun h => GradedSanity.not_isFaithful_fgModuleCat k G γ
    ((hasNonzeroComponents_iff_isFaithful γ).1 h)

/-- No grading of the rational vector spaces by the group with two elements is faithful. -/
theorem not_hasNonzeroComponents_fgModuleCat_rat (γ : Grading ℤˣ (FGModuleCat.{0} ℚ)) :
    ¬ γ.HasNonzeroComponents :=
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  not_hasNonzeroComponents_fgModuleCat ℚ ℤˣ γ

/-! ### Gradings as `CategoryTheory.MonoidalCategory.GroupGrading`

The structure `CategoryTheory.MonoidalCategory.GroupGrading` also records a grading by its
components, and `GroupGrading.IsFaithful` asks for a non-zero object in every component. -/

section GroupGrading

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- A `GroupGrading` with the components of the grading `γ` is faithful exactly when no
component of `γ` is zero. -/
theorem hasNonzeroComponents_iff_groupGrading_isFaithful (γ : Grading G C)
    (γ' : MonoidalCategory.GroupGrading G C) (h : γ'.component = γ.component) :
    γ.HasNonzeroComponents ↔ γ'.IsFaithful := by
  unfold Grading.HasNonzeroComponents MonoidalCategory.GroupGrading.IsFaithful
  rw [h]
  exact forall_congr' fun g => by simp only [not_forall, exists_prop]

end GroupGrading

end TensorCat.FaithfulGradingSanity
