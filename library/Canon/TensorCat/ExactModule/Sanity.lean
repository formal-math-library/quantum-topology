/-
Tests for exact module categories.
-/
import Canon.TensorCat.ExactModule
import Canon.TensorCat.ModuleCategory.Sanity
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Tests for exact module categories

* The notion is the class `TensorCat.IsExactModuleCategory` (`iff_isExactModuleCategory`).
* Examples: a multitensor category is exact over itself; the finite-dimensional vector spaces
  are exact over the graded vector spaces of a finite group; a semisimple module category is
  exact.
* Non-examples: the finitely generated modules over the dual numbers are a module category
  over the finite-dimensional vector spaces that is not exact, and they are not exact over
  themselves; all vector spaces are not exact over themselves, although the tensor product of
  any two of them is projective, because they are not a module category.
* Properties: an exact module category over a category with enough projectives has enough
  projectives; over a category with projective unit object all its objects are projective; a
  module category over the finite-dimensional vector spaces is exact exactly when all its
  objects are projective.
-/

namespace TensorCat

namespace ExactModuleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

section General

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Example. A multitensor category is an exact module category over itself: the tensor
product of a projective object with any object is projective. -/
theorem regular [IsMultitensor k C] : IsExactModule k C C :=
  haveI := ModuleCategorySanity.isExactModuleCategory_regular k C
  ⟨inferInstance, IsExactModuleCategory.projective_actionObj k⟩

variable {C} (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- Property. Being an exact module category is the class
`TensorCat.IsExactModuleCategory`. -/
theorem iff_isExactModuleCategory : IsExactModule k C M ↔ IsExactModuleCategory k C M :=
  (ModuleCategorySanity.isExactModuleCategory_iff k).symm

variable {M}

/-- Example. A semisimple module category is exact: every object of a semisimple abelian
category is projective. -/
theorem of_isSemisimple [IsModuleCategory k C M] [IsSemisimple M] : IsExactModule k C M :=
  (iff_isExactModuleCategory k M).2 (ModuleCategorySanity.isExactModuleCategory_of_isSemisimple k)

/-- Property. An exact module category over a category with enough projectives has enough
projectives: if `P` is projective with an epimorphism onto the unit object, then `P ⊙ₗ m` is
projective with an epimorphism onto `m`. -/
theorem enoughProjectives (h : IsExactModule k C M) [EnoughProjectives C] :
    EnoughProjectives M :=
  haveI := (iff_isExactModuleCategory k M).1 h
  ModuleCategorySanity.enoughProjectives_of_isExactModuleCategory k (C := C)

/-- Property. In an exact module category over a category whose unit object is projective,
every object is projective. -/
theorem projective_of_projective_unit (h : IsExactModule k C M) (hu : Projective (𝟙_ C))
    (m : M) : Projective m :=
  haveI := (iff_isExactModuleCategory k M).1 h
  ModuleCategorySanity.projective_of_projective_unit k hu m

end General

section Examples

/-- Example. The finite-dimensional rational vector spaces form an exact module category over
themselves. -/
theorem fgModuleCat_rat : IsExactModule ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  (iff_isExactModuleCategory ℚ _).2 ModuleCategorySanity.isExactModuleCategory_fgModuleCat_rat

/-- Example. For a finite group `G`, the finite-dimensional vector spaces carry an action of
the `G`-graded vector spaces for which they are an exact module category. -/
theorem exists_vecG (k : Type u) [Field k] (G : Type u) [Group G] [Finite G] :
    ∃ _ : MonoidalLeftAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k),
      IsExactModule k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) := by
  obtain ⟨act, h⟩ := ModuleCategorySanity.exists_isExactModuleCategory_vecG k G
  exact ⟨act, (iff_isExactModuleCategory k _).2 h⟩

/-- Value. A module category over the finite-dimensional vector spaces is exact exactly when
all its objects are projective. -/
theorem fgModuleCat_iff (k : Type u) [Field k] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction (FGModuleCat.{u} k) M]
    [IsModuleCategory k (FGModuleCat.{u} k) M] :
    IsExactModule k (FGModuleCat.{u} k) M ↔ ∀ m : M, Projective m :=
  (iff_isExactModuleCategory k M).trans (ModuleCategorySanity.isExactModuleCategory_fgModuleCat_iff k)

/-- Non-example. The finitely generated modules over the rational dual numbers carry an action
of the finite-dimensional rational vector spaces for which they are a module category, but not
an exact one: the module `(ε)` is not projective. -/
theorem exists_isModuleCategory_not :
    ∃ _ : MonoidalLeftAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)),
      IsModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)) ∧
        ¬ IsExactModule ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)) := by
  obtain ⟨act, h1, h2⟩ := ModuleCategorySanity.exists_isModuleCategory_not_isExactModuleCategory
  exact ⟨act, h1, fun h => h2 ((iff_isExactModuleCategory ℚ _).1 h)⟩

/-- Non-example. The finitely generated modules over the rational dual numbers do not form an
exact module category over themselves. -/
theorem not_dualNumber_rat :
    ¬ IsExactModule ℚ (FGModuleCat.{0} (DualNumber ℚ)) (FGModuleCat.{0} (DualNumber ℚ)) :=
  fun h => ModuleCategorySanity.not_isExactModuleCategory_dualNumber_rat
    ((iff_isExactModuleCategory ℚ _).1 h)

/-- Non-example. All rational vector spaces do not form an exact module category over
themselves, although the tensor product of any two of them is projective: they are not locally
finite, so they are not a module category. -/
theorem not_moduleCat_rat :
    (∀ V W : ModuleCat.{0} ℚ, Projective (V ⊙ₗ W)) ∧
      ¬ IsExactModule ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  ⟨fun V W => ModuleCat.projective_of_free
      (Module.Free.chooseBasis ℚ (V ⊙ₗ W : ModuleCat.{0} ℚ)),
    fun h => ModuleCategorySanity.not_isExactModuleCategory_moduleCat_rat
      ((iff_isExactModuleCategory ℚ _).1 h)⟩

end Examples

end ExactModuleSanity

end TensorCat
