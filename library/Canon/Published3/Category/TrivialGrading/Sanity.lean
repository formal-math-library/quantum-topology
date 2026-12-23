/-
Tests of trivial gradings.
-/
import Canon.Published3.Category.TrivialGrading
import Canon.TensorCat.FusionGrading.Sanity
import Canon.TensorCat.TrivialComponent.Sanity

/-!
# Trivial gradings: tests

A grading of a fusion category is trivial when every simple object has degree `1`.  The vector
spaces have only trivial gradings; the representations of the group with two elements have one which
is not trivial, and the grading of the pointed category of a group by this group is trivial for the
trivial group alone.

## Main results

* `Published3.isTrivialGrading_iff_simple`: it is enough that the simple objects have degree `1`.
* `Published3.isTrivialGrading_fgModuleCat`: the gradings of the vector spaces are trivial.
* `Published3.exists_not_isTrivialGrading`: a grading that is not trivial.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.TrivialComponentSanity TensorCat.FusionGradingSanity

universe w' w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A grading is trivial when every object has degree `1`. -/
theorem isTrivialGrading_iff (γ : Grading G C) : IsTrivialGrading γ ↔ ∀ X, γ.component 1 X := by
  refine ⟨fun h X => ?_, fun h => funext fun X => eq_true (h X)⟩
  exact (congrFun h X).mpr _root_.trivial

/-- A grading is trivial exactly when all its components other than `C_1` are zero. -/
theorem isTrivialGrading_iff_isZero (γ : Grading G C) :
    IsTrivialGrading γ ↔ ∀ g, g ≠ 1 → ∀ X, γ.component g X → IsZero X := by
  rw [isTrivialGrading_iff]
  refine ⟨fun h g hg X hX => γ.isZero_of_mem_of_mem hg hX (h X), fun h X => ?_⟩
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem 1 b hb fun i => ?_)
  by_cases hi : g i = 1
  · exact hi ▸ hY i
  · exact γ.of_isZero 1 (h _ hi _ (hY i))

/-- A trivial grading is faithful only for the trivial group. -/
theorem subsingleton_of_isFaithful {γ : Grading G C} (h : IsTrivialGrading γ) (h' : γ.IsFaithful) :
    Subsingleton G := by
  refine subsingleton_of_forall_eq 1 fun g => by_contra fun hg => ?_
  obtain ⟨X, hX, h0⟩ := h' g
  exact h0 ((isTrivialGrading_iff_isZero γ).1 h g hg X hX)

/-- This is the library's `GroupGrading.IsTrivial` of gradings given as a `GroupGrading`. -/
theorem isTrivialGrading_toGrading_iff [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (γ : MonoidalCategory.GroupGrading G C) : IsTrivialGrading γ.toGrading ↔ γ.IsTrivial :=
  Iff.rfl

end General

section Fusion

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The grading of a fusion category given by degrees of the simple objects is trivial when all
these degrees are `1`. -/
theorem isTrivialGrading_iff_deg (γ : FusionGrading k G C) :
    IsTrivialGrading (toGrading γ) ↔ ∀ a, γ.deg a = 1 :=
  (isTrivialGrading_iff _).trans (deg_eq_one_iff_component_one γ).symm

include k in
/-- **A grading of a fusion category is trivial when every simple object has degree `1`.** -/
theorem isTrivialGrading_iff_simple (γ : Grading G C) :
    IsTrivialGrading γ ↔ ∀ (X : C) [Simple X], γ.component 1 X := by
  rw [isTrivialGrading_iff]
  refine ⟨fun h X _ => h X, fun h X => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  exact γ.of_iso e.symm (γ.biproduct_mem 1 b hb fun i => have := hS i; h (S i))

end Fusion

section Examples

attribute [local instance] fgModuleCat_isFusion in
/-- Every grading of the vector spaces is trivial. -/
theorem isTrivialGrading_fgModuleCat (γ : Grading ℤˣ (FGModuleCat.{0} ℚ)) : IsTrivialGrading γ :=
  (isTrivialGrading_iff_simple ℚ γ).2 fun X _ =>
    (ofGrading_deg_iff ℚ γ X 1).1 (deg_eq_one_fgModuleCat ℚ (ofGrading ℚ γ) _)

/-- The grading of the representations of the group with two elements by their parity is not
trivial. -/
theorem exists_not_isTrivialGrading : ∃ γ : Grading ℤˣ (FDRep ℚ ℤˣ), ¬ IsTrivialGrading γ := by
  obtain ⟨V, -, -, hV⟩ := exists_not_trivialComponent_parityGrading ℚ two_ne_zero
  exact ⟨parityGrading ℚ two_ne_zero, fun h => hV ((isTrivialGrading_iff _).1 h V)⟩

/-- The grading of the pointed category of `G` by `G` is trivial only for the trivial group. -/
theorem isTrivialGrading_pointedGrading_iff (k : Type w) [CommRing k] [Nontrivial k] (G : Type u)
    [Group G] : IsTrivialGrading (pointedGrading k G) ↔ Subsingleton G := by
  rw [isTrivialGrading_iff]
  exact ⟨fun h => subsingleton_of_forall_eq 1 fun g => h ⟨g⟩, fun _ X => Subsingleton.elim _ _⟩

end Examples

end Published3
