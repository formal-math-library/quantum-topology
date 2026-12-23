/-
The left-invariant orientations of a Lie group.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Links2.LieGroup.InvariantField

/-!
# Left-invariant orientations of a Lie group

An orientation of the Lie algebra of a Lie group, which is the tangent space at the identity, is
carried to every tangent space by the differentials of the left translations.  The result is an
orientation of the group, the only one that the left translations preserve and that has the given
value at the identity.

## Main definitions

* `Published2.LieGroup.leftInvariantOrientation o`: the left-invariant orientation with the value
  `o` at the identity.
-/

open scoped Manifold
open Module

noncomputable section

namespace Published2.LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- The **left-invariant orientation** of a Lie group `G` that is given at the identity by the
orientation `o` of the Lie algebra: the tangent space at `g` carries the image of `o` under the
differential at the identity of the left translation `x ↦ g * x`.

See more: standard textbooks
Convention: the multiplication and the inversion of `G` need only be of class `C¹`, where the standard definition takes smooth ones; a group of dimension zero is covered, and there the orientation is the same sign at every point. -/
def leftInvariantOrientation
    (o : _root_.Orientation ℝ (GroupLieAlgebra I G) (Fin (finrank ℝ E))) :
    Manifold.Orientation I G where
  toFun g := _root_.Orientation.map (Fin (finrank ℝ E)) (translationEquiv g) o
  locally_const g₀ := by
    let b : Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G) := finBasis ℝ E
    have hb : ∀ i, Continuous fun g : G =>
        (⟨g, b.map (translationEquiv g) i⟩ : Bundle.TotalSpace E (TangentSpace I : G → Type _)) :=
      fun i => continuous_mulInvariantVectorField (b i)
    filter_upwards [Manifold.Orientation.eventually_map_frame_orientation rfl
      (fun g => b.map (translationEquiv g)) hb g₀] with g hg
    obtain ⟨A, hA, h⟩ := hg
    refine ⟨A, hA, ?_⟩
    simp only [finCongr_refl, Basis.reindex_refl, Basis.orientation_map] at h
    rcases b.orientation_eq_or_eq_neg o with ho | ho
    · rw [ho]
      exact h
    · rw [ho]
      simp only [_root_.Orientation.map_neg, h]

end Published2.LieGroup
