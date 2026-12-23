/-
The orientation of the interior of an oriented manifold with boundary.
-/
import Canon.Published2.ManifoldOrientation.Induced
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The orientation of the interior

The interior of a manifold with boundary is an open subset and a manifold without boundary.  An
orientation of the manifold gives one of the interior.

## Main definition

* `Published2.ManifoldOrientation.interior o`: the orientation of the interior.
-/

open scoped Manifold

noncomputable section

namespace Published2.ManifoldOrientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientation that the interior of an oriented manifold `M` with boundary inherits: the
interior is an open subset of `M`, and the orientation `o` of `M` is pulled back along the
inclusion, whose differential at an interior point is the identity of the tangent space.  For a
bordism it orients the manifold that is left when both ends are removed.

See more: standard textbooks -/
def interior (o : Manifold.Orientation I M) :
    Manifold.Orientation I (⟨I.interior M, I.isOpen_interior one_ne_zero⟩ :
      TopologicalSpace.Opens M) :=
  restrict o _

end Published2.ManifoldOrientation
