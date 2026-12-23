import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The coordinates of the plane as a pair

The continuous linear map that reads off the two coordinates of a point of the Euclidean plane.

## Main declarations

* `Canon.planePair`
-/

noncomputable section

namespace Canon

/-- The coordinates of a point of the plane as a pair. -/
def planePair : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] lemma planePair_apply (v : EuclideanSpace ℝ (Fin 2)) : planePair v = (v 0, v 1) := rfl

end Canon

end
