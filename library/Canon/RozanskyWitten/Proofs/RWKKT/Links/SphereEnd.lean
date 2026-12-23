/-
The end of three-space at the pole of the three-sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The end of three-space in the three-sphere

Three-space is the complement of the pole in the three-sphere, by the inverse stereographic
projection.

* `ConjectureProofs.RWKKT.sphereEnd`: a parametrisation of the sphere near the pole.
-/

noncomputable section

namespace ConjectureProofs.RWKKT

open Classical in
/-- The parametrisation of a neighbourhood of the pole by the inverted coordinates. -/
def sphereEnd (w : EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if w = 0 then ⟨EuclideanSpace.single 3 1, by simp⟩
  else Knot.stereoInv (EuclideanGeometry.inversion 0 1 w)

end ConjectureProofs.RWKKT

end
