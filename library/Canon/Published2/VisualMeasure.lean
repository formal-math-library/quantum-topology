/-
The visual measures on the sphere at infinity of hyperbolic space.
-/
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Published2.KleinModel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Visual measures

From a point of hyperbolic space one sees the whole sphere at infinity, each of its points in one
direction. The visual measure at the point measures a part of the sphere by the solid angle under
which it appears.

## Main definitions

* `Published2.VisualMeasure.visualMeasure x`: the visual measure at the point `x` of the hyperboloid
  model.
* `Published2.VisualMeasure.harmonicMeasure x`: the same measure, normalised to total mass one.
-/

open MeasureTheory

noncomputable section

namespace Published2.VisualMeasure

variable {n : ℕ}

/-- The **visual measure** at a point `x` of hyperbolic `n`-space, a measure on the sphere at
infinity. Every point at infinity is the end of one ray from `x`, and a set of such points has the
measure of the set of directions, unit tangent vectors at `x`, in which their rays leave `x`.

In the hyperboloid model the ray in the direction `v` ends at the line of the light cone through
`x + v`. The directions at the point `(1, 0, …, 0)` are the vectors `(0, ξ)` for the unit vectors
`ξ` of `ℝⁿ`, and they are carried to `x` by the parallel transport along the geodesic.

See more: thurston-gt3m-notes p.195 ; thurston-gt3m-notes p.303 ; entries p.12874
Convention: `x` lies on the sheet `x₀ > 0` of the hyperboloid; the total mass is the area of the unit sphere of `ℝⁿ`. -/
def visualMeasure (x : Fin (n + 1) → ℝ) : Measure (KleinModel.idealSphere n) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map fun ξ =>
    KleinModel.centralProjection
      (x + Hyperboloid.parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ.1))).comap (↑)

/-- The **harmonic measure** at a point `x` of hyperbolic `n`-space: the visual measure at `x`,
divided by its total mass.

See more: thurston-gt3m-notes p.195 ; entries p.9054
Convention: `x` lies on the sheet `x₀ > 0` of the hyperboloid. -/
def harmonicMeasure (x : Fin (n + 1) → ℝ) : Measure (KleinModel.idealSphere n) :=
  (visualMeasure x Set.univ)⁻¹ • visualMeasure x

end Published2.VisualMeasure
