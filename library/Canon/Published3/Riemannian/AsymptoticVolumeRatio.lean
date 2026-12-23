/-
The asymptotic volume ratio of a Riemannian manifold.
-/
import Canon.Riemannian.Ball
import Canon.Riemannian.VolumeMeasure
import Mathlib.Order.LiminfLimsup

/-!
# The asymptotic volume ratio

* `Published3.Riemannian.asymptoticVolumeRatio g x`: the volume of large balls of a Riemannian
  metric, compared with the power of the radius that is the dimension.
-/

open scoped Manifold ContDiff ENNReal
open Bundle

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **asymptotic volume ratio** of the Riemannian metric `g` on the `n`-manifold `M`: the limit,
as the radius `r` tends to infinity, of the volume of the geodesic ball of radius `r` about the
point `x`, divided by `rⁿ`. On a connected manifold it does not depend on `x`.

See more: standard notion (Perelman, The entropy formula for the Ricci flow and its geometric applications, 11.4)
Convention: the lower limit is taken, which is defined for every metric; for a complete metric of nonnegative curvature the quotient does not increase with r, so it is the limit. There is no division by the volume of the Euclidean unit ball. -/
noncomputable def asymptoticVolumeRatio
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) : ℝ≥0∞ :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  Filter.liminf (fun r : ℝ => _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) /
    ENNReal.ofReal (r ^ n)) Filter.atTop

end Published3.Riemannian
