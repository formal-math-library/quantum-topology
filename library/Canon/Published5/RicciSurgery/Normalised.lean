/-
Normalised Riemannian metrics on three-manifolds.
-/
import Canon.Published5.RicciSurgery.SectionalCurvatures
import Canon.Riemannian.Ball
import Canon.Riemannian.VolumeMeasure

/-!
# Normalised metrics

* `Published5.RicciSurgery.IsNormalised g`: the metric `g` on a three-manifold is normalised, as the
  metrics are with which a Ricci flow with surgery starts.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

namespace Published5.RicciSurgery

/-- The Riemannian metric `g` on a three-manifold is normalised: its sectional curvatures lie
between `-1` and `1`, and every ball of radius one has at least half the volume of the unit ball in
`ℝ³`.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 5.1
Convention: the manifold is not asked to be closed or orientable. -/
structure IsNormalised {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] (g : RiemannianMetric 3 M) : Prop where
  /-- The sectional curvatures lie between `-1` and `1`. -/
  subset_Icc (x : M) : sectionalCurvatures g x ⊆ Icc (-1) 1
  /-- The unit balls have at least half the Euclidean volume. -/
  le_volumeMeasure (x : M) : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / 2 ≤
    Riemannian.volumeMeasure g (Riemannian.ball g x 1)

end Published5.RicciSurgery
