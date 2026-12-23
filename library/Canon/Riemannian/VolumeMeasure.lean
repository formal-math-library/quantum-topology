/-
The volume measure of a Riemannian metric.
-/
import Canon.Riemannian.Volume

/-!
# The volume measure of a Riemannian metric

In a chart the volume element of a Riemannian metric is `√(det g_ij(y)) dy`. These local measures
agree where charts overlap and glue to a Borel measure on the manifold.

* `Riemannian.volumeMeasure g`: the Riemannian measure of `g`, used for volumes of subsets and for
  integrals against the volume element.
-/

open scoped Manifold ContDiff ENNReal
open Bundle MeasureTheory

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]

/-- The volume element of `g` in the chart `e`, carried to `M`: Lebesgue measure on the target of
`e` with the density `√(det g_ij)`, pushed forward by `e.symm`. -/
noncomputable def chartVolumeMeasure
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Measure M :=
  ((volume.withDensity (chartVolumeDensity g e)).restrict e.target).map e.symm

/-- The volume measure of the Riemannian metric `g`: the least measure on the Borel sets of `M`
that is at least the measure `√(det g_ij) dy` of each chart of the atlas. The measures of two
charts agree on their overlap, so this measure is equal to each of them inside the domain of its
chart; on a second countable manifold its total mass is `Riemannian.volume g`.

See more: standard textbooks
Convention: the volume element √(det g_ij) dy, with no orientation, as a measure on Borel sets, obtained as the supremum of the measures of the charts of the atlas; in dimension 0 each point has volume 1. -/
protected noncomputable def volumeMeasure [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : Measure M :=
  ⨆ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, chartVolumeMeasure g e

end Riemannian
