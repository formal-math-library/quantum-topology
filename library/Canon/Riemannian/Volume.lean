/-
The volume of a Riemannian manifold.
-/
import Canon.Riemannian.Pinched
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a Riemannian manifold

In a chart with coordinates `y` a Riemannian metric with coefficients `g_ij` has the volume
element `√(det g_ij(y)) dy`.

* `Riemannian.chartVolumeDensity g e`: this density in the chart `e`.
* `Riemannian.volume g`: the total volume of the metric, the supremum over finite families of
  pairwise disjoint pieces, each measurable in one chart, of the sums of their volumes.
-/

open scoped Manifold ContDiff ENNReal
open Bundle MeasureTheory

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The density `√(det g_ij)` of the volume element of a metric `g` in the coordinates of the
chart `e`, with `g_ij` the values of the coordinate expression of `g` on the standard basis. -/
noncomputable def chartVolumeDensity
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    ℝ≥0∞ :=
  ENNReal.ofReal <| Real.sqrt <| Matrix.det <| Matrix.of fun i j : Fin n =>
    AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The total volume of the Riemannian metric `g` on `M`, an element of `[0, ∞]`. For every
finite family of pieces, the `i`-th being given by a measurable subset `A i` of the target of a
chart `e i`, such that the pieces `(e i)⁻¹ (A i)` of `M` are pairwise disjoint, add the integrals
of `√(det g_ij)` over the sets `A i`; the volume is the supremum of these sums. On a second
countable manifold it is the integral of the Riemannian volume element over `M`.

See more: standard textbooks
See more: purcell-hyperbolic-knot-theory p.106
Convention: only the total volume is defined, with no orientation and no choice of a partition of unity, as the supremum of the volumes of finitely many disjoint pieces measured in charts of the atlas; in dimension 0 each point has volume 1. -/
protected noncomputable def volume
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (e : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (A : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (_ : ∀ i, e i ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (_ : ∀ i, MeasurableSet (A i) ∧ A i ⊆ (e i).target)
    (_ : Pairwise fun i j => Disjoint ((e i).symm '' A i) ((e j).symm '' A j)),
    ∑ i, ∫⁻ y in A i, chartVolumeDensity g (e i) y

end Riemannian
