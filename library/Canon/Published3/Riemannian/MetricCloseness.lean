/-
Closeness of Riemannian metrics with their derivatives.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.TensorInner
import Canon.Riemannian.Pinched

/-!
# Closeness of Riemannian metrics

Two Riemannian metrics on the same manifold are close in the `Cᵏ` topology when their difference and
its covariant derivatives up to the order `k` are small, with respect to one of them.

* `Published3.Riemannian.metricDifferenceSqAt h g k x`: the squared size of the difference `g - h`
  and its derivatives up to the order `k` at the point `x`.
* `Published3.Riemannian.IsMetricWithin h g s k ε`: on the set `s` the metric `g` is within `ε` of
  `h` in the `Cᵏ` topology.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The components of the difference `g - h` of two Riemannian metrics in the chart `e`. -/
noncomputable def metricDifference
    (h g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : CovariantTensor n 2 := fun I y =>
  (chartMetric g.inner e y - chartMetric h.inner e y)
    (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The squared size `|g - h|² + |∇(g - h)|² + ⋯ + |∇ᵏ(g - h)|²` at the point `x` of the difference
of two Riemannian metrics and its covariant derivatives, where `∇` is the Levi-Civita connection of
`h` and the norms are those of `h`. As `∇h = 0`, the derivatives are those of `g`. The number is
computed in the preferred chart at `x`; every chart gives the same.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 2) -/
noncomputable def metricDifferenceSqAt
    (h g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (k : ℕ) (x : M) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    tensorNormSq (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (iteratedCovariantDerivative (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
        (metricDifference h g (chartAt (EuclideanSpace ℝ (Fin n)) x)) j)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x)

/-- On the subset `s` of the manifold the metric `g` is **within `ε` of the metric `h` in the `Cᵏ`
topology**: the supremum over `s` of `|g - h|² + |∇g|² + ⋯ + |∇ᵏg|²` is less than `ε²`, where `∇`
and the norms are those of `h`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 2) -/
def IsMetricWithin
    (h g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (s : Set M) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ δ ∈ Set.Ico 0 ε, ∀ x ∈ s, metricDifferenceSqAt h g k x ≤ δ ^ 2

end Published3.Riemannian
