/-
Manifolds that admit a complete Riemannian metric with sectional curvatures in a given set.
-/
import Canon.Riemannian.Curvature
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Complete metrics with prescribed sectional curvatures

* `Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g e`: the coordinate expression of
  a metric `g` on a manifold in a chart `e`, a function on the model space.
* `Riemannian.AdmitsCompleteMetricWithCurvatureIn n X K`: the topological space `X` is an
  `n`-manifold that carries a complete smooth Riemannian metric all of whose sectional curvatures
  lie in the set `K`. With `K = {-1}` these are the complete hyperbolic metrics, with
  `K = Set.Iio 0` the complete metrics of negative curvature, and with
  `K = Set.Icc (-1 - ε) (-1 + ε)` the complete metrics pinched near `-1`.
-/

open scoped Manifold ContDiff

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The coordinate expression in a chart `e` of a metric `g` on a manifold `M` modelled on the
normed space `E`: at a point `y` of the model space it is the bilinear form
`(u, v) ↦ g_x(A u, A v)`, where `x = e.symm y` and `A` is the derivative of `e.symm` at `y`.
This is the pull-back of `g` by `e.symm`; it is meaningful for `y` in the target of `e`. -/
noncomputable def AdmitsCompleteMetricWithCurvatureIn.chartMetric
    (g : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
  let B : E →L[ℝ] E →L[ℝ] ℝ := g (e.symm y)
  B.bilinearComp A A

/-- The topological space `X` admits a complete Riemannian metric all of whose sectional
curvatures lie in the set `K`: `X` is Hausdorff and second countable, and it has a smooth
structure of manifold of dimension `n` (an atlas with values in `EuclideanSpace ℝ (Fin n)`)
and a smooth Riemannian metric `g` on its tangent bundle such that `g` is complete and, in each
chart of the atlas, at each point of the chart and for each pair `u`, `v` of linearly
independent vectors, the sectional curvature of the coordinate expression of `g` lies in `K`.

In dimensions `0` and `1` there are no planes and the condition on `K` is empty.

See more: thurston-gt3m-notes p.133 ; purcell-hyperbolic-knot-theory p.280
Convention: the manifold and the metric are smooth, of a given dimension n, Hausdorff and second countable; the sectional curvatures are asked to lie in an arbitrary set K of reals, the source's case being an interval around −1, and are computed in the charts of the atlas on linearly independent pairs. -/
def AdmitsCompleteMetricWithCurvatureIn (n : ℕ) (X : Type*) [TopologicalSpace X]
    (K : Set ℝ) : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X => TangentSpace (𝓡 n) x)),
    IsComplete g ∧
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X, ∀ y ∈ e.target,
      ∀ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
        sectionalCurvature (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) y u v ∈ K

end Riemannian
