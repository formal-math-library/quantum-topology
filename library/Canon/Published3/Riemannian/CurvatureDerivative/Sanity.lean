/-
Tests for the norms of the covariant derivatives of the curvature tensor.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Links3.Riemannian.CurvatureDerivative
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Links3.Riemannian.ParallelCurvature
import Canon.Lemmas.Links3.Riemannian.TensorNaturality
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.CurvatureDerivative
import Canon.Published3.Riemannian.RiemannTensor.Sanity
import Canon.Published3.Riemannian.TensorInner.Sanity
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.Witnesses

/-!
# Tests for the covariant derivatives of the curvature tensor

* For `k = 0` the number `|∇ᵏRm|²` is the square of the norm of the curvature tensor. It is never
  negative, and multiplying the metric by `c` multiplies it by `c^{-(k+2)}`.
* For a metric of constant curvature all derivatives vanish. For the product of a surface of Gauss
  curvature `K` and a line, `|∇Rm|² = 4 |∇K|²`.
* On a manifold every chart gives the same number; the case `k = 0`, constant curvature, projective
  space, and the manifold `ℝⁿ`.
-/

namespace Published3.Riemannian

open Bundle
open scoped Manifold ContDiff
open _root_.Riemannian (IsMetricOn sectionalCurvature HasConstantCurvature warpedMetric)

section Coordinates

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The derivative of order zero is the curvature tensor itself. -/
theorem curvatureDerivNormSq_zero (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    curvatureDerivNormSq g 0 y = _root_.Riemannian.curvatureNormSq g y :=
  tensorNormSq_riemannTensor hs hp

/-- The squared norm is not negative. -/
theorem curvatureDerivNormSq_nonneg (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (k : ℕ) : 0 ≤ curvatureDerivNormSq g k y :=
  CovariantTensor.tensorNormSq_nonneg hs hp _

/-- If the metric is multiplied by `c`, then `|∇ᵏRm|²` is multiplied by `c^{-(k+2)}`. -/
theorem curvatureDerivNormSq_const_smul {c : ℝ} (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (hc : c ≠ 0) (k : ℕ) :
    curvatureDerivNormSq (fun z => c • g z) k y = (c ^ (k + 2))⁻¹ * curvatureDerivNormSq g k y := by
  have hR : ∀ I, ∀ z, iteratedCovariantDerivative (fun z => c • g z)
      (riemannTensor fun z => c • g z) k I z =
        c * iteratedCovariantDerivative g (riemannTensor g) k I z := by
    induction k with
    | zero =>
      intro I z
      simp [iteratedCovariantDerivative, riemannTensor,
        _root_.Riemannian.LeviCivita.curvature_const_smul hc]
    | succ k ih =>
      intro I z
      have h : ∀ J, iteratedCovariantDerivative (fun z => c • g z)
          (riemannTensor fun z => c • g z) k J =
            fun z => c • iteratedCovariantDerivative g (riemannTensor g) k J z :=
        fun J => funext (ih J)
      have h' := congrArg
        (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single (I 0) 1))
        (_root_.Riemannian.LeviCivita.fderiv_const_smul' c
          (iteratedCovariantDerivative g (riemannTensor g) k (Fin.tail I)) z)
      simp only [iteratedCovariantDerivative, covariantDerivative, h,
        _root_.Riemannian.LeviCivita.christoffel_const_smul hc]
      refine (congrArg (· - _) h').trans ?_
      simp only [_root_.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ← mul_sub]
  rw [curvatureDerivNormSq, curvatureDerivNormSq, tensorNormSq, tensorNormSq,
    tensorInner_const_smul hs hp hc]
  simp only [tensorInner, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  field_simp
  ring

/-- For a metric of constant sectional curvature all derivatives of the curvature tensor vanish. -/
theorem curvatureDerivNormSq_of_constant {U : Set (EuclideanSpace ℝ (Fin n))} {κ : ℝ}
    (hg : IsMetricOn g U) (hy : y ∈ U)
    (hκ : ∀ z ∈ U, ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g z u v = κ) (k : ℕ) :
    curvatureDerivNormSq g (k + 1) y = 0 := by
  simp [curvatureDerivNormSq, tensorNormSq, tensorInner,
    ParallelCurvature.iteratedCovariantDerivative_riemannTensor hg hκ k y hy]

end Coordinates

/-- The product `dr² + f(r)² dμ² + dλ²` of a surface and a line has `|∇Rm|² = 4 K'(r)²`, where
`K = -f''/f` is the Gauss curvature of the surface. -/
theorem curvatureDerivNormSq_surface_line {f : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 3 f (y 0)) (hf0 : f (y 0) ≠ 0) :
    curvatureDerivNormSq (warpedMetric f fun _ => 1) 1 y =
      4 * deriv (fun r => -(deriv (deriv f) r / f r)) (y 0) ^ 2 :=
  SurfaceTimesLine.tensorNormSq_covariantDerivative hf hf0

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Every chart of the atlas gives the same number `|∇ᵏRm|²` at a point. -/
theorem curvatureDerivNormSqAt_chart_independent
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) (k : ℕ) :
    curvatureDerivNormSqAt g k x = curvatureDerivNormSq
      (_root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) k (e x) :=
  tensorNormSq_iteratedCovariantDerivative_chartMetric g (chart_mem_atlas _ x) he
    (mem_chart_source _ x) hx k

/-- The derivative of order zero at a point of a manifold is the curvature tensor itself. -/
theorem curvatureDerivNormSqAt_zero (x : M) :
    curvatureDerivNormSqAt g 0 x = _root_.Riemannian.curvatureNorm g x ^ 2 := by
  have hg := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have h := curvatureDerivNormSq_zero (hg.symm _) (hg.pos _ hy)
  rw [_root_.Riemannian.curvatureNorm, ← h,
    Real.sq_sqrt (curvatureDerivNormSq_nonneg (hg.symm _) (hg.pos _ hy) 0)]
  rfl

/-- On a manifold of constant curvature all derivatives of the curvature tensor vanish. -/
theorem curvatureDerivNormSqAt_of_constant {κ : ℝ} (hκ : HasConstantCurvature g κ) (k : ℕ) (x : M) :
    curvatureDerivNormSqAt g (k + 1) x = 0 :=
  curvatureDerivNormSq_of_constant
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
    (fun z hz u v huv => hκ _ (chart_mem_atlas _ x) z hz u v huv) k

end Manifold

/-- Projective space of dimension `n` with the metric of the round sphere has `|Rm|² = 2 n (n - 1)`.
-/
theorem curvatureDerivNormSqAt_projective (n : ℕ) (x : FinRealProjectiveSpace n) :
    curvatureDerivNormSqAt (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n))) 0 x = 2 * n * (n - 1) := by
  set h := _root_.Riemannian.LocalModels.metric (_root_.SpaceForm.isLocalMetric_elliptic (n := n))
  have hg := _root_.Riemannian.isMetricOn_chartMetric h
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have h1 := hg.curvatureNormSq_eq (κ := 1) hy fun u v huv => by
    rw [(_root_.SpaceForm.isLocalMetric_elliptic (n := n)).sectionalCurvature_chartMetric
      (chart_mem_atlas _ _) hy]
    exact _root_.Riemannian.sectionalCurvature_centralMetric (by positivity) huv
  exact (curvatureDerivNormSq_zero (hg.symm _) (hg.pos _ hy)).trans (by rw [h1]; ring)

/-- On the manifold `ℝⁿ` the derivatives of the curvature tensor are those in coordinates. -/
theorem curvatureDerivNormSqAt_euclideanSpace {n : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    curvatureDerivNormSqAt g k x = curvatureDerivNormSq g.inner k x := by
  rw [curvatureDerivNormSqAt, IdentityChart.chartMetric_chartAt g.inner]
  rfl

end Published3.Riemannian
