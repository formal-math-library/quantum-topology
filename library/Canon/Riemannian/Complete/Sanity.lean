/-
Tests for complete Riemannian metrics.
-/
import Canon.Riemannian.Complete
import Canon.Riemannian.Witnesses

/-!
# Tests for complete Riemannian metrics

* Link with Mathlib: on a Riemannian manifold in the sense of Mathlib, where the distance is the
  Riemannian distance of the metric, the metric is complete exactly when the space is a complete
  metric space.
* Limits: on a regular manifold the limits for the Riemannian distance are the limits in the
  topology of the manifold.
* Examples: the inner product of an inner product space is a complete metric exactly when the
  space is complete; the line and Euclidean spaces are complete; a metric on a compact manifold
  is complete; hyperbolic three-space `dr² + e^{2r} (dμ² + dλ²)` is complete.
* Non-example: the metric `e^{-2x} dx²` on the line, for which `0, 1, 2, …` is a Cauchy sequence
  without limit.
-/

namespace Riemannian

open scoped Manifold ContDiff
open Bundle

/-- On a Riemannian manifold in the sense of Mathlib, that is a space with a distance which is the
infimum of the lengths of paths for the metric `g` of its tangent bundle, the metric is complete
exactly when the space is a complete metric space. -/
theorem isComplete_iff_completeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (h : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) M) :
    IsComplete g ↔ CompleteSpace M :=
  IsComplete.iff_completeSpace g h

/-- On a regular manifold, for instance a Hausdorff manifold of finite dimension, a metric is
complete exactly when its Cauchy sequences converge in the topology of the manifold: the limits
for the Riemannian distance and for the topology are the same. -/
theorem isComplete_iff_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) :
    IsComplete g ↔
      letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ u : ℕ → M, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < ENNReal.ofReal ε) →
        ∃ x, Filter.Tendsto u Filter.atTop (nhds x) :=
  IsComplete.iff_tendsto g

/-- Every smooth Riemannian metric on a compact Hausdorff manifold is complete. -/
theorem isComplete_of_compactSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [CompactSpace M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) :
    IsComplete g :=
  IsComplete.of_compactSpace g

/-- The metric of an inner product space given by its inner product on every tangent space is
complete exactly when the space is complete. -/
theorem isComplete_innerProductSpace_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x))
    (hg : ∀ x v w : F, g.inner x v w = inner ℝ v w) : IsComplete g ↔ CompleteSpace F :=
  IsComplete.inner_iff F g hg

/-- The Euclidean metric of `ℝⁿ` is a complete smooth Riemannian metric. -/
theorem isComplete_euclideanSpace (n : ℕ) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x),
      (∀ x v w : EuclideanSpace ℝ (Fin n), g.inner x v w = inner ℝ v w) ∧ IsComplete g :=
  ⟨flatMetric _, fun _ _ _ => rfl, (IsComplete.flatMetric_iff _).2 inferInstance⟩

/-- The metric `dx²` of the line is a complete smooth Riemannian metric. -/
theorem isComplete_real :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x),
      (∀ x v w : ℝ, g.inner x v w = v * w) ∧ IsComplete g :=
  ⟨flatMetric ℝ, fun _ v w => mul_comm w v, (IsComplete.flatMetric_iff ℝ).2 inferInstance⟩

/-- Hyperbolic three-space, the metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³`, is a complete smooth
Riemannian metric. -/
theorem isComplete_hyperbolic :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
      (∀ y u v : EuclideanSpace ℝ (Fin 3), g.inner y u v =
        u 0 * v 0 + Real.exp (y 0) ^ 2 * (u 1 * v 1) + Real.exp (y 0) ^ 2 * (u 2 * v 2)) ∧
      IsComplete g :=
  ⟨hyperbolicMetric, fun y u v => warpedMetric_apply Real.exp Real.exp y u v,
    isComplete_hyperbolicMetric⟩

/-- The smooth Riemannian metric `e^{-2x} dx²` on the line is not complete: the sequence
`0, 1, 2, …` is a Cauchy sequence for it and has no limit. -/
theorem not_isComplete_exp :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x),
      (∀ x v w : ℝ, g.inner x v w = Real.exp (-2 * x) * (v * w)) ∧ ¬ IsComplete g :=
  ⟨expMetric, fun _ _ _ => rfl, not_isComplete_expMetric⟩

end Riemannian
