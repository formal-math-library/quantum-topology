/-
Tests of the flat metric of the half-turn manifold.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Published2.HalfTurnManifold.Metric

/-!
# Tests of the flat metric of the half-turn manifold

The projection from `ℝ³` is a local isometry, and this determines the metric; its curvature is zero.
-/

namespace Published2.HalfTurnManifoldSanity

open Bundle HalfTurnManifold
open scoped Manifold ContDiff

/-- The projection from `ℝ³` is a local isometry. -/
theorem inner_mfderiv_proj (x v w : EuclideanSpace ℝ (Fin 3)) :
    metric.inner (proj x) (mfderiv (𝓡 3) (𝓡 3) proj x v) (mfderiv (𝓡 3) (𝓡 3) proj x w) =
      inner ℝ v w :=
  existsUnique_metric.choose_spec.1 x v w

/-- The flat metric is the only one for which the projection from `ℝ³` is a local isometry. -/
theorem eq_metric {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun q : Space => TangentSpace (𝓡 3) q)}
    (h : ∀ x v w : EuclideanSpace ℝ (Fin 3), g.inner (proj x) (mfderiv (𝓡 3) (𝓡 3) proj x v)
      (mfderiv (𝓡 3) (𝓡 3) proj x w) = inner ℝ v w) : g = metric :=
  existsUnique_metric.choose_spec.2 g h

/-- The curvature of the metric is zero. -/
theorem hasConstantCurvature_metric : Riemannian.HasConstantCurvature metric 0 :=
  Riemannian.HasConstantCurvature.of_comap_surjective
    (h := Riemannian.flatMetric (EuclideanSpace ℝ (Fin 3)))
    (fun _ he _ hy _ _ huv => SpaceForm.sectionalCurvature_innerSL he hy huv)
    (isLocalDiffeomorph_proj ∞).contMDiff proj_surjective fun x v w =>
      (inner_mfderiv_proj x v w).symm

end Published2.HalfTurnManifoldSanity
