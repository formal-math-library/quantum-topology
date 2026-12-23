/-
The diameter of a region of a Riemannian manifold.
-/
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The diameter of a Riemannian manifold

An open subset `U` of a Riemannian manifold is itself a Riemannian manifold. The distance of two of
its points in `U` is the infimum of the lengths of the paths that join them in `U`; it can be larger
than their distance in the whole manifold.

* `Published3.Riemannian.distanceIn g U x y`: the distance of `x` and `y` in `U`.
* `Published3.Riemannian.diameter g U`: the diameter of `U`.
-/

open scoped Manifold ContDiff ENNReal
open Bundle

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The **distance of two points in an open subset** `U` of the manifold `M`, as a Riemannian
manifold of its own with the metric `g`: the infimum of the `g`-lengths of the `C¹` paths from `x`
to `y` that stay in `U`.

See more: standard notion (the Riemannian distance of an open submanifold)
Convention: the distance is infinite if no path in U joins the points, as when one of them does not lie in U. -/
noncomputable def distanceIn
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (U : Set M) (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ⨅ (γ : ℝ → M) (_ : γ 0 = x ∧ γ 1 = y) (_ : Set.MapsTo γ (Set.Icc 0 1) U)
    (_ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc 0 1)), Manifold.pathELength 𝓘(ℝ, E) γ 0 1

/-- The **diameter** of an open subset `U` of the manifold `M`, as a Riemannian manifold of its own
with the metric `g`: the supremum of the distances in `U` of two points of `U`. For `U = M` it is
the diameter of the Riemannian manifold `M`.

See more: standard notion (the diameter of a Riemannian manifold)
Convention: the diameter is infinite if U is not connected, and 0 if U is empty. -/
noncomputable def diameter
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (U : Set M) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, distanceIn g U x y

end Published3.Riemannian
