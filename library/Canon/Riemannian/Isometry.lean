/-
Isometries of Riemannian manifolds.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Isometries of Riemannian manifolds

* `Riemannian.IsIsometry g h f`: the diffeomorphism `f` pulls the metric `h` back to `g`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The diffeomorphism `f` from `M` onto `N` is an isometry from the metric `g` to the metric `h`:
at every point `x` its derivative carries `g` to `h`, that is `h (df v) (df w) = g v w` for all
tangent vectors `v`, `w` at `x`.

See more: standard textbooks
See more: purcell-hyperbolic-knot-theory p.117
Convention: an isometry is a diffeomorphism onto the target manifold that preserves the metric tensor. -/
def IsIsometry
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) : Prop :=
  ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) = g.inner x v w

end Riemannian
