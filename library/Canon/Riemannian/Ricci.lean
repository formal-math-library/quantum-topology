/-
Ricci curvature of Riemannian metrics.
-/
import Canon.Riemannian.Pinched

/-!
# Ricci curvature

* `Riemannian.ricci g y v w`: the Ricci tensor at `y` of a metric `g` given in coordinates on
  `ℝⁿ`, the trace of `u ↦ R(u, v) w`.
* `Riemannian.ricciTensor g x v w`: the Ricci tensor of a Riemannian metric on a manifold at the
  point `x`, on tangent vectors `v`, `w` at `x`.
* `Riemannian.HasPositiveRicciCurvature g`: the Ricci tensor is positive definite at every point.

On the standard basis `e_i` the Ricci tensor in coordinates is `Ric_jk = ∑_i R_ijk^i`, where
`R(e_i, e_j) e_k = ∑_l R_ijk^l e_l`. Thus the round sphere of radius one has `Ric = (n - 1) g`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {n : ℕ}

/-- The Ricci tensor at `y` of a metric `g` written in coordinates on `ℝⁿ`, on the vectors `v`
and `w`: the trace of the endomorphism `u ↦ R(u, v) w`, computed in the standard basis as the sum
of the `i`-th coordinates of `R(e_i, v) w`, with `R` the curvature tensor `Riemannian.curvature`.

See more: standard textbooks
Convention: g is given in coordinates; Ric(v, w) is the trace of u ↦ R(u, v) w for R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, so the unit sphere has Ric = (n − 1) g; where g is degenerate or not twice differentiable the sum uses the values R takes there. -/
noncomputable def ricci
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, curvature g y (EuclideanSpace.single i 1) v w i

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The Ricci tensor of the Riemannian metric `g` on the `n`-manifold `M` at the point `x`, on two
tangent vectors at `x`: the Ricci tensor of the coordinate expression of `g` in the preferred
chart at `x`, at the image of `x`. A tangent vector at `x` is its coordinate vector in this
chart, and the coordinate expression there is `g` itself, so no choice enters: the same number
is obtained in every chart of the atlas at `x`.

See more: standard textbooks
Convention: the Ricci tensor is the trace of u ↦ R(u, v) w, positive on round spheres; it is computed in the preferred chart at the point, in whose coordinates the tangent space is ℝⁿ. -/
noncomputable def ricciTensor
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (x : M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  ricci (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (chartAt (EuclideanSpace ℝ (Fin n)) x x) v w

/-- The Riemannian metric `g` has positive Ricci curvature: `Ric(v, v) > 0` for every point and
every non-zero tangent vector `v` at it.

See more: standard textbooks
Convention: positivity is strict and is asked at every point of the manifold; on the empty manifold and in dimension 0 it is vacuous, and in dimension 1 no non-empty manifold has it. -/
def HasPositiveRicciCurvature
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : Prop :=
  ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor g x v v

end Riemannian
