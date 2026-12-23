/-
The norm of the curvature tensor.
-/
import Canon.Riemannian.Pinched
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The norm of the curvature tensor

* `Riemannian.curvatureNormSq g y`: the square `|Rm|²` of the norm of the curvature tensor of a
  metric given in coordinates, `g^{ia} g^{jb} g^{kc} g_{ld} R_ijk^l R_abc^d` summed over all
  indices.
* `Riemannian.curvatureNorm g x`: the norm `|Rm|` at a point `x` of a Riemannian manifold.

For an orthonormal basis `|Rm|²` is the sum of the squares of all components `R_ijkl`, so the
unit sphere of dimension `n` has `|Rm|² = 2 n (n - 1)`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {n : ℕ}

/-- The square of the norm of the curvature tensor at `y` of a metric `g` in coordinates on
`ℝⁿ`: the sum over six indices of `g^{ia} g^{jb} g^{kc} g(R(e_i, e_j) e_k, R(e_a, e_b) e_c)`,
with `g^{ia}` the inverse of the matrix `g(e_i, e_a)`. -/
noncomputable def curvatureNormSq
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  let h : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun i a => g y (e i) (e a))⁻¹
  ∑ i, ∑ a, h i a * ∑ j, ∑ b, h j b * ∑ k, ∑ c,
    h k c * g y (curvature g y (e i) (e j) (e k)) (curvature g y (e a) (e b) (e c))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The norm `|Rm|` of the curvature tensor of the Riemannian metric `g` at the point `x`: the
square root of the contraction of the tensor with itself by `g` in all four slots, computed in
the preferred chart at `x`. The contraction does not depend on the chart.

See more: standard textbooks
Convention: the norm is the one induced by g on tensors, the root of the sum of the squares of all n⁴ components in an orthonormal basis, with no factor for the symmetries, so the unit sphere has √(2n(n − 1)); other norms differ by factors that depend on n alone. -/
noncomputable def curvatureNorm
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (x : M) : ℝ :=
  Real.sqrt <| curvatureNormSq
    (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

end Riemannian
