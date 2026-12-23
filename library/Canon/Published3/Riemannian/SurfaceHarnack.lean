/-
Hamilton's Harnack quantity of a surface.
-/
import Canon.Published3.Riemannian.LaplaceBeltrami
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Harnack quantity of a surface

Let `R > 0` be the scalar curvature of a Riemannian metric on a surface and `Δ` its Laplacian.
Along the Ricci flow Hamilton's quantity `Q = Δ log R + R` controls how fast the curvature can
decrease: `∂_t log R = Q + |∇ log R|²`.

* `Published3.Riemannian.surfaceHarnack g y`: the quantity for a metric in coordinates.
* `Published3.Riemannian.surfaceHarnackAt g x`: the quantity at a point of a surface.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Riemannian

/-- **Hamilton's Harnack quantity** `Q = Δ log R + R` at the point `y` of a surface with the scalar
curvature `R > 0`, for a metric `g` written in coordinates on the plane.

Original citation: Chow, Lu, Ni, Hamilton's Ricci Flow.
See more: Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization
Conjecture, arXiv:math/0612069, §2.5, proof of Theorem 2.5.2, (2.5.5)
Original citation: Hamilton, The Ricci flow on surfaces.
See more: Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization
Conjecture, arXiv:math/0612069, §2.5, proof of Theorem 2.5.2, (2.5.5) (after Hamilton, 1988)
Convention: `Δ = div grad` and `R` is twice the Gauss curvature. The flow is not normalised; for the normalised flow of Hamilton's paper the average of `R` is subtracted. `log` is Mathlib's real logarithm: `log x = log |x|`, `log 0 = 0`. -/
def surfaceHarnack
    (g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  laplacian g (fun z => Real.log (scalarCurvature g z)) y + scalarCurvature g y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- **Hamilton's Harnack quantity** `Q = Δ log R + R` at the point `x` of a surface with the
Riemannian metric `g`, whose scalar curvature is `R > 0`.

Original citation: Chow, Lu, Ni, Hamilton's Ricci Flow.
See more: Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization
Conjecture, arXiv:math/0612069, §2.5, proof of Theorem 2.5.2, (2.5.5)
Original citation: Hamilton, The Ricci flow on surfaces.
See more: Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization
Conjecture, arXiv:math/0612069, §2.5, proof of Theorem 2.5.2, (2.5.5) (after Hamilton, 1988)
Convention: `Δ = div grad` and `R` is twice the Gauss curvature. The flow is not normalised; for the normalised flow of Hamilton's paper the average of `R` is subtracted. `log` is Mathlib's real logarithm: `log x = log |x|`, `log 0 = 0`. -/
def surfaceHarnackAt
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)) (x : M) : ℝ :=
  laplaceBeltrami g (fun z => Real.log (scalarCurvatureAt g z)) x + scalarCurvatureAt g x

end Published3.Riemannian

end
