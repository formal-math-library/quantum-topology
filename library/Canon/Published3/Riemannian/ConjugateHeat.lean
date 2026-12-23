/-
The conjugate heat operator of a family of Riemannian metrics.
-/
import Canon.Published3.Riemannian.LaplaceBeltrami

/-!
# The conjugate heat operator

Along a Ricci flow `g(t)` the heat operator `∂_t - Δ` has the conjugate `-∂_t - Δ + R`, since the
volume element changes at the rate `-R`.

* `Published3.Riemannian.conjugateHeatOperator g u t x`: the value `-∂_t u - Δu + R u` at the time
  `t` and the point `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Perelman's conjugate heat operator** of the family `g` of Riemannian metrics on `M`, applied
to the function `u` of time and position: the number `-∂_t u - Δu + R u` at the time `t` and the
point `x`, where `Δ` and the scalar curvature `R` belong to the metric `g t`. In the reversed time
`s = t₀ - t` the equation `-∂_t u - Δu + R u = 0` is `∂_s u = Δu - R u`.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, Section 9
Convention: Δ is the sum of the second partial derivatives on flat space and R is positive on round spheres; in the source g is a Ricci flow, which is not asked; ∂_t is the derivative in time at a fixed point, 0 where it does not exist. -/
noncomputable def conjugateHeatOperator
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  -deriv (fun s => u s x) t - laplaceBeltrami (g t) (u t) x + scalarCurvatureAt (g t) x * u t x

end Published3.Riemannian
