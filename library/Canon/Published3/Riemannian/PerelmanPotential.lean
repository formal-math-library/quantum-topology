/-
The potential in Perelman's coupled system and his differential Harnack function.
-/
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The potential of a solution of the conjugate heat equation

Along a Ricci flow of metrics `g` on an `n`-manifold, with a scale `τ` that decreases at the rate
one, a positive solution `u` of the conjugate heat equation `∂_t u = -Δu + R u` is written as
`u = (4πτ)^(-n/2) e^(-f)`. The metric is given in coordinates by a function `g` from `ℝⁿ` to
bilinear forms, as for `Riemannian.ricci`.

* `Published3.Riemannian.potentialRate g f τ y`: the time derivative `-Δf + |∇f|² - R + n/(2τ)` of
  the potential `f`.
* `Published3.Riemannian.perelmanHarnack g f τ y`: Perelman's function
  `v = (τ (2Δf - |∇f|² + R) + f - n) u`.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **rate of the potential** `f` in Perelman's coupled system, at the point `y`: the right-hand
side `-Δf + |∇f|² - R + n/(2τ)` of the equation for `∂_t f`. Together with `∂_t g = -2 Ric` and
`∂_t τ = -1` this equation says that `(4πτ)^(-n/2) e^(-f)` solves the conjugate heat equation.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, (3.3)
Convention: `Δ` is the sum of the second partial derivatives on flat space and `R` is positive on round spheres; `g` and `f` are given in coordinates at one time, and `τ` is any real number, positive in the source. -/
noncomputable def potentialRate
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -laplacian g f y + g y (gradient g f y) (gradient g f y) - scalarCurvature g y + n / (2 * τ)

/-- **Perelman's differential Harnack function** `v` at the point `y`, for the density
`u = (4πτ)^(-n/2) e^(-f)` with the potential `f` at the scale `τ`:
`v = (τ (2Δf - |∇f|² + R) + f - n) u`. Its integral over a closed manifold is the entropy `W`.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, Proposition 9.1
Convention: `Δ` is the sum of the second partial derivatives on flat space and `R` is positive on round spheres; `g` and `f` are given in coordinates at one time, and `τ` is any real number, positive in the source. -/
noncomputable def perelmanHarnack
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (τ * (2 * laplacian g f y - g y (gradient g f y) (gradient g f y) + scalarCurvature g y) +
      f y - n) *
    ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f y))

end Published3.Riemannian
