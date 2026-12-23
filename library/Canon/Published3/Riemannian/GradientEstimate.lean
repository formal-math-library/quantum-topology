/-
The quantity of Hamilton's gradient estimate for positive solutions of the heat equation.
-/
import Canon.Published3.Riemannian.ScalarCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hamilton's gradient estimate

For a positive solution `f ≤ A` of the heat equation on a closed manifold with `Ric ≥ -K` Hamilton
bounds `|∇f|²` by applying the maximum principle to the quantity below with `a = t / (1 + 2Kt)`.

* `Published3.Riemannian.hamiltonGradientQuantity g a A f y`: the number
  `a |∇f|² / f - f log (A / f)` at the point `y`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quantity `a |∇f|² / f - f log (A / f)` of **Hamilton's gradient estimate** at the point `y`,
for a positive function `f` bounded by `A` and a factor `a`, which is a function of the time in the
estimate. For `A = 1` it is `a |∇f|² / f + f log f`.

Original citation: Hamilton, A matrix Harnack estimate for the heat equation.
See more: Kotschwar, Hamilton's gradient estimate for the heat kernel on complete manifolds,
arXiv:math/0701335, Theorem 6 and its proof (after Hamilton, 1993)
Convention: the metric and `f` are given in coordinates on a real normed space `E`; where `f` is `0` the value is `0`, and `log` is Mathlib's, `log |x|` for negative `x`. -/
noncomputable def hamiltonGradientQuantity (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a A : ℝ) (f : E → ℝ)
    (y : E) : ℝ :=
  a * (g y (gradient g f y) (gradient g f y) / f y) - f y * Real.log (A / f y)

end Published3.Riemannian
