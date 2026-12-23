/-
The numerator of the sectional curvature of a Riemannian metric written in coordinates.
-/
import Canon.Riemannian.Curvature

/-!
# The biquadratic form of the curvature

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite.

## Main definition

* `Published3.Riemannian.biquadraticCurvature g y u v`: the number `g (R (u, v) v, u)` at `y`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **biquadratic form of the curvature** at the point `y` of a metric `g` written in
coordinates: the number `g (R (u, v) v, u)`.  It is the sectional curvature of the plane spanned by
`u` and `v` times the square of the area of their parallelogram.

See more: standard notion (numerator of the sectional curvature)
Convention: R (u, v) w = ∇_u ∇_v w − ∇_v ∇_u w for constant fields u, v, w, so the form is positive on round spheres; the metric is given in coordinates, on a real normed space E; derivatives are fderiv, so 0 where they do not exist. -/
noncomputable def biquadraticCurvature (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : ℝ :=
  g y (_root_.Riemannian.curvature g y u v v) u

end Published3.Riemannian
