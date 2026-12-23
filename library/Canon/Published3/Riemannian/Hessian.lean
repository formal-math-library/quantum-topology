/-
The Hessian of a function for a Riemannian metric written in coordinates.
-/
import Canon.Riemannian.Christoffel

/-!
# The Hessian of a function

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite.  This file defines
the second covariant derivative of a real function for such a metric.

## Main definition

* `Published3.Riemannian.hessian g f y u v`: the Hessian `∇²f (u, v)` at the point `y`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Hessian** `∇²f (u, v)` at the point `y` of a function `f`, for the metric `g` written in
coordinates: the covariant derivative of the differential `df` along `u`, evaluated on `v`.  With
the Christoffel symbols `Γ` of `g` it is `D²f (u, v) − df (Γ (u, v))`, in components
`∇ᵢ∇ⱼf = ∂ᵢ∂ⱼf − ∑ₖ Γᵏᵢⱼ ∂ₖf`.

See more: standard notion (covariant Hessian of a function)
Convention: the metric and the function are given in coordinates, on a real normed space E, and the first vector is the direction of the outer derivative; derivatives are fderiv, so 0 where they do not exist, and the Christoffel symbols are 0 where g is not invertible. -/
noncomputable def hessian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y u v - fderiv ℝ f y (_root_.Riemannian.christoffel g y u v)

end Published3.Riemannian
