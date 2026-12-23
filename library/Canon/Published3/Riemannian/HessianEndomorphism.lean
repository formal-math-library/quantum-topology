/-
The Hessian of a function as an endomorphism.
-/
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The Hessian as an endomorphism

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite.

## Main definition

* `Published3.Riemannian.hessianEndomorphism g f y u`: the covariant derivative of the gradient of
  `f` along `u`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Hessian of a function `f` as an endomorphism** of the tangent space at the point `y`, for
the metric `g` written in coordinates: the vector `u` goes to the covariant derivative
`∇_u grad f = D_u (grad f) + Γ (u, grad f)` of the gradient of `f`.  Lowering its index gives the
Hessian as a bilinear form, `g (∇_u grad f, v) = ∇²f (u, v)`.

See more: standard notion (covariant Hessian of a function)
Convention: the metric and the function are given in coordinates, on a real normed space E; derivatives are fderiv, so 0 where they do not exist, and the gradient and the Christoffel symbols are 0 where g is not invertible. -/
noncomputable def hessianEndomorphism (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u : E) : E :=
  fderiv ℝ (gradient g f) y u + _root_.Riemannian.christoffel g y u (gradient g f y)

end Published3.Riemannian
