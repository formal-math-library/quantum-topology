/-
Conformal changes of a Riemannian metric written in coordinates.
-/
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.HessianEndomorphism

/-!
# Conformal changes of a metric

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite.  This file defines
the metric `e^{2φ} g` and the tensor by which its curvature differs from that of `g`.

## Main definitions

* `Published3.Riemannian.conformalMetric g φ`: the metric `e^{2φ} g`.
* `Published3.Riemannian.conformalTensor g φ`: the tensor `∇²φ − dφ ⊗ dφ + ½ |dφ|² g`.
* `Published3.Riemannian.conformalEndomorphism g φ`: the same tensor with one index raised.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **conformal change** `e^{2φ} g` of the metric `g`, written in coordinates, by the function
`φ`: at each point the bilinear form of `g` multiplied by the positive number `e^{2φ}`.

Original citation: Besse, Einstein Manifolds.
See more: Druţu, Kapovich, Geometric Group Theory
Convention: the conformal factor is the exponential of twice the function; metric and function are given in coordinates, on a real normed space E. -/
noncomputable def conformalMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  Real.exp (2 * φ y) • g y

/-- The symmetric tensor `∇²φ − dφ ⊗ dφ + ½ |dφ|² g` of a function `φ` and a metric `g` written in
coordinates, at the point `y` on the vectors `u` and `v`.  With all indices lowered, the curvature
tensor of `e^{2φ} g` is `e^{2φ}` times the difference of the curvature tensor of `g` and the
Kulkarni–Nomizu product of `g` with this tensor.

Original citation: Besse, Einstein Manifolds.
See more: Derdzinski, Conformal Flatness, formula (5); Wikipedia, List of formulas in Riemannian
geometry, Conformal change
Convention: the metric and the function are given in coordinates, on a real normed space E; |dφ|² is the square of the length of the gradient for g. -/
noncomputable def conformalTensor (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u v : E) : ℝ :=
  hessian g φ y u v - fderiv ℝ φ y u * fderiv ℝ φ y v
    + 1 / 2 * g y (gradient g φ y) (gradient g φ y) * g y u v

/-- The tensor `∇²φ − dφ ⊗ dφ + ½ |dφ|² g` with one index raised by `g`: the endomorphism
`u ↦ ∇_u grad φ − dφ (u) grad φ + ½ |dφ|² u` of the tangent space at the point `y`.

Original citation: Besse, Einstein Manifolds.
See more: Derdzinski, Conformal Flatness, formula (5); Wikipedia, List of formulas in Riemannian
geometry, Conformal change
Convention: the metric and the function are given in coordinates, on a real normed space E; |dφ|² is the square of the length of the gradient for g. -/
noncomputable def conformalEndomorphism (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u : E) : E :=
  hessianEndomorphism g φ y u - fderiv ℝ φ y u • gradient g φ y
    + (1 / 2 * g y (gradient g φ y) (gradient g φ y)) • u

end Published3.Riemannian
