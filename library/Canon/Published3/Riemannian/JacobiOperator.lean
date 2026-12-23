/-
The Jacobi operators of a Riemannian metric written in coordinates.
-/
import Canon.Riemannian.Curvature

/-!
# Jacobi operators

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function `g`
from `E` to bilinear forms, with the curvature tensor `R(u, v) w`.

* `Published3.Riemannian.jacobiOperator g y v`: the Jacobi operator `w ↦ R(w, v) v` at the point
  `y`, which appears in the equation of the Jacobi fields along a geodesic of velocity `v`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Jacobi operator** of the vector `v` at the point `y`, for a Riemannian metric `g` written
in coordinates on `E`: it sends a vector `w` to `R(w, v) v`, for the curvature tensor `R` of `g`.
Where `g` is smooth it is a linear map, symmetric for `g`, and `g(R(w, v) v, w)` is the sectional
curvature if `v` and `w` are orthonormal.

See more: standard notion (Gilkey, Geometric Properties of Natural Operators Defined by the Riemann Curvature Tensor)
Convention: R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, so on the unit sphere the Jacobi operator of a unit vector is the projection to its orthogonal complement; derivatives of the Christoffel symbols are fderiv, 0 where they do not exist. -/
noncomputable def jacobiOperator (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y v w : E) : E :=
  _root_.Riemannian.curvature g y w v v

end Published3.Riemannian
