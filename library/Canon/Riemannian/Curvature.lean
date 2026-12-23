/-
Curvature tensor and sectional curvature of a Riemannian metric written in coordinates.
-/
import Canon.Riemannian.Christoffel

/-!
# Curvature of a metric in coordinates

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite. With the
Christoffel symbols `Riemannian.christoffel` of such a function, this file defines:

* `Riemannian.curvature g y u v w`: the curvature tensor `R(u, v) w` at `y`;
* `Riemannian.sectionalCurvature g y u v`: the sectional curvature of the plane spanned by
  `u` and `v` at `y`.

The definitions are total: they are meaningful where `g` is twice differentiable and
nondegenerate, and take the values given by Mathlib's `fderiv` and `ContinuousLinearMap.inverse`
elsewhere.
-/

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature tensor of a metric `g` in coordinates: for constant vector fields `u`, `v`, `w`
the vector `R(u, v) w = ∇_u ∇_v w − ∇_v ∇_u w` at `y`, that is
`∂_u Γ(v, w) − ∂_v Γ(u, w) + Γ(u, Γ(v, w)) − Γ(v, Γ(u, w))`. -/
noncomputable def curvature (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) : E :=
  fderiv ℝ (fun z => christoffel g z v w) y u - fderiv ℝ (fun z => christoffel g z u w) y v
    + christoffel g y u (christoffel g y v w) - christoffel g y v (christoffel g y u w)

/-- The sectional curvature at `y` of a metric `g` written in coordinates, on the pair of vectors
`u`, `v`: `K(u, v) = −g(R(u, v) u, v) / (g(u, u) g(v, v) − g(u, v)²)`, with `R` the curvature
tensor `Riemannian.curvature`. For linearly independent `u`, `v` this is the curvature of the
plane that they span; for linearly dependent ones the quotient is `0` (division by zero). The
derivatives of the Christoffel symbols are Mathlib's `fderiv`, hence `0` at a point where the
symbols are not differentiable.

See more: thurston-gt3m-notes p.18 ; purcell-hyperbolic-knot-theory p.279
Convention: g is given in coordinates; R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, and K = −⟨R(X, Y) X, Y⟩ over the Gram determinant: hyperbolic space has K = −1, the unit sphere K = 1; derivatives are fderiv, 0 where Γ is not differentiable; K is 0 where the Gram determinant vanishes. -/
noncomputable def sectionalCurvature (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : ℝ :=
  -(g y (curvature g y u v u) v) / (g y u u * g y v v - g y u v ^ 2)

end Riemannian
