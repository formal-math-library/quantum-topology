/-
Christoffel symbols of the first kind of a Riemannian metric written in coordinates.
-/
import Canon.Riemannian.Christoffel

/-!
# Christoffel symbols of the first kind

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite.

## Main definition

* `Published3.Riemannian.christoffelFirstKind g y u v w`: the Christoffel symbols of the first kind
  of `g` at the point `y`, without a choice of a basis.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Christoffel symbols of the first kind** `Γ (u, v, w)` at the point `y` of a metric `g`
written in coordinates: the number `½ (∂_u g (v, w) + ∂_v g (u, w) − ∂_w g (u, v))`, where `∂_u` is
the derivative along `u` at `y`.  On the vectors `eᵢ`, `eⱼ`, `eₖ` of a basis it is the symbol
`Γᵢⱼₖ`; raising the last index gives the Christoffel symbols `Γᵏᵢⱼ` of the second kind.

See more: purcell-hyperbolic-knot-theory p.281
Convention: the metric is given in coordinates, as a function g from a real normed space E to bilinear forms on E; the index that is raised for the second kind comes last; derivatives are fderiv, so the value is 0 where g is not differentiable. -/
noncomputable def christoffelFirstKind (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) : ℝ :=
  _root_.Riemannian.christoffelLower g y u v w

end Published3.Riemannian
