/-
Christoffel symbols of a Riemannian metric written in coordinates.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Christoffel symbols of a metric in coordinates

A Riemannian metric on an open subset of a real normed space `E` is, in coordinates, a function
`g : E → E →L[ℝ] E →L[ℝ] ℝ` whose values are symmetric and positive definite. This file defines
the Christoffel symbols of such a function:

* `Riemannian.christoffelLower g y u v`: the symbols of the first kind, a linear form;
* `Riemannian.christoffel g y u v`: the Christoffel symbols `Γ_y(u, v)`, so that the Levi-Civita
  connection is `∇_X Y = D_X Y + Γ(X, Y)`.

The definitions are total: they are meaningful where `g` is differentiable and nondegenerate, and
take the values given by Mathlib's `fderiv` and `ContinuousLinearMap.inverse` elsewhere.
-/

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Christoffel symbols of the first kind of a metric `g` in coordinates: the linear form
`w ↦ ½ (∂_u g(v, w) + ∂_v g(u, w) − ∂_w g(u, v))` at the point `y`, where `∂_u g` is the
derivative of `z ↦ g z` at `y` in the direction `u`. -/
noncomputable def christoffelLower (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ g y u v + fderiv ℝ g y v u - ((fderiv ℝ g y).flip u).flip v)

/-- The Christoffel symbols of a metric `g` written in coordinates on the real normed space `E`:
`christoffel g y u v` is the vector `Γ_y(u, v)` with
`g_y(Γ_y(u, v), w) = ½ (∂_u g(v, w) + ∂_v g(u, w) − ∂_w g(u, v))` for all `w`. In a basis these
are `Γ^k_{ij} = ∑_l Γ_{ijl} g^{lk}` with `Γ_{ijl} = ½ (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})`,
and the Levi-Civita connection of `g` is `∇_X Y = D_X Y + Γ(X, Y)`.

The index is raised with `ContinuousLinearMap.inverse`, so the value is `0` at a point where
`g_y : E → E →L[ℝ] ℝ` is not invertible.

See more: purcell-hyperbolic-knot-theory p.281
Convention: the metric is given in coordinates, as a function g from a real normed space E to bilinear forms on E; the symbol is the vector Γ(u, v), not its components; the value is 0 where g is not invertible, and derivatives are fderiv, so 0 where g is not differentiable. -/
noncomputable def christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : E :=
  ContinuousLinearMap.inverse (g y) (christoffelLower g y u v)

end Riemannian
