/-
The curvature tensor of a connection given by its symbols in coordinates.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The curvature tensor of a connection in coordinates

In local coordinates with values in a real normed space `E` an affine connection on a manifold is
given by its symbols `Γ_y(u, v)`, bilinear in the vectors `u` and `v`: the covariant derivative of a
vector field `W` in the direction `u` is `∇_u W = D_u W + Γ(u, W)`. For the Levi-Civita connection
of a metric `g` the symbols are `Riemannian.christoffel g`.

## Main definitions

* `Published3.Riemannian.connectionCurvature Γ y u v w`: the curvature tensor `R(u, v) w`.
* `Published3.Riemannian.connectionCurvatureDeriv Γ y a u v w`: its covariant derivative
  `(∇_a R)(u, v) w`.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **curvature tensor** `R(u, v) w` at `y` of the connection with the symbols `Γ` in
coordinates: `∂_u Γ(v, w) − ∂_v Γ(u, w) + Γ(u, Γ(v, w)) − Γ(v, Γ(u, w))`. On coordinate fields the
vector `R(∂_i, ∂_j) ∂_k = ∑_l R^l_{ijk} ∂_l` has the components
`R^l_{ijk} = ∂_i Γ^l_{jk} − ∂_j Γ^l_{ik} + ∑_m (Γ^l_{im} Γ^m_{jk} − Γ^l_{jm} Γ^m_{ik})`.

Original citation: Lee, Introduction to Riemannian Manifolds.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.4; Claim 1.5 (R_{ijkl,h}); Viaclovsky, Topics in Riemannian Geometry; Bär, Differential
Geometry, Definition 3.1.1)
Convention: the connection is given by its symbols in coordinates, ∇_u W = D_u W + Γ(u, W), for any function Γ, bilinear or not; R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, where some authors have the opposite sign; derivatives are fderiv, 0 where Γ is not differentiable. -/
noncomputable def connectionCurvature (Γ : E → E → E → E) (y u v w : E) : E :=
  fderiv ℝ (fun z => Γ z v w) y u - fderiv ℝ (fun z => Γ z u w) y v
    + Γ y u (Γ y v w) - Γ y v (Γ y u w)

/-- The **covariant derivative of the curvature tensor** `(∇_a R)(u, v) w` at `y` of the connection
with the symbols `Γ` in coordinates, the quantity of the second Bianchi identity:
`∂_a (R(u, v) w) + Γ(a, R(u, v) w) − R(Γ(a, u), v) w − R(u, Γ(a, v)) w − R(u, v) Γ(a, w)`. On
coordinate fields its components are the `∇_a R^l_{ijk}`.

Original citation: Lee, Introduction to Riemannian Manifolds.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.4; Claim 1.5 (R_{ijkl,h}); Viaclovsky, Topics in Riemannian Geometry; Bär, Differential
Geometry, Definition 3.1.1)
Convention: the direction of differentiation a comes first; the curvature tensor and the symbols are those of `connectionCurvature`, with R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y; derivatives are fderiv, hence 0 where a function is not differentiable. -/
noncomputable def connectionCurvatureDeriv (Γ : E → E → E → E) (y a u v w : E) : E :=
  fderiv ℝ (fun z => connectionCurvature Γ z u v w) y a + Γ y a (connectionCurvature Γ y u v w)
    - connectionCurvature Γ y (Γ y a u) v w - connectionCurvature Γ y u (Γ y a v) w
    - connectionCurvature Γ y u v (Γ y a w)

end Published3.Riemannian
