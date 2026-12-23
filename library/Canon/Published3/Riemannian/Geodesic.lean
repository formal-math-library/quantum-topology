/-
Parallel vector fields, geodesics and the geodesic field of a metric in local coordinates.
-/
import Canon.Riemannian.Christoffel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Parallel transport and geodesics in local coordinates

A Riemannian metric on an open subset of a real normed space `E` is given in coordinates by a
function `g : E → E →L[ℝ] E →L[ℝ] ℝ`, as for `Riemannian.christoffel`.

* `Published3.Riemannian.IsParallelAlong g c V s`: the vector field `V` along the curve `c` is
  parallel at the times in `s`.
* `Published3.Riemannian.IsGeodesicOn g c s`: the curve `c` is a geodesic over the open set `s` of
  times: its velocity is parallel along it.
* `Published3.Riemannian.geodesicField g`: the vector field on pairs of a point and a velocity whose
  integral curves are the geodesics with their velocities.
-/

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector field `V` along the curve `c` is **parallel** at the times in `s`, for the metric `g`
written in coordinates on the normed space `E`: its covariant derivative along the curve,
`DV/dt = V' + Γ_c(c', V)`, exists and vanishes there. The vector `V b` is then obtained from `V a`
by parallel transport along `c`, when `s` contains the interval between the times `a` and `b`.

See more: Bär, Differential Geometry (lecture notes, Summer Term 2013), Definition 2.5.1; Michor, Topics
in Differential Geometry, 24.1; Gorodski, Riemannian geometry lecture notes, Chapter 2, 2.3
Convention: the metric is given in coordinates, as a function on E of which only the values near the curve matter; Γ is that of Riemannian.christoffel; derivatives in t are two-sided. -/
def IsParallelAlong (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c V : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ c t ∧
    HasDerivAt V (-Riemannian.christoffel g (c t) (deriv c t) (V t)) t

/-- The curve `c` is a **geodesic** over the open set `s` of times, for the metric `g` written in
coordinates on the normed space `E`: its velocity `c'` is parallel along it. This is the
differential equation `c'' = -Γ_c(c', c')`.

See more: Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Definition 1.17;
Robbin, Salamon, Introduction to Differential Topology, Definition A.5.1; Nicolaescu, Lectures on
the Geometry of Manifolds, Definition 4.1.10
Convention: the metric is given in coordinates, as a function on E of which only the values near the curve matter; the times form an open set, such as an open interval; constant curves are geodesics. -/
structure IsGeodesicOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E) (s : Set ℝ) : Prop where
  /-- The times form an open set. -/
  isOpen : IsOpen s
  /-- The velocity is parallel along the curve. -/
  isParallelAlong_deriv : IsParallelAlong g c (deriv c) s

/-- The **geodesic field** of the metric `g` written in coordinates on the normed space `E`: the
vector field `(x, v) ↦ (v, -Γ_x(v, v))` on the pairs of a point and a tangent vector at it. Its
integral curves are the pairs `(c, c')` of a geodesic and its velocity, and its flow is the geodesic
flow.

See more: Michor, Topics in Differential Geometry, 22.6, formula (6); Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 4.1.12
Convention: the tangent bundle is written in the coordinates (x, v), as E × E. -/
noncomputable def geodesicField (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E × E) : E × E :=
  (p.2, -Riemannian.christoffel g p.1 p.2 p.2)

end Published3.Riemannian
