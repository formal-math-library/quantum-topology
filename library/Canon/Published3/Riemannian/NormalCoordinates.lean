/-
Riemannian metrics in normal coordinates.
-/
import Canon.Published3.Riemannian.Geodesic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Sets.Opens

/-!
# Normal coordinates

A Riemannian metric on an open subset of a real normed space `E` is given in coordinates by a
function `g : E → E →L[ℝ] E →L[ℝ] ℝ`, as for `Published3.Riemannian.IsGeodesicOn`.

* `Published3.Riemannian.IsNormalMetric g U`: the coordinates are normal coordinates of the metric
  `g`, centred at the origin: the rays from the origin are its geodesics.
-/

open TopologicalSpace
open scoped ContDiff

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coordinates on the open subset `U` of the Euclidean space `E` are **normal coordinates** of
the Riemannian metric `g`, centred at the origin: the set `U` contains the origin and is star-shaped
about it, the metric at the origin is the inner product of `E`, and for every vector `v` the ray
`t ↦ t v` is a geodesic as long as it stays in `U`. The point with the coordinates `v` is then the
value at `v` of the exponential map at the origin.

See more: standard notion (Bär, Differential Geometry (lecture notes, Summer Term 2013), Definition 2.6.30;
Proposition 2.6.31, normal neighborhoods and normal coordinates; Nicolaescu, Lectures on the
Geometry of Manifolds)
Convention: the metric is given in coordinates, as a function on E of which only the values on U matter; E stands for ℝⁿ with its standard inner product. -/
structure IsNormalMetric [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Opens E) :
    Prop where
  /-- The domain of the coordinates contains the origin. -/
  zero_mem : 0 ∈ U
  /-- It contains the segments from the origin to its points. -/
  starConvex : StarConvex ℝ 0 (U : Set E)
  /-- At the origin the metric is the inner product. -/
  apply_zero : ∀ v w, g 0 v w = inner ℝ v w
  /-- The metric is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ g U
  /-- The bilinear forms are symmetric. -/
  symm : ∀ y ∈ U, ∀ v w, g y v w = g y w v
  /-- The bilinear forms are positive definite. -/
  pos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g y v v
  /-- The rays from the origin are geodesics. -/
  isGeodesicOn : ∀ v, IsGeodesicOn g (fun t => t • v) {t | t • v ∈ U}

end Published3.Riemannian
