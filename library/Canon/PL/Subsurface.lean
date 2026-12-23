/-
Piecewise-linear subsurfaces of the boundary of a piecewise-linear 3-manifold.
-/
import Canon.PL.Groupoid
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Subsurfaces of the boundary of a PL 3-manifold

Let `M` be a piecewise-linear 3-manifold with boundary, modelled on the closed half-space
`EuclideanHalfSpace 3 = {x | 0 ≤ x 0}`; charts of the piecewise-linear structure send boundary
points to the plane `x 0 = 0`.  A subsurface of the boundary is a subset that, in suitable such
charts, is a piece of that plane cut off by the closed half-plane `0 ≤ x 1`.

## Main definitions

* `PL.IsBoundarySubsurface F`: `F` is a piecewise-linear two-dimensional submanifold, possibly
  with boundary, of the boundary of `M`.
-/

open Set Topology
open scoped Manifold

namespace PL

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A subset `F` of a piecewise-linear 3-manifold with boundary `M`, that is a space with charts
in the closed half-space whose coordinate changes belong to `PL.plGroupoid (𝓡∂ 3)`, is a
*subsurface of the boundary* when every point `p` of `F` lies in the domain of a chart `e`,
compatible with the piecewise-linear structure of `M`, that maps the part of `F` in its domain
onto the part of its range lying in the closed half-plane `{x | x 0 = 0 ∧ 0 ≤ x 1}` of the
boundary plane `x 0 = 0`.

Such a chart flattens `F` near `p`.  If `e p` has `x 1 = 0`, then `p` is a boundary point of the
surface `F`.  If `F` fills the boundary of `M` near `p`, a chart whose range lies in `0 < x 1`
qualifies, and then the condition says that `F` and the boundary of `M` agree on the domain of
the chart.  The boundary of `M` is itself a surface without boundary, so a subsurface never
meets a boundary of its ambient surface, and the two cases above (an interior point of `F`, a
point on the edge of `F`) are the only ones.  No compactness, closedness or connectedness of `F`
is asked.

See more: standard textbooks
Convention: a subsurface is a piecewise-linear submanifold of dimension two of the boundary surface, with or without boundary, compact or not: near each of its points a piecewise-linear chart of the 3-manifold maps the set onto the whole part of its range in a closed half-plane of the boundary plane. -/
def IsBoundarySubsurface [HasGroupoid M (plGroupoid (𝓡∂ 3))] (F : Set M) : Prop :=
  ∀ p ∈ F, ∃ e ∈ (plGroupoid (𝓡∂ 3)).maximalAtlas M, p ∈ e.source ∧
    e '' (F ∩ e.source) = e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1}

end PL
