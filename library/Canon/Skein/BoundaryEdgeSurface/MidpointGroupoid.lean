/-
The fundamental groupoid of a marked surface based at the middle points of its boundary edges.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Vertices
import Canon.Skein.BoundaryEdgeSurface.PuncturedBigon

/-!
# The fundamental groupoid at the middle points of the boundary edges

Every boundary edge of a marked surface has a parametrisation by the unit interval, and so a
middle point.  The presentations of stated skein algebras and the relative representation
varieties of marked surfaces use the fundamental groupoid of the surface on these points only.

## Main definitions

* `Skein.BoundaryEdgeSurface.midpointGroupoid M`: the fundamental groupoid of the surface on
  the set of the middle points of the boundary edges of the marked surface `M`.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

namespace Skein.BoundaryEdgeSurface

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The groupoid `Π₁(Σ, V)` of the marked surface `M`.  The set `V` consists of one point for
each boundary edge `a`: the middle point `v_a = ϕ_a (1/2)`, the value of the parametrisation of
`a` at `1/2` (`IsPuncturedBigon.edgeMidpoint`).  The groupoid is the full subgroupoid, on the
points of `V`, of the fundamental groupoid of the whole surface: an object is a point of `V`, a
morphism from `v` to `w` is a class, up to homotopy with fixed end points, of paths in the
surface from `v` to `w`, composition is concatenation, first path first, and the identity at `v`
is the class of the constant path (`Topology.fundamentalGroupoidOn`).

The groupoid is defined for every marked surface.  It meets every connected component of the
surface when the marked surface is essential.

See more: karuo-korinman-semi-weight p.16
See more: korinman-stated-skein-survey p.14
See more: karuo-korinman-semi-weight p.16
See more: korinman-stated-skein-survey p.14
Convention: an object is the point `v_a` rather than the edge `a`, and two edges have different middle points; `f ≫ g` runs along `f` first; the marked surface is not assumed to be essential. -/
noncomputable abbrev midpointGroupoid (M : BoundaryEdgeSurface S A) : Grpd.{u, u} :=
  Topology.fundamentalGroupoidOn S (Set.range (IsPuncturedBigon.edgeMidpoint M))

end Skein.BoundaryEdgeSurface
