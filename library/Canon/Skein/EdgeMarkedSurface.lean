/-
Marked surfaces as pairs: a compact oriented surface together with its set of boundary edges.
-/
import Canon.Skein.BoundaryEdgeSurface

/-!
# Marked surfaces as pairs of a surface and its boundary edges

A marked surface `(Σ, A)` of stated skein theory is a compact oriented surface `Σ` together with
a finite set `A` of pairwise disjoint arcs in its boundary, the boundary edges, each with a
parametrisation by the closed unit interval that follows the direction of the boundary.  For a
given set `A` these data are a `Skein.BoundaryEdgeSurface S A`; here the set of boundary edges
is part of the structure, so that the marked surfaces on a surface `S` form one type, on which
the two adjectives of the theory are predicates.

## Main definitions

* `Skein.EdgeMarkedSurface S`: a marked surface on the compact surface `S`, with its set
  `edges` of boundary edges.
* `Skein.EdgeMarkedSurface.IsUnmarked`: the marked surface has no boundary edge.
* `Skein.EdgeMarkedSurface.IsEssential`: every connected component of the surface contains a
  boundary edge.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **marked surface** `(Σ, A)`: a compact oriented surface, here the compact Hausdorff smooth
manifold `S` modelled on the closed half-plane, whose boundary may be empty, together with a
finite set `A` of pairwise disjoint closed arcs embedded in the boundary of `S`, the boundary
edges, each with a chosen parametrisation by the closed unit interval that is an embedding onto
the edge and preserves orientation, the boundary carrying the orientation induced by that of the
surface.  The set `A` is the field `edges`; the orientation of the surface, the parametrisations
and the conditions on them are the structure `Skein.BoundaryEdgeSurface S edges`.  The surface
need not be connected, and `A` may be empty.

See more: standard textbooks
See more: karuo-korinman-semi-weight p.6
Convention: the pair is `S` with the field `edges`; the orientation, the parametrisations of the edges and the boundary orientation are those of `Skein.BoundaryEdgeSurface`; unmarked is `IsUnmarked` (no boundary edge), essential is `IsEssential` (each connected component contains a boundary edge). -/
structure EdgeMarkedSurface (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] where
  /-- The set `A` of boundary edges. -/
  edges : Set (Set S)
  /-- The orientation of the surface and the parametrisations of the boundary edges. -/
  toBoundaryEdgeSurface : BoundaryEdgeSurface S edges

namespace EdgeMarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The marked surface is **unmarked**: its set of boundary edges is empty.

See more: karuo-korinman-semi-weight p.6 -/
def IsUnmarked (M : EdgeMarkedSurface S) : Prop :=
  M.edges = ∅

/-- The marked surface is **essential**: no connected component of the surface is free of
boundary edges, that is, every connected component contains a boundary edge.  The empty surface
is essential, and a non-empty unmarked surface is not.

See more: karuo-korinman-semi-weight p.6 -/
def IsEssential (M : EdgeMarkedSurface S) : Prop :=
  ∀ x : S, ∃ a ∈ M.edges, a ⊆ connectedComponent x

end EdgeMarkedSurface

end Skein
