/-
The type of 2P-marked surfaces.
-/
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked

/-!
# The type of 2P-marked surfaces

A 2P-marked surface is a marked surface with boundary edges that is connected, has at least two
boundary edges and has no inner puncture.  The condition is
`Skein.BoundaryEdgeSurface.IsTwoPMarked`; here it is bundled with the marked surface, so that
2P-marked surfaces form a type.

## Main definitions

* `Skein.TwoPMarkedSurface S A`: the structures of a 2P-marked surface on the compact surface
  `S` with the set `A` of boundary edges.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **2P-marked surface** `(S, A)`: a marked surface, that is, a compact oriented surface `S`
with a finite set `A` of pairwise disjoint parametrised arcs in its boundary, the boundary edges
(`Skein.BoundaryEdgeSurface`), such that `S` is connected, `A` has at least two elements, and
`S` has no inner puncture: every component of the boundary of `S` contains a boundary edge
(`Skein.BoundaryEdgeSurface.IsTwoPMarked`).

See more: karuo-korinman-semi-weight p.32
See more: karuo-korinman-semi-weight p.4 -/
structure TwoPMarkedSurface (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (A : Set (Set S))
    extends BoundaryEdgeSurface S A where
  /-- The marked surface is connected, has at least two boundary edges and has no inner
  puncture. -/
  isTwoPMarked : toBoundaryEdgeSurface.IsTwoPMarked

end Skein
