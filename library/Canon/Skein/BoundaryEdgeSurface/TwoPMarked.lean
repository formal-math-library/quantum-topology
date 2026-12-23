/-
2P-marked surfaces: connected marked surfaces with at least two boundary edges and no inner
puncture.
-/
import Canon.Skein.BoundaryEdgeSurface

/-!
# 2P-marked surfaces

A marked surface, in the sense of Karuo and Korinman, is a compact oriented surface with a finite
set of pairwise disjoint arcs in its boundary, the boundary edges
(`Skein.BoundaryEdgeSurface`).  The components of the complement of the boundary edges in the
boundary are its punctures; a puncture that is a whole circle, a component of the boundary that
carries no boundary edge, is an inner puncture.  A 2P-marked surface is a connected marked
surface with at least two boundary edges and without inner puncture.

## Main definitions

* `Skein.BoundaryEdgeSurface.IsTwoPMarked.OfEdges A`: the condition on a surface and on the set
  `A` of its boundary edges.
* `Skein.BoundaryEdgeSurface.IsTwoPMarked M`: the marked surface `M` is 2P-marked.
-/

open scoped Manifold ContDiff

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The surface `S` is connected, the set `A` of its boundary edges has at least two elements,
and every component of the boundary of `S` contains an element of `A`. -/
def IsTwoPMarked.OfEdges (A : Set (Set S)) : Prop :=
  ConnectedSpace S ∧ A.Nontrivial ∧
    ∀ x ∈ (𝓡∂ 2).boundary S, ∃ a ∈ A, a ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) x

variable [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The marked surface `(S, A)` is a **2P-marked surface**: the surface `S` is connected, it has
at least two boundary edges, and it has no inner puncture, that is, every component of the
boundary of `S` contains a boundary edge (`Skein.BoundaryEdgeSurface.IsTwoPMarked.OfEdges`).

The punctures of a marked surface are the components of the complement of the boundary edges in
the boundary, and an inner puncture is one that is a circle: a component of the boundary that
carries no boundary edge.  The condition bears on the surface and on the set of its boundary
edges, not on the orientation nor on the parametrisations of the edges.

See more: karuo-korinman-semi-weight p.32
Convention: the definition of Section 5, for a connected surface, is taken; the glossary of the source asks for two boundary edges in each connected component instead, which is the same for a connected surface. -/
def IsTwoPMarked (_M : BoundaryEdgeSurface S A) : Prop :=
  IsTwoPMarked.OfEdges A

end Skein.BoundaryEdgeSurface
