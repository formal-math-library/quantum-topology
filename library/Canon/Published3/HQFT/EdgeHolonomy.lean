/-
The holonomies of a map along the edges of a triangulation.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.SimplicialComplex.Ordered
import Canon.Triangulation.TwistedBoundary

/-!
# Holonomies along the edges of a triangulation

Maps from a complex to a space `X = K(G, 1)` can be described by elements of `G` on its oriented
edges.  For a map that does not send the vertices to the base point `x` of `X` one first deforms it
along paths from the images of the vertices to `x`.  Every edge then becomes a loop at `x`.  State
sums for homotopy quantum field theories use these elements as degrees of colours.

## Main definition

* `Published3.edgeHolonomy φ T g δ e`: the element of the edge `e` for the map `g` and the paths
  `δ`.
-/

namespace Published3

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G] {M : Type*}
  [TopologicalSpace M]

/-- The **holonomy** along an edge of a map `g` from a space `M` with the triangulation `T` to a
space `X`, whose fundamental group at `x` is identified with `G` by `φ`.  The paths `δ` in `X` lead
from the images of the vertices to `x`.  To the edge from `i` to `j`, where `i < j`, belongs the
class of the loop at `x` that first runs back along `δ i`, then along the image of the edge, then
along `δ j`.

These elements are a characteristic system of the map.

See more: turaev-hqft-dimension-2-group-algebras p.44
See more: turaev-hqft-dimension-2-group-algebras p.45
Convention: a triangulation with numbered vertices for a regular CW-decomposition, each edge with one orientation, the other one having the inverse; loops are multiplied in the order in which they are run; at a base vertex the source's systems have a constant path, here any paths are allowed. -/
noncomputable def edgeHolonomy (φ : FundamentalGroup.Concat X x ≃* G) (T : TriangulationB M)
    (g : C(M, X)) (δ : ∀ v, Path (g (T.vertex v)) x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) : G :=
  φ (FundamentalGroup.Concat.mk
    (((δ e.1.1).symm.trans ((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map g.continuous)).trans
      (δ e.1.2)))

end Published3
