import Canon.Published2.BarycentricSubdivision.Coordinate
import Canon.Published2.Triangulation.Carrier
import Mathlib.Data.Finsupp.Fintype

/-!
# The two handlebodies of a triangulated 3-manifold

A triangulation of a closed 3-manifold gives a Heegaard splitting of the manifold. One side is a
regular neighbourhood of the 1-skeleton, and the other one is a regular neighbourhood of the dual
graph, which has a vertex in every tetrahedron and an edge through every triangle.

A point of the manifold lies in the interior of one simplex of the first barycentric subdivision,
and its barycentric coordinates there belong to the barycentres of simplices of the triangulation.
The barycentres of the vertices and edges span the 1-skeleton, and those of the triangles and
tetrahedra span the dual graph.

## Main definitions

* `Published2.Triangulation.barycentreCoord T x s`: the barycentric coordinate of the point `x` at
  the barycentre of the simplex `s`.
* `Published2.Triangulation.lowerHandlebody T`: the regular neighbourhood of the 1-skeleton.
* `Published2.Triangulation.upperHandlebody T`: the regular neighbourhood of the dual graph.
-/

noncomputable section

namespace Published2.Triangulation

variable {M : Type*} [TopologicalSpace M]

/-- The **barycentric coordinate** of a point `x` of a triangulated space at the barycentre of the
simplex `s` of the triangulation `T`, with respect to the first barycentric subdivision of `T`.

See more: standard notion (barycentric coordinates in the first barycentric subdivision)
See more: izmestiev-joswig-branched-coverings-triangulations p.31 -/
def barycentreCoord (T : TriangulationB M) (x : M) (s : Finset (Fin T.numVertices)) : ℝ :=
  BarycentricSubdivision.coordinate T.complex.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm (barycentricCoord T x)) s

/-- The **lower handlebody** of a triangulated closed 3-manifold `M`, a regular neighbourhood of the
1-skeleton and one side of the natural Heegaard splitting of `M`: the points whose coordinates at
the barycentres of the vertices and of the edges have a sum of at least one half.

See more: cfw-positivity-universal-pairing p.80
Convention: any two regular neighbourhoods of the 1-skeleton are isotopic, and this one is bounded by the middle level between the 1-skeleton and the dual graph; the triangulated space may be any. -/
def lowerHandlebody (T : TriangulationB M) : Set M :=
  {x | 1 / 2 ≤ ∑ s with s.card ≤ 2, barycentreCoord T x s}

/-- The **upper handlebody** of a triangulated closed 3-manifold `M`, the other side of the natural
Heegaard splitting of `M` and a regular neighbourhood of the dual graph of the triangulation: the
points whose coordinates at the barycentres of the triangles and of the tetrahedra have a sum of at
least one half.

See more: cfw-positivity-universal-pairing p.80
Convention: the two handlebodies meet in the middle level between the 1-skeleton and the dual graph; the triangulated space may be any. -/
def upperHandlebody (T : TriangulationB M) : Set M :=
  {x | 1 / 2 ≤ ∑ s with 3 ≤ s.card, barycentreCoord T x s}

end Published2.Triangulation

end
