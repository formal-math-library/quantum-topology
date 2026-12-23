/-
The second barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Published2.EdgeDegree
import Canon.Published2.GluingFlag.Subdivision
import Canon.Published2.OrderComplex.Ordered

/-!
# The second barycentric subdivision of a gluing of tetrahedra

A gluing of tetrahedra need not be a simplicial complex: a tetrahedron may be glued to itself, and
two tetrahedra may have the same vertices.  After two barycentric subdivisions it is one, the order
complex of the simplices of the first subdivision.

## Main definitions

* `Published2.GluingFlag.secondSubdivision`: the second barycentric subdivision, as a gluing.
* `Published2.GluingFlag.simplices`: the simplices of the space of a gluing.
* `Published2.GluingFlag.secondComplex`: the second barycentric subdivision, as an ordered complex.
-/

namespace Published2.GluingFlag

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The second barycentric subdivision of a gluing of tetrahedra: the barycentric subdivision of its
barycentric subdivision.

See more: rst-traversing-three-manifold p.16 -/
def secondSubdivision : TetrahedralGluing (Flag (Flag τ)) :=
  barycentricSubdivision (barycentricSubdivision g)

/-- The simplices of the space of a gluing of tetrahedra: its vertices, edges, triangles and
tetrahedra, which are the images of the faces of the tetrahedra.

See more: rst-traversing-three-manifold p.12 -/
def simplices : Set (Set g.space) :=
  {c | ∃ t s, s.Nonempty ∧ EdgeDegree.simplex g t s = c}

/-- The second barycentric subdivision of a gluing of tetrahedra as an ordered simplicial complex.
Its vertices are the simplices of the first barycentric subdivision, of which they are the
barycentres, and its simplices are the chains of these under inclusion.

See more: rst-traversing-three-manifold p.12 -/
def secondComplex : OrderedSimplicialComplex (simplices (barycentricSubdivision g)) :=
  OrderComplex.orderedComplex _

end Published2.GluingFlag
