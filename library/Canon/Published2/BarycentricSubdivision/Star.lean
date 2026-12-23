/-
The open star of the barycentre of a face in the barycentric subdivision.
-/
import Canon.Published2.BarycentricSubdivision.Coordinate

/-!
# Open stars in the barycentric subdivision

The vertices of the first barycentric subdivision of a simplicial complex are the barycentres of
its faces.  Their open stars cover the polyhedron of the complex, one for each face, and the stars
of two different faces of the same dimension are disjoint.

## Main definitions

* `Published2.BarycentricSubdivision.openStar K s`: the open star of the barycentre of the face `s`.
-/

namespace Published2.BarycentricSubdivision

variable {V : Type*}

/-- The open star, in the first barycentric subdivision of the complex `K`, of the vertex that
belongs to the face `s`: the points of the polyhedron of `K` whose barycentric coordinate at the
barycentre of `s` is positive.  It is the union of the interiors of all simplices of the subdivision
that have the barycentre of `s` as a corner.

See more: standard textbooks -/
def openStar (K : PreAbstractSimplicialComplex V) (s : Finset V) : Set (V →₀ ℝ) :=
  {x | 0 < coordinate K x s}

end Published2.BarycentricSubdivision
