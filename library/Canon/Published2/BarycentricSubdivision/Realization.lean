/-
The polyhedra of a simplicial complex and of its barycentric subdivision.
-/
import Canon.Published2.BarycentricSubdivision.Coordinate
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finsupp.Indicator

/-!
# The polyhedron of the barycentric subdivision

The faces of a simplicial complex `K` on `V` are the vertices of its barycentric subdivision, which
is an abstract complex of its own with a polyhedron in `Finset V →₀ ℝ`.  The points of the two
polyhedra correspond to each other: a face, as a vertex of the subdivision, to its barycentre, and
so on linearly on every simplex of the subdivision.

## Main definitions

* `Published2.BarycentricSubdivision.ofSubdivision`: the map from the polyhedron of the subdivision
  to that of the complex.
* `Published2.BarycentricSubdivision.toSubdivision K`: its inverse.
* `Published2.BarycentricSubdivision.simplex c`: a simplex of the subdivision as a subset of the
  polyhedron of the complex.
* `Published2.BarycentricSubdivision.secondCoordinate K`: the barycentric coordinates with respect
  to the second barycentric subdivision.
-/

noncomputable section

namespace Published2.BarycentricSubdivision

open DefectTQFT

variable {V : Type*}

/-- The linear map that sends every face `s`, as a vertex of the first barycentric subdivision of
a complex on `V`, to the barycentre of `s`, the point with all coordinates on `s` equal and no
others.  It maps the polyhedron of the subdivision bijectively onto that of the complex.

See more: standard textbooks -/
def ofSubdivision : (Finset V →₀ ℝ) →ₗ[ℝ] V →₀ ℝ :=
  Finsupp.linearCombination ℝ fun s => Finsupp.indicator s fun _ _ => (s.card : ℝ)⁻¹

/-- The point of the polyhedron of the first barycentric subdivision of `K` that corresponds to the
point `x` of the polyhedron of `K`: it has the barycentric coordinates of `x` at the barycentres of
the faces.

See more: standard textbooks
Convention: the value is zero at a point that does not lie in the polyhedron of `K`. -/
def toSubdivision (K : PreAbstractSimplicialComplex V) (x : V →₀ ℝ) : Finset V →₀ ℝ :=
  Finsupp.ofSupportFinite (coordinate K x) <| by
    unfold coordinate
    split_ifs with h
    · exact h.choose.hasFiniteSupport
    · exact Function.hasFiniteSupport_zero

/-- The simplex of the first barycentric subdivision with the vertices in `c`, as a subset of the
polyhedron of the complex that is subdivided: the convex hull of the barycentres of the faces in
the chain `c`.

See more: standard textbooks -/
def simplex (c : Finset (Finset V)) : Set (V →₀ ℝ) :=
  convexHull ℝ ((fun s => ofSubdivision (Finsupp.single s 1)) '' (c : Set (Finset V)))

/-- The barycentric coordinate of the point `x` of the polyhedron of `K` with respect to the vertex
of the second barycentric subdivision that belongs to the chain of faces `c`, a simplex of the first
subdivision.

See more: standard textbooks
Convention: the value is zero at a point that does not lie in the polyhedron of `K`. -/
def secondCoordinate (K : PreAbstractSimplicialComplex V) (x : V →₀ ℝ)
    (c : Finset (Finset V)) : ℝ :=
  coordinate (barycentricSubdivision K) (toSubdivision K x) c

end Published2.BarycentricSubdivision
