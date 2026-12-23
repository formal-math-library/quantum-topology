import Canon.Published2.Hyperbolic.Hull

/-!
# The regular ideal octahedron

A regular ideal octahedron of hyperbolic 3-space has its six vertices on the sphere at infinity and
right dihedral angles. Any two of them differ by an isometry. The one given here is a cell of the
canonical decompositions of manifolds that belong to the Picard group `PSL(2, ℤ[i])`.

## Main definitions

* `Published3.Hyperbolic.idealOctahedronVertices`: the vertices, in the coordinate of the upper
  half-space model.
* `Published3.Hyperbolic.idealOctahedron`: the octahedron, the hyperbolic convex hull of the
  vertices.
-/

namespace Published3.Hyperbolic

open scoped OnePoint

/-- The six vertices of a regular ideal octahedron of hyperbolic 3-space, as points `∞` or `z` of
the sphere at infinity `ℂ ∪ {∞}` of the upper half-space model. One vertex is `∞`. The opposite
vertex `(1 + i) / 2` is the centre of the square with the corners `0`, `1`, `1 + i` and `i`, which
are the four vertices joined to both by edges.

See more: purcell-hyperbolic-knot-theory p.142
Convention: of the regular ideal octahedra, which differ by isometries, the one is taken that is a cell for the Picard group, with the Gaussian integers of a unit square among its vertices. -/
def idealOctahedronVertices : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((1 + Complex.I : ℂ) : OnePoint ℂ),
    ((Complex.I : ℂ) : OnePoint ℂ), (((1 + Complex.I) / 2 : ℂ) : OnePoint ℂ)}

/-- The **regular ideal octahedron** of hyperbolic 3-space: the ideal octahedron all of whose
dihedral angles are right. It is the hyperbolic convex hull of its six vertices at infinity.

See more: purcell-hyperbolic-knot-theory p.142
Convention: of the regular ideal octahedra, which differ by isometries, the one with the vertices `idealOctahedronVertices` is taken; it is a closed subset of the upper half-space, without its ideal vertices. -/
def idealOctahedron : Set _root_.Hyperbolic.UpperHalfSpace :=
  Published2.Hyperbolic.hull (Sum.inr '' idealOctahedronVertices)

end Published3.Hyperbolic
