import Canon.Published2.GeometricComplex.Barycentric

/-!
# Level sets of piecewise-linear functions

A function on the vertices of a simplicial complex extends to a function on the polyhedron that is
linear on every simplex.

## Main definitions

* `Published2.PLLevelSet.levelSet K f c`: the points where the extension of `f` has the value `c`.
-/

namespace Published2.PLLevelSet

open Geometry

/-- The *level set* over `c` of the piecewise-linear function on the polyhedron of the simplicial
complex `K` that has the values `f v` at the vertices `v` and is linear on every simplex.  If `c` is
not among these values, it is a regular value.  Then the level set separates the vertices with
larger values from those with smaller ones.  In a triangulated three-manifold it is a surface, which
meets every tetrahedron with vertices on both sides in a triangle or a quadrilateral.

See more: standard textbooks -/
def levelSet {E : Type*} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)
    (f : K.vertices → ℝ) (c : ℝ) : Set E :=
  (↑) '' {x : K.space | GeometricComplex.linearExtension K f x = c}

end Published2.PLLevelSet
