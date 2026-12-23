/-
The sides of the ideal triangle.
-/
import Canon.Surface.IdealTriangulation

/-!
# The sides of the ideal triangle

An ideal triangle is a closed disc without three points of its boundary circle.  What is left of
the circle consists of three open arcs, the sides of the ideal triangle.  Ideal triangulations
glue ideal triangles along their sides, and the Chekhov–Fock algebra of a triangle has one
generator for each side.

## Main definitions

* `Surface.idealTriangleSide k`: the side `k` of the ideal triangle `Surface.idealTriangle`.
-/

namespace Surface

/-- The *side* `k` of the ideal triangle, for `k : Fin 3`: the set of points of
`Surface.idealTriangle`, the closed triangle without its three vertices, whose barycentric
coordinate at the vertex `k + 2` vanishes.  It is the open segment between the vertices `k` and
`k + 1`, which are removed.

The three sides are pairwise disjoint open intervals, and together they make up the boundary of
the ideal triangle: the points with a vanishing coordinate, which are those of the boundary
circle of the closed triangle that remain after the three vertices are deleted.  Each side is
connected and open in the union of the three, so the sides are the connected components of the
boundary.

See more: fkl-unicity p.16
Convention: in the model `Surface.idealTriangle` of a closed disc without three boundary points, oriented so that the vertices `0, 1, 2` follow each other counterclockwise, the side `k` runs from the vertex `k` to the vertex `k + 1`, so the sides `0, 1, 2` are also met counterclockwise. -/
def idealTriangleSide (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {x | x ∈ idealTriangle ∧ x (k + 2) = 0}

end Surface
