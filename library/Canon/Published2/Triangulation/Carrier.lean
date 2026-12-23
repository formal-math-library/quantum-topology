import Canon.Triangulation.Basic

/-!
# Barycentric coordinates on a triangulated space

A triangulation of a space gives its points the barycentric coordinates of the corresponding points
of the polyhedron. The vertices with a nonzero coordinate are those of the smallest simplex that
contains the point.

## Main definitions

* `Published2.Triangulation.barycentricCoord T x v`: the barycentric coordinate of the point `x`
  with respect to the vertex `v` of the triangulation `T`.
* `Published2.Triangulation.carrier T x`: the vertices of the smallest simplex of `T` that contains
  the point `x`.
-/

noncomputable section

namespace Published2.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- The **barycentric coordinate** of the point `x` of a triangulated space with respect to the
vertex `v` of the triangulation. The homeomorphism of the triangulation carries exactly one point of
the polyhedron to `x`, and this point is a combination of the vertices of a simplex with
non-negative coefficients of sum one. The coordinate is the coefficient of `v`, or zero if `v` is
no vertex of this simplex.

See more: standard textbooks -/
def barycentricCoord (T : TriangulationB X) (x : X) (v : Fin T.numVertices) : ℝ :=
  (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v

/-- The **carrier** of the point `x` of a triangulated space: the vertices with respect to which `x`
has a nonzero barycentric coordinate. They are the vertices of the smallest simplex of the
triangulation that contains `x`, the one with `x` in its interior.

See more: standard textbooks -/
def carrier (T : TriangulationB X) (x : X) : Finset (Fin T.numVertices) :=
  {v | barycentricCoord T x v ≠ 0}

end Published2.Triangulation
