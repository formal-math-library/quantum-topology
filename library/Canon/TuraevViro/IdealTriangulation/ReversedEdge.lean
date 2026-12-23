/-
Reversed edges of glued tetrahedra.
-/
import Canon.TuraevViro.IdealTriangulation

/-!
# Reversed edges

Let tetrahedra be glued along pairs of sides.  Following the gluings around an edge may lead back to
the same edge with its two ends exchanged.  Then each point of the edge is glued to its mirror image
in the midpoint, and near the midpoint the glued space is a cone on the projective plane in place of
a ball.

## Main definitions

* `ComparisonTheorems.IdealTriangulation.IsReversedEdge T t b c`: the edge from `b` to `c` of the
  tetrahedron `t` is glued to itself with its ends exchanged.
-/

open TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- The edge of the tetrahedron `t` that runs from the vertex `b` to the vertex `c` is *reversed* by
the triangulation `T`: a chain of gluings of sides, each of them followed forwards or backwards,
takes this edge to itself in the opposite direction, `b` to `c` and `c` to `b`.

See more: rst-traversing-three-manifold p.11
See more: rst-traversing-three-manifold p.2 -/
def IsReversedEdge {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet)
    (b c : Fin 4) : Prop :=
  b ≠ c ∧ Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b)

end ComparisonTheorems.IdealTriangulation
