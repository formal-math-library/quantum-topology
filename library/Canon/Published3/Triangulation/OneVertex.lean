/-
One-vertex triangulations.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# One-vertex triangulations

The faces of the tetrahedra of a triangulation are glued in pairs, and so the `4 n` vertices of `n`
tetrahedra may become very few points.  Often a closed 3-manifold has a triangulation with a single
vertex.

## Main definition

* `Published3.IsOneVertex g`: the triangulation given by the gluing `g` has exactly one vertex.
-/

namespace Published3

/-- A triangulation given by a gluing of tetrahedra is a **one-vertex triangulation** if it has
exactly one vertex: the vertices of all the tetrahedra are glued to one point.

See more: rst-traversing-three-manifold p.8 -/
def IsOneVertex {τ : Type*} (g : TetrahedralGluing τ) : Prop :=
  ∃! v, ∃ t a, g.vertex t a = v

end Published3
