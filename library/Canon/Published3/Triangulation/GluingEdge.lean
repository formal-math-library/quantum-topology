/-
The edges of a space glued from tetrahedra some of whose faces stay free.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The edges of a gluing with free faces

When tetrahedra are glued along faces, several of their edges may become one edge of the glued
space.

## Main definition

* `Published3.GluingEdge G`: the edges of the space glued from tetrahedra by `G`.
-/

namespace Published3

open TuraevViro

variable {n : ℕ} (G : PartialGluing n)

/-- One identification of edges of tetrahedra: the edge `x` lies in a face that is not free, and the
gluing of this face to its partner takes `x` to `y`. -/
def GluesEdge (x y : Fin n × TetrahedronEdge) : Prop :=
  ∃ a f σ, G.pairing (x.1, a) = some (f, σ) ∧ a ∉ x.2.1 ∧ f.1 = y.1 ∧ x.2.1.map σ = y.2.1

/-- The **edges** of the triangulated space that is glued from tetrahedra by `G`: the classes of
edges of the tetrahedra that the gluings of the faces identify.

See more: standard textbooks
Convention: faces may stay free, so that the space may have a boundary; the edges are not oriented, and an edge may be identified with itself in either direction. -/
def GluingEdge : Type :=
  Quot (GluesEdge G)

end Published3
