/-
Simplicial maps between triangulated spaces.
-/
import Canon.Published2.Triangulation.Carrier

/-!
# Simplicial maps between triangulated spaces

A map between two triangulated spaces is simplicial if it sends vertices to vertices and is linear
in the barycentric coordinates of every simplex.  It is then determined by the map of the vertices.
If that map is injective, the simplicial map is an embedding, which only renumbers the coordinates.

## Main definitions

* `Published2.Triangulation.IsSimplicialMap T T' φ f`: the map `f` is simplicial, and `φ` is its map
  of the vertices.
-/

namespace Published2.Triangulation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `f` from the space `X`, triangulated by `T`, to the space `Y`, triangulated by `T'`, is
the **simplicial map** with the vertex map `φ`: the point with the barycentric coordinates `x v`
goes to the point `∑ v, x v • φ v`.  So the coordinate of `f x` with respect to a vertex `w` is the
sum of the coordinates of `x` with respect to the vertices that `φ` sends to `w`.

For an injective `φ` this is a simplicial embedding: its values have the same coordinates, with
respect to the renumbered vertices.

See more: Friedl, Algebraic topology I–VI, §61.1 and Proposition 61.7; Friedman, An elementary
illustrated introduction to simplicial sets, arXiv:0809.4221; Edelsbrunner, Computational Topology
course notes, III.1 -/
def IsSimplicialMap (T : TriangulationB X) (T' : TriangulationB Y)
    (φ : Fin T.numVertices → Fin T'.numVertices) (f : X → Y) : Prop :=
  ∀ x w, barycentricCoord T' (f x) w = ∑ v with φ v = w, barycentricCoord T x v

end Published2.Triangulation
