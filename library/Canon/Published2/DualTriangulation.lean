/-
Triangulations by glued tetrahedra that are dual to a given spine.
-/
import Canon.Published2.DualSpine.Basic

/-!
# The triangulation dual to a spine

Special spines and triangulations by glued tetrahedra are dual to each other: the vertices, edges
and faces of the spine correspond to the tetrahedra, triangles and edges of the triangulation.

## Main definition

* `Published2.DualTriangulation.IsDual g X`: the triangulation `g` and the spine `X` are dual.
-/

namespace Published2.DualTriangulation

/-- The triangulation given by the gluing of tetrahedra `g` and the spine `X` are **dual**: the
space `X` is homeomorphic to the dual spine of `g`, the union of the butterflies of its tetrahedra.

Convention: the spine is a space of its own, without an embedding in a 3-manifold.

See more: rst-traversing-three-manifold p.17 -/
def IsDual {τ : Type*} (g : TetrahedralGluing τ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ DualSpine.dualSpine g)

end Published2.DualTriangulation
