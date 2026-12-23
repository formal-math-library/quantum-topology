/-
The face of a triangulation that a face of one of its tetrahedra gives.
-/
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# The faces of a complex glued from tetrahedra

## Main definitions

* `Published2.Triangulation.face g t a`: the face of the complex that the face of the tetrahedron
  `t` opposite its vertex `a` gives.
-/

namespace Published2.Triangulation

/-- The face of the complex glued from tetrahedra that the face of the tetrahedron `t` opposite its
vertex `a` gives: the quotient map from the faces of the tetrahedra to those of the complex, under
which two of them become one exactly when they are glued together.

See more: chen-yang-volume-conjectures-rt-tv p.3 -/
def face {τ : Type*} (g : TetrahedralGluing τ) (t : τ) (a : Fin 4) : g.Face :=
  Quot.mk _ (t, a)

end Published2.Triangulation
