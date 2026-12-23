/-
The face pairing of a triangulation by glued tetrahedra.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The face pairing of a triangulation

A triangulation by glued tetrahedra lists its faces, each with the two sides that form it.  Read
from the sides, the same data say for every side of every tetrahedron to which side it is glued, and
how.

## Main definitions

* `Published2.FacePairing.facePairing`: the face pairing of a triangulation.
-/

namespace Published2.FacePairing

open TuraevViro

variable {M : Type*} [TopologicalSpace M]

/-- The face pairing of a triangulation by glued tetrahedra: every side of every tetrahedron is
paired with the side to which it is glued, by the bijection between the vertices of the two
tetrahedra that induces the affine gluing map.

See more: rst-traversing-three-manifold p.11
Convention: the side `(t, a)` is the triangle of `t` opposite to its vertex `a`, and the bijection carries `a` to the vertex opposite to the partner; at ideal vertices, where the tetrahedra are truncated, the pairing is that of the whole tetrahedra. -/
def facePairing (T : GluedTetrahedra M) : TetrahedralGluing T.Tet where
  partner s := T.neighbourSide s.1 s.2
  vertexMap s := T.gluingPerm s.1 s.2
  partner_partner s := T.neighbourSide_neighbourSide s.1 s.2
  partner_ne s := T.neighbourSide_ne s.1 s.2
  vertexMap_self s := T.gluingPerm_apply_self s.1 s.2
  vertexMap_partner s := T.gluingPerm_neighbourSide s.1 s.2

end Published2.FacePairing
