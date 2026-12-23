/-
Triangulations by one and by two tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Triangulations by one and by two tetrahedra

Two small triangulations by glued tetrahedra.  Two tetrahedra with their boundaries identified make
up the three-sphere, and one tetrahedron closes up to the lens space `L(4, 1)` when a rotation of
its vertices glues two of its sides to the other two.

## Main definitions

* `Published3.doubledTetrahedron I`: the double of a tetrahedron, with the vertices `I` ideal.
* `Published3.rotatedTetrahedron`: the tetrahedron with its sides glued by a rotation.

They triangulate the spaces obtained by the gluing, `Published3.DoubledSpace I` and
`Published3.RotatedSpace`.
-/

open TuraevViro

namespace Published3

/-- The space obtained from two copies of the tetrahedron, truncated at the vertices `a` with `I a`,
by gluing each side of the first to the same side of the second by the identity. -/
def DoubledSpace (I : Fin 4 → Prop) : Type :=
  GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ => I

instance (I : Fin 4 → Prop) : TopologicalSpace (DoubledSpace I) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The **double of a tetrahedron**: the triangulation by two tetrahedra in which each side of the
first is glued to the same side of the second by the identity of the vertices.  The vertices `a`
with `I a` are ideal, that is, cut off in both tetrahedra.  Without ideal vertices it is the
triangulation of the three-sphere by two tetrahedra.

See more: standard textbooks
Convention: the triangulated space is the one obtained by the gluing, which is the three-sphere up to homeomorphism when no vertex is ideal. -/
def doubledTetrahedron (I : Fin 4 → Prop) : GluedTetrahedra (DoubledSpace I) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ := I
  ideal_perm _ _ _ := Iff.rfl
  homeo := .refl _

/-- The sides of the two faces of `Published3.rotatedTetrahedron`: those opposite to the vertices
`0` and `1` of the tetrahedron form the first face, and those opposite to `2` and `3` the second. -/
def rotatedSide : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), ![![0, 1], ![2, 3]] p.1 (if p.2 then 1 else 0))
  invFun q := ![(0, false), (0, true), (1, false), (1, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The space obtained from one tetrahedron by gluing the side opposite to `0` to that opposite to
`1`, and the side opposite to `2` to that opposite to `3`, by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of
the vertices. -/
def RotatedSpace : Type :=
  GluedSpace rotatedSide (fun _ => finRotate 4) fun _ _ => False

instance : TopologicalSpace RotatedSpace :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The **tetrahedron with its sides glued by a rotation**: the triangulation by one tetrahedron in
which the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices glues the side opposite to `0` to that
opposite to `1`, and the side opposite to `2` to that opposite to `3`.  It has one vertex and two
edges, of degrees two and four, and it is the triangulation of the lens space `L(4, 1)` by one
tetrahedron.

See more: rst-traversing-three-manifold p.8
Convention: the triangulated space is the one obtained by the gluing, which is the lens space `L(4, 1)` up to homeomorphism; the vertices are numbered so that the gluing is the rotation. -/
def rotatedTetrahedron : GluedTetrahedra RotatedSpace where
  Tet := Unit
  Face := Fin 2
  side := rotatedSide
  perm _ := finRotate 4
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := .refl _

end Published3
