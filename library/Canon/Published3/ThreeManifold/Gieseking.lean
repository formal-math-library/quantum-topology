/-
The Gieseking manifold.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# The Gieseking manifold

## Main definitions

* `Published3.gieseking`: the ideal triangulation of the Gieseking manifold by one tetrahedron.
-/

open Equiv TuraevViro

namespace Published3

/-- The two gluing maps: `0 ↦ 0, 1 ↦ 2, 2 ↦ 3`, and `0 ↦ 1, 1 ↦ 2, 3 ↦ 3`. -/
def giesekingPerm : Fin 2 → Perm (Fin 4) :=
  ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 2]

/-- The sides of the two faces, each named by the vertex opposite to it: `012` is glued to `023`,
and `013` to `123`. -/
def giesekingSide : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun x := ((), if x.2 then ![1, 0] x.1 else ![3, 2] x.1)
  invFun y := ![(1, true), (0, true), (1, false), (0, false)] y.2
  left_inv := by decide
  right_inv := by decide

/-- The **Gieseking manifold**, triangulated by one tetrahedron: the faces of the tetrahedron with
the vertices `0, 1, 2, 3` are identified in pairs, `012` with `023` and `013` with `123`, the
vertices in these orders. All vertices are ideal.

See more: rst-traversing-three-manifold p.9; chen-yang-volume-conjectures-rt-tv p.13
Convention: the manifold is compact, the tetrahedron being cut off at its vertices; its boundary is a Klein bottle. -/
abbrev gieseking : GluedTetrahedra (GluedSpace giesekingSide giesekingPerm fun _ _ => True) where
  Tet := Unit
  Face := Fin 2
  side := giesekingSide
  perm := giesekingPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end Published3
