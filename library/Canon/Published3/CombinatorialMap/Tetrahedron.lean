/-
The boundary of the tetrahedron as a combinatorial map.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.CombinatorialMap.OrderThree
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.Fin.VecNotation

/-!
# The tetrahedron as a combinatorial map

The edges of the tetrahedron form the complete graph on its four corners. With the cyclic order in
which the edges leave each corner this graph is a combinatorial map, the cell decomposition of the
sphere into four triangles.

## Main definitions

* `Published3.CombinatorialMap.tetrahedron`: the combinatorial map of the tetrahedron.
-/

namespace Published3.CombinatorialMap

/-- The edge from `a` to `nextCorner a b` follows the edge from `a` to `b` anticlockwise around the
corner `a` of the tetrahedron, seen from outside. -/
def nextCorner (a b : Fin 4) : Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]] a b

/-- The boundary of the oriented tetrahedron as a **combinatorial map**: a dart runs from one of the
four corners to another one, `flip` turns it round, and `rot` is the rotation of order three to the
next dart at the same corner. A face is named by the corner opposite to it.

See more: standard textbooks
Convention: the corners `0`, `1`, `2`, `3` are in the order of the orientation, and the boundary has the orientation of the outward normal, in which the face opposite to `0` runs through `1`, `2`, `3`. -/
def tetrahedron : CombinatorialMapB (⊤ : SimpleGraph (Fin 4)).Dart (Fin 4)
    (⊤ : SimpleGraph (Fin 4)).edgeSet (Fin 4) where
  rot :=
    { toFun d := ⟨(d.fst, nextCorner d.fst d.snd), by revert d; decide⟩
      invFun d := ⟨(d.fst, nextCorner d.fst (nextCorner d.fst d.snd)), by revert d; decide⟩
      left_inv := by decide +kernel
      right_inv := by decide +kernel }
  flip := SimpleGraph.Dart.symm_involutive.toPerm
  vert d := d.fst
  edge d := ⟨d.edge, d.edge_mem⟩
  face d := nextCorner d.fst (nextCorner d.fst d.snd)
  flip_flip := SimpleGraph.Dart.symm_symm
  flip_ne := SimpleGraph.Dart.symm_ne
  vert_surjective := by decide
  edge_surjective := fun ⟨e, he⟩ => e.ind (fun a b h => ⟨⟨(a, b), h⟩, rfl⟩) he
  face_surjective := by decide
  vert_eq_iff d d' := by
    rw [SameCycle.sameCycle_iff_of_pow_three (Equiv.ext (by decide +kernel))]
    revert d d'
    decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    rw [SameCycle.sameCycle_iff_of_pow_three (Equiv.ext (by decide +kernel))]
    revert d d'
    decide +kernel

end Published3.CombinatorialMap
