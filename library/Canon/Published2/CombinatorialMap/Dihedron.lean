/-
The dihedron and the hosohedron, as combinatorial maps on the sphere.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Dihedra and hosohedra

Two polygons with `n` sides, glued to each other along their boundaries, make a sphere with `n`
vertices and `n` edges on its equator.  This cell decomposition is the dihedron.  In the dual
decomposition, the hosohedron, `n` edges run from pole to pole and cut the sphere into `n` polygons
with two sides.  Small numbers are allowed: for `n = 1` the dihedron is a loop with a polygon with
one side on each side of it, and the hosohedron is a single edge, with one polygon around it whose
two sides are glued to each other.

## Main definitions

* `Published2.CombinatorialMap.dihedron n`: the dihedron with `n` vertices.
* `Published2.CombinatorialMap.hosohedron n`: the hosohedron with `n` edges.
-/

namespace Published2.CombinatorialMap

open CombinatorialMapB

/-- The `k`-th side after a given one on the boundary of a hemisphere. -/
private theorem iterate_side {n : ℕ} (d : ZMod n × Bool) (k : ℕ) :
    (fun d : ZMod n × Bool => (bif d.2 then d.1 - 1 else d.1 + 1, d.2))^[k] d =
      (bif d.2 then d.1 - k else d.1 + k, d.2) := by
  induction k with
  | zero => obtain ⟨i, _ | _⟩ := d <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    obtain ⟨i, _ | _⟩ := d <;> simp [add_assoc, sub_sub]

/-- The **dihedron** with `n ≥ 1` vertices: the sphere made of two polygons with `n` sides by gluing
their boundaries to each other, as a combinatorial map.  The vertices `i` and the edges `i` are
numbered modulo `n` along the equator, eastwards, and the edge `i` runs from the vertex `i` to the
vertex `i + 1`.  At the vertex `i` the dart `(i, false)` leaves eastwards, along the edge `i`, and
the dart `(i, true)` westwards, along the edge `i - 1`.  The face `false`, on the left of the darts
that run eastwards, is the northern polygon, and the face `true` is the southern one.

For `n = 1` these are two polygons with one side around a loop, for `n = 3` two triangles.

See more: standard textbooks
Convention: the sphere is oriented as seen from outside, and `n = 1` and `n = 2` are allowed. -/
def dihedron (n : ℕ) [NeZero n] : CombinatorialMapB (ZMod n × Bool) (ZMod n) (ZMod n) Bool where
  rot := (Equiv.refl _).prodCongr Equiv.boolNot
  flip :=
    { toFun := fun d => (bif d.2 then d.1 - 1 else d.1 + 1, !d.2)
      invFun := fun d => (bif d.2 then d.1 - 1 else d.1 + 1, !d.2)
      left_inv := by rintro ⟨i, _ | _⟩ <;> simp
      right_inv := by rintro ⟨i, _ | _⟩ <;> simp }
  vert d := d.1
  edge d := bif d.2 then d.1 - 1 else d.1
  face d := d.2
  flip_flip := by rintro ⟨i, _ | _⟩ <;> simp
  flip_ne := by rintro ⟨i, _ | _⟩ <;> simp
  vert_surjective i := ⟨(i, false), rfl⟩
  edge_surjective i := ⟨(i, false), rfl⟩
  face_surjective s := ⟨(0, s), rfl⟩
  vert_eq_iff := by
    refine fun d d' => ⟨fun h => ?_, apply_eq_of_sameCycle fun _ => rfl⟩
    obtain h2 | h2 := Bool.eq_or_eq_not d'.2 d.2
    · exact ⟨0, Prod.ext h h2.symm⟩
    · exact ⟨1, Prod.ext h h2.symm⟩
  edge_eq_iff := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp [eq_comm, eq_sub_iff_add_eq]
  face_eq_iff := by
    refine fun d d' => ⟨fun h => ?_, apply_eq_of_sameCycle fun d => by simp [Equiv.boolNot]⟩
    refine ⟨(bif d.2 then d.1 - d'.1 else d'.1 - d.1).val, ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow,
      show ⇑(_ * _ : Equiv.Perm (ZMod n × Bool)) = _ from
        funext fun d => show _ = (bif d.2 then d.1 - 1 else d.1 + 1, d.2) by simp [Equiv.boolNot],
      iterate_side]
    obtain ⟨i, _ | _⟩ := d <;> obtain ⟨j, _ | _⟩ := d' <;> simp_all

/-- The **hosohedron** with `n ≥ 1` edges: the sphere cut into `n` polygons with two sides by `n`
edges from one pole to the other one.  It is the dual map of the dihedron with `n` vertices.

For `n = 1` it is one edge with two end points, and the only face is a polygon with two sides, which
are glued to each other.

See more: standard textbooks
Convention: the poles are the faces of the dihedron, and `n = 1` and `n = 2` are allowed. -/
def hosohedron (n : ℕ) [NeZero n] : CombinatorialMapB (ZMod n × Bool) Bool (ZMod n) (ZMod n) :=
  (dihedron n).dual

end Published2.CombinatorialMap
