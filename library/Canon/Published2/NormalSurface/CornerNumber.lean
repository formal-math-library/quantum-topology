/-
Corner numbers of normal curves in a triangle.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Corner numbers

A normal curve on a triangulated surface meets each triangle in arcs that join two different sides,
so each arc is at one corner of the triangle. The numbers of arcs at the three corners are
determined by the numbers of points on the three sides.

## Main definitions

* `cornerNumber w F u`: the number of arcs at the corner `u` of the triangle `F`.
-/

namespace Published2.NormalSurface

variable {V : Type*} [DecidableEq V]

/-- The **corner number** at the vertex `u` of the triangle `F` for the numbers `w e` of points on
the edges `e`: half of the sum of the numbers on the two sides at `u` minus the number on the third
side. For a normal curve it is the number of its arcs in `F` that join the two sides at `u`.

See more: fkl-unicity p.17
See more: moon-wong-roger-yang-skein p.15
Convention: a rational number, as half-integers occur for weights that are not those of a normal curve; a triangle and its sides are given by their vertices. -/
def cornerNumber (w : Finset V → ℚ) (F : Finset V) (u : V) : ℚ :=
  (∑ a ∈ F.erase u, w {u, a} - w (F.erase u)) / 2

end Published2.NormalSurface
