/-
Connected crystals.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Canon.Crystal.Abstract

/-!
# Connected crystals

The crystal graph of an abstract crystal has an arrow from `b` to `f̃_i b` for every index `i` with
`f̃_i b ≠ 0`.  A crystal is connected when this graph is connected, the directions of its arrows
being forgotten.

## Main definition

* `Published3.IsConnectedCrystal C`: the crystal `C` is connected.
-/

namespace Published3

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}

/-- A crystal is connected when it has an element and any two of its elements are joined by a
finite sequence of arrows of the crystal graph, each of them followed forwards or backwards: the
crystal graph without the directions of its arrows is a connected graph.

See more: standard textbooks
Convention: the empty crystal is not connected. -/
def IsConnectedCrystal (C : AbstractCrystal α h B) : Prop :=
  (SimpleGraph.fromRel fun b b' : B => Nonempty (@Quiver.Hom B C.crystalGraph b b')).Connected

end Published3
