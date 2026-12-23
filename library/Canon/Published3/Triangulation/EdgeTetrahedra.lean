/-
The three tetrahedra around an edge.
-/
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/-!
# The tetrahedra of a 2–3 move

A 2–3 move takes away two tetrahedra with a common triangle and puts three tetrahedra around a new
edge in their place.  Tetrahedra are given by their sets of vertices.

## Main definitions

* `Published3.edgeTetrahedron a b c i`: the tetrahedra around the new edge from `a` to `b`.
-/

namespace Published3

/-- The **three tetrahedra around the new edge** of a 2–3 move on the two tetrahedra with the common
triangle `c` and the opposite vertices `a` and `b`, as sets of vertices: each has the edge from `a`
to `b` and two vertices of the triangle, all but `c i`.

See more: ghrs-1-efficient-triangulations p.7 -/
def edgeTetrahedron {V : Type*} [DecidableEq V] (a b : V) (c : Fin 3 → V) (i : Fin 3) : Finset V :=
  {a, b} ∪ (Finset.univ.erase i).image c

end Published3
