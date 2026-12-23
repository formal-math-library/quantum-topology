import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Boundaries of polygons as simplicial complexes

The boundary of an `n`-gon, `n ≥ 3`, is a triangulated circle: its simplices are the `n` corners
and the `n` edges that join neighbouring corners. Complexes are Mathlib's
`PreAbstractSimplicialComplex V`, whose simplices are given by their sets of vertices.

## Main definitions

* `Published.SimplicialComplex.IsPolygonBoundary K v`: the complex `K` is the boundary of the
  polygon with the corners `v 0, …, v (n - 1)` in this cyclic order.
* `Published.SimplicialComplex.IsNGonBoundary K n`: the complex `K` is the boundary of an `n`-gon.
-/

namespace Published.SimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The simplicial complex `K` is the *boundary of the polygon* with the corners
`v 0, v 1, …, v (n - 1)`, in this cyclic order: there are at least three corners, they are
pairwise distinct, and the simplices of `K` are the corners `v i` and the edges
`{v i, v (i + 1)}`. The index runs through `ZMod n`, so the last edge leads from `v (n - 1)`
back to `v 0`.

See more: standard textbooks
Convention: a polygon has at least three corners, as it must for its boundary to be a simplicial complex that triangulates the circle; the empty set is not counted as a simplex. -/
def IsPolygonBoundary (K : PreAbstractSimplicialComplex V) {n : ℕ} (v : ZMod n → V) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧ K.faces = {s | ∃ i : ZMod n, s = {v i} ∨ s = {v i, v (i + 1)}}

/-- The simplicial complex `K` is the *boundary of an `n`-gon*: its vertices can be arranged as
the corners of a polygon with `n ≥ 3` corners of which `K` is the boundary.

See more: standard textbooks
Convention: a polygon has at least three corners, so no complex is the boundary of an `n`-gon for `n ≤ 2`. -/
def IsNGonBoundary (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  ∃ v : ZMod n → V, IsPolygonBoundary K v

end Published.SimplicialComplex
