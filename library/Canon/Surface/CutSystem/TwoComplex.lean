/-
Two-dimensional complexes given by a graph and the boundaries of the two-cells.
-/
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Two-dimensional complexes

A complex of curve systems on a surface is given by its vertices, by the moves between these and by
the relations among the moves.  Such complexes are described here by a graph together with the
closed walks along which two-cells are attached.  Homotopy of their paths is
`SimpleGraph.WalkHomotopic`.

## Main definitions

* `Surface.TwoComplex V`: the two-dimensional complexes with the vertices `V`.
-/

namespace Surface

/-- A *two-dimensional complex* with the vertices `V`: its edges make `V` a graph, and its two-cells
are attached along closed edge paths of this graph.  The two-cells are these closed walks, up to the
vertex where they begin and to the sense in which they run.

See more: standard textbooks
Convention: no loops, no multiple edges, and two-cells with the same boundary are not told apart; a two-cell is given by a closed walk round its boundary, from any vertex there and in either sense, and to list several of these walks changes no homotopy of paths and makes no further two-cells. -/
structure TwoComplex (V : Type*) extends SimpleGraph V where
  /-- The closed walks, beginning and ending at `v`, along which two-cells are attached. -/
  cells (v : V) : Set (toSimpleGraph.Walk v v)

/-- A two-dimensional complex may stand where a graph is expected, also when the type of the
vertices is not known beforehand. -/
instance : MonadLiftT TwoComplex SimpleGraph :=
  ⟨TwoComplex.toSimpleGraph⟩

end Surface
