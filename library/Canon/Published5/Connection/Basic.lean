import Canon.Published5.PointedGraph
import Mathlib.Analysis.Real.Sqrt

/-!
# Biunitary connections

A connection stands on four graphs. Here the upper and the lower graph are each one graph with two
kinds of vertices, even and odd ones, and the vertical edges join even vertices with even ones and
odd vertices with odd ones.

## Main definitions

* `Published5.Connection`: a biunitary connection from a graph to a graph.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Published5

/-- A biunitary connection with the upper graph `K` and the lower graph `L`: vertical edges,
possibly none, from the vertices of `K` to those of `L`, and a complex number for every cell. For
each upper left and lower right vertex the numbers form a unitary matrix, and turning a cell around
a vertical axis conjugates its number and multiplies it by the square root of a quotient of weights.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: asaeda-haagerup-exotic-subfactors p.28
Convention: the four sets of vertices are the even and the odd vertices of `K` and of `L`; the cells with an odd upper left vertex are the renormalised ones, so one unitarity condition for all cells contains both conditions of the source. -/
structure Connection (K L : PointedGraph) where
  /-- The vertical edges. -/
  Edge : K.Vertex → L.Vertex → Type
  [fintypeEdge : ∀ x z, Fintype (Edge x z)]
  [decidableEqEdge : ∀ x z, DecidableEq (Edge x z)]
  odd_of_edge : ∀ {x z}, Edge x z → L.odd z = K.odd x
  /-- The number of the cell with the given top, left, right and bottom edges. -/
  val : ∀ {x y z w}, K.Edge x y → Edge x z → Edge y w → L.Edge z w → ℂ
  conjTranspose_mul_matrix : ∀ x w, (cellMatrix @val x w)ᴴ * cellMatrix @val x w = 1
  matrix_mul_conjTranspose : ∀ x w, cellMatrix @val x w * (cellMatrix @val x w)ᴴ = 1
  val_rev : ∀ {x y z w} (k : K.Edge x y) (m : Edge x z) (m' : Edge y w) (l : L.Edge z w),
    val (K.rev k) m' m (L.rev l) =
      √(K.weight x * L.weight w / (K.weight y * L.weight z)) * conj (val k m m' l)

namespace Connection

variable {K L : PointedGraph} (α : Connection K L)

instance (x : K.Vertex) (z : L.Vertex) : Fintype (α.Edge x z) := α.fintypeEdge x z

instance (x : K.Vertex) (z : L.Vertex) : DecidableEq (α.Edge x z) := α.decidableEqEdge x z

/-- The numbers of the cells with the upper left vertex `x` and the lower right vertex `w`. -/
abbrev matrix (x : K.Vertex) (w : L.Vertex) :
    Matrix (Prolong (K.Edge x) α.Edge w) (Prolong (α.Edge x) L.Edge w) ℂ :=
  cellMatrix @α.val x w

end Connection

end Published5
