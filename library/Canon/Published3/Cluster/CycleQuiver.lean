/-
The quiver that is an oriented cycle.
-/
import Mathlib.Data.Int.Notation
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The oriented cycle as a quiver

The vertices of an oriented `N`-cycle are joined by one arrow each to the next.  Its quiver is
mutation equivalent to the Dynkin quivers of type `D_N`, and it belongs to the disc with one
puncture and `N` marked points on the boundary, cut along the arcs from these points to the
puncture.

## Main definition

* `Published3.cycleQuiver`: the exchange matrix of the oriented `N`-cycle.
-/

namespace Published3

/-- The **exchange matrix of the oriented cycle** with `N` vertices.  There is one arrow from each
vertex to the next one, and from the last vertex to the first; the entry at `(i, j)` is the number
of arrows from `i` to `j` less the number of arrows from `j` to `i`.  For `N = 2` the two arrows are
opposite and cancel: the quiver has two vertices and no arrows.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.68
See more: goncharov-shen-donaldson-thomas-trasnsformations p.67
Convention: the vertices are numbered from `0` to `N - 1`, the source's from `1` to `N`; the arrows run in the direction of the numbering, which is the direction that the source's formulas for mutations of this quiver give; `N` may be any number, and there is no arrow for `N ≤ 2`. -/
def cycleQuiver (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => (if j = finRotate N i then 1 else 0) - if i = finRotate N j then 1 else 0

end Published3
