import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-!
# Loops, cuts and dual edges of the square lattice on the torus

The `L × L` square lattice on the torus has the vertices `(x, y)` with `x` and `y` in `ZMod L`, the
horizontal edges `(x, y, 0)` from `(x, y)` to `(x + 1, y)`, the vertical edges `(x, y, 1)` from
`(x, y)` to `(x, y + 1)`, and the faces `(x, y)`, named by their lower left corners. It is the
combinatorial map `CombinatorialMapB.squareTorus L`.

The dual lattice has a vertex inside each face and an edge across each edge. It is again an
`L × L` square lattice on the torus, the vertex inside the face `(x, y)` being named `(x, y)`. A
loop on the dual lattice, seen as the set of the edges that it crosses, is a cut of the lattice.

## Main definitions

* `Published.ToricCode.dualEdge`: the edge of the dual lattice that crosses a given edge.
* `Published.ToricCode.dualChain`: the chain of the dual edges of the edges of a chain.
* `Published.ToricCode.straightLoop`: the straight loops in the two directions of the lattice.
* `Published.ToricCode.straightCut`: the cuts along the straight loops of the dual lattice.
-/

namespace Published.ToricCode

/-- The edge of the dual lattice that crosses an edge of the `L × L` square lattice on the torus,
where the dual lattice is named as the lattice itself, its vertex inside the face `(x, y)` being
`(x, y)`. The horizontal edge `(x, y, 0)` is crossed by the vertical dual edge `(x, y - 1, 1)`,
which joins the face `(x, y - 1)` below the edge to the face `(x, y)` above it. The vertical edge
`(x, y, 1)` is crossed by the horizontal dual edge `(x - 1, y, 0)`, which joins the face
`(x - 1, y)` on the left of the edge to the face `(x, y)` on its right. Every edge of the dual
lattice crosses exactly one edge, so this is a bijection.

See more: dklp-topological-quantum-memory p.8
Convention: the edge (x, y, 0) joins the vertex (x, y) to (x + 1, y) and the edge (x, y, 1) joins it to (x, y + 1); a face is named by its lower left corner, and so is the dual vertex inside it; for L = 0 the lattice is that of the plane. -/
def dualEdge (L : ℕ) : ZMod L × ZMod L × Fin 2 ≃ ZMod L × ZMod L × Fin 2 where
  toFun
    | (x, y, 0) => (x, y - 1, 1)
    | (x, y, 1) => (x - 1, y, 0)
  invFun
    | (x, y, 0) => (x + 1, y, 1)
    | (x, y, 1) => (x, y + 1, 0)
  left_inv := by
    rintro ⟨x, y, i⟩
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨x, y, i⟩
    fin_cases i <;> simp

/-- The passage from the chains modulo 2 of edges of the `L × L` square lattice on the torus to
the chains of edges of the dual lattice: the chain `z` goes to the chain whose value at the dual
edge that crosses an edge `e` is `z e`. It is a linear isomorphism.

See more: dklp-topological-quantum-memory p.8
Convention: the edges of the lattice and of the dual lattice are named as in `Published.ToricCode.dualEdge`. -/
def dualChain (L : ℕ) :
    (ZMod L × ZMod L × Fin 2 → ZMod 2) ≃ₗ[ZMod 2] ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (dualEdge L).symm

/-- A straight loop of the `L × L` square lattice on the torus, as a chain modulo 2 of edges. For
`i = 0` it is the horizontal loop at height `c`, the sum of the edges `(x, c, 0)` for all `x`; for
`i = 1` it is the vertical loop at the abscissa `c`, the sum of the edges `(c, y, 1)` for all `y`.
It closes up after `L` steps and does not bound. The loops `c_{z1}` and `c_{z2}` that define the
first two of the four logical operators of the toric code are the cases `i = 0` and `i = 1`.

See more: kitaev-fault-tolerant-quantum p.4
Convention: the first loop runs horizontally and the second vertically, along straight lines; the edge (x, y, 0) joins the vertex (x, y) to (x + 1, y) and the edge (x, y, 1) joins it to (x, y + 1); for L = 0 the lattice is that of the plane and the loop is a line. -/
def straightLoop {L : ℕ} (i : Fin 2) (c : ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2
  | (x, y, j) => if j = i ∧ ![y, x] i = c then 1 else 0

/-- A straight cut of the `L × L` square lattice on the torus, as a chain modulo 2 of edges: the
edges that a straight loop of the dual lattice crosses. For `i = 0` it is the sum of the horizontal
edges `(c, y, 0)` for all `y`, crossed by a vertical loop of the dual lattice; for `i = 1` it is the
sum of the vertical edges `(x, c, 1)` for all `x`, crossed by a horizontal loop of the dual
lattice. The cut `i` meets the straight loop `i` in one edge and the other straight loop in none.
The cuts `c_{x1}` and `c_{x2}` that define the other two logical operators of the toric code are the
cases `i = 0` and `i = 1`.

See more: kitaev-fault-tolerant-quantum p.4
Convention: the cuts are numbered so that the cut i crosses the straight loop i, and they are straight; edges are named as in `Published.ToricCode.straightLoop`. -/
def straightCut {L : ℕ} (i : Fin 2) (c : ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2
  | (x, y, j) => if j = i ∧ ![x, y] i = c then 1 else 0

end Published.ToricCode
