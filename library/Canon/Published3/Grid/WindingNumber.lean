import Canon.Grid.Diagram
import Canon.Grid.State

/-!
# Winding numbers in a grid diagram

The Alexander function of a grid diagram can be read off from the winding numbers of its link about
the crossings of the lines of the grid.

## Main definitions

* `Published3.Grid.windingNumber G c i j`: the winding number of the component `c` of the link of
  `G` about the lattice point `(i, j)`.
* `Published3.Grid.stateWinding G c x`: the sum of these numbers over the points of the state `x`.
-/

namespace Published3.Grid

open Finset

variable {n : ℕ}

/-- The **winding number** of the component `c` of the link of the grid diagram `G` about the
lattice point `(i, j)`. The diagram stands with its bottom left corner at the origin and its squares
have side one, so that the link runs on the vertical line at `k + 1/2` from the height `X k + 1/2`
to the height `O k + 1/2`. The winding number is counted on the ray from the lattice point to the
left: it is the number of vertical segments of `c` that cross this ray downwards less the number of
those that cross it upwards.

See more: manolescu-ozsvath-sarkar-combinatorial p.3
See more: most-combinatorial-link-floer p.50
Convention: the function `a` of the sources is minus this number; for a link it has one coordinate for every component `c`. -/
def windingNumber (G : Grid.Diagram n) (c : G.Component) (i j : ℕ) : ℤ :=
  (#{k ∈ G.columns c | k.val < i ∧ G.O k < j ∧ j ≤ G.X k} : ℤ) -
    #{k ∈ G.columns c | k.val < i ∧ G.X k < j ∧ j ≤ G.O k}

/-- The sum of the winding numbers of the component `c` about the points of the grid state `x`. The
Alexander function of the component is a constant less this sum.

See more: most-combinatorial-link-floer p.50
See more: manolescu-ozsvath-sarkar-combinatorial p.3 -/
def stateWinding (G : Grid.Diagram n) (c : G.Component) (x : Grid.State n) : ℤ :=
  ∑ i : Fin n, windingNumber G c i (x i)

end Published3.Grid
