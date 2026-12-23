import Canon.Published3.Grid.WindingNumber
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The minesweeper matrix of a grid diagram

A planar grid diagram `G` of grid number `n` draws an oriented link in the plane, with corners at
the centres of the decorated squares. Each component of the picture winds some number of times
about every lattice point `(i, j)` of the grid. The minesweeper matrix of `G` records these numbers
as exponents, with one variable for each component of the link. Its determinant is, up to a unit
and factors `1 - t`, the Alexander polynomial of the link.

## Main definitions

* `Published.Grid.minesweeperMatrix R G`: the minesweeper matrix of `G`, with coefficients in `R`.
-/

namespace Published.Grid

/-- The minesweeper matrix of a grid diagram `G` of grid number `n`: the `n × n` matrix with the
entry `t ^ a(i, j)` at `(i, j)`. There is one variable `t_c` for every component `c` of the link,
and its exponent in `t ^ a(i, j)` is minus the winding number of `c` about the lattice point
`(i, j)`. The entries are monomials in the ring of Laurent polynomials in the variables `t_c` over
`R`, which is the additive monoid algebra of `G.Component → ℤ`.

See more: most-combinatorial-link-floer p.50
Convention: the coefficients may lie in any commutative semiring, and the first index is the vertical circle. -/
noncomputable def minesweeperMatrix (R : Type*) [CommSemiring R] {n : ℕ}
    (G : _root_.Grid.Diagram n) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra R (G.Component → ℤ)) :=
  .of fun i j => AddMonoidAlgebra.single (fun c => -Published3.Grid.windingNumber G c i j) 1

end Published.Grid
