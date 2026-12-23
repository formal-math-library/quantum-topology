/-
Two-chains on a toroidal grid: their multiplicities at the dots and at the points of a grid state.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect
import Canon.Grid.State
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs

/-!
# Domains on a toroidal grid

A domain on the torus of a grid diagram of grid number `n` is a combination of its `n * n` squares
with integer coefficients: a function `D` of the column and the row of a square.  The square in
column `i` and row `j` has the crossing of the vertical circle `i` with the horizontal circle `j` as
its lower left corner.

## Main definitions

* `Published2.GridDomain.localMultiplicity D i j`: the mean of the coefficients around a crossing.
* `Published2.GridDomain.pointMeasure D x`: its sum over the points of a grid state.
* `Published2.GridDomain.whiteCount G D`, `Published2.GridDomain.blackCount G D`: the sums of the
  coefficients of the squares with white, or with black dots.
* `Published2.GridDomain.interiorCount r x`: the number of points of a grid state in a rectangle.

The domain of a rectangle `r` of the torus is `r.chain`.
-/

namespace Published2.GridDomain

variable {n : ℕ}

/-- The *local multiplicity* `p_x(D)` of the domain `D` at the crossing `x` of the vertical circle
`i` with the horizontal circle `j`: the mean of the coefficients of the four squares around it.

See more: manolescu-ozsvath-sarkar-combinatorial p.3 -/
def localMultiplicity [NeZero n] (D : Fin n × Fin n → ℤ) (i j : Fin n) : ℚ :=
  (D (i, j) + D (i - 1, j) + D (i - 1, j - 1) + D (i, j - 1)) / 4

/-- The *point measure* `P_x(D)` of the domain `D` at the grid state `x`: the sum of its local
multiplicities at the points of `x`.

See more: manolescu-ozsvath-sarkar-combinatorial p.3 -/
def pointMeasure [NeZero n] (D : Fin n × Fin n → ℤ) (x : Grid.State n) : ℚ :=
  ∑ i, localMultiplicity D i (x i)

/-- The number `W(D)` of *white dots* in the domain `D`, each counted with the coefficient of its
square.

See more: manolescu-ozsvath-sarkar-combinatorial p.3
Convention: white dots are the `O`s of `Grid.Diagram`. -/
def whiteCount (G : Grid.Diagram n) (D : Fin n × Fin n → ℤ) : ℤ :=
  ∑ i, D (i, G.O i)

/-- The number `B(D)` of *black dots* in the domain `D`, each counted with the coefficient of its
square.

See more: manolescu-ozsvath-sarkar-combinatorial p.3
Convention: black dots are the `X`s of `Grid.Diagram`. -/
def blackCount (G : Grid.Diagram n) (D : Fin n × Fin n → ℤ) : ℤ :=
  ∑ i, D (i, G.X i)

/-- The number `#(x ∩ Int r)` of the points of the grid state `x` in the interior of the rectangle
`r` of the torus.  The rectangle is empty when this number is zero.

See more: most-combinatorial-link-floer p.3
Convention: points on the sides of the rectangle do not count. -/
def interiorCount (r : Grid.RectB n) (x : Grid.State n) : ℕ :=
  Fintype.card {i // Grid.InOpenArc r.left r.right i ∧ Grid.InOpenArc r.bottom r.top (x i)}

end Published2.GridDomain
