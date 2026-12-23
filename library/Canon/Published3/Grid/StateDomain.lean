/-
Domains between grid states.
-/
import Canon.Grid.State
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Domains between grid states

The `n` vertical and the `n` horizontal circles of a toroidal grid cut its torus into `n * n` little
squares.  A two-chain is recorded by the function that takes a square `(i, j)`, in column `i` and
row `j`, to its coefficient; the lower left corner of this square is the crossing of the vertical
circle `i` with the horizontal circle `j`.

## Main definitions

* `Published3.Grid.IsDomain x y p`: the two-chain `p` is a domain from the grid state `x` to the
  grid state `y`.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The coefficient in the boundary of the two-chain `p` of the edge of the horizontal circle `j`
which leads from the vertical circle `i` to the right: that of the square above the edge less that
of the square below it. -/
def horizontalBoundary (p : Fin n × Fin n → ℤ) (i j : Fin n) : ℤ :=
  p (i, j) - p (i, (finRotate n).symm j)

/-- The two-chain `p` is a **domain from the grid state `x` to the grid state `y`**: the part of its
boundary that lies on the horizontal circles has the boundary `y - x`.  At the crossing of the
vertical circle `i` with the horizontal circle `j` the boundary of this part is the coefficient of
the edge that ends there less that of the edge that begins there.

See more: most-combinatorial-link-floer p.7
Convention: the boundary of a square runs counterclockwise; the circles are numbered from the left and from the bottom, and the circle before the first one is the last. -/
def IsDomain (x y : Grid.State n) (p : Fin n × Fin n → ℤ) : Prop :=
  ∀ i j, horizontalBoundary p ((finRotate n).symm i) j - horizontalBoundary p i j =
    (if y i = j then 1 else 0) - if x i = j then 1 else 0

end Grid

end Published3
