/-
The total Alexander grading and the state sum of a grid diagram.
-/
import Canon.Grid.Grading
import Canon.Grid.State
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The state sum of a grid diagram

The grid states of a grid diagram carry the integer Maslov grading `Grid.Diagram.maslov` and one
Alexander grading `Grid.Diagram.alexander` for every component of the link.

## Main definitions

* `Published.Grid.totalAlexander`: the total Alexander grading of a grid state, the sum of its
  Alexander gradings over the components of the link.
* `Published.Grid.stateSum`: the signed count `∑ (-1) ^ M(x) * t ^ A(x)` of the grid states, which
  is the Alexander polynomial of the link up to elementary factors.
-/

namespace Published.Grid

variable {n : ℕ}

/-- The total Alexander grading of a grid state `x` of a grid diagram: the sum of the Alexander
gradings `A_c(x)` over all components `c` of the link that the diagram draws. For a knot it is
the Alexander grading itself.

See more: most-combinatorial-link-floer p.48
Convention: the values are rational numbers, as those of the Alexander gradings of the components; their sum is an integer. -/
def totalAlexander (G : Grid.Diagram n) (x : Grid.State n) : ℚ :=
  ∑ c : G.Component, G.alexander x c

/-- The state sum of a grid diagram: the sum over all grid states `x` of
`(-1) ^ M(x) * t ^ A(x)`, where `M` is the Maslov grading and `t ^ A(x)` is the product of the
powers `t_c ^ A_c(x)` of one variable `t_c` for every component `c` of the link. It is the
graded Euler characteristic of the complex that the grid states span over the field with two
elements.

See more: most-combinatorial-link-floer p.49
See more: most-combinatorial-link-floer p.50
Convention: exponents are rational numbers, and the monomial `t ^ s`, for a family `s` of exponents indexed by the components, is the basis element of `s` in the group algebra over the integers. -/
noncomputable def stateSum (G : Grid.Diagram n) : AddMonoidAlgebra ℤ (G.Component → ℚ) :=
  ∑ x : Grid.State n, AddMonoidAlgebra.single (G.alexander x) ((G.maslov x).negOnePow : ℤ)

end Published.Grid
