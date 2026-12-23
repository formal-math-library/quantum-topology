/-
The transfer matrices of the pieces of a knot diagram.
-/
import Canon.BorderedKnot.Minimum
import Mathlib.Data.Matrix.Basic

/-!
# Transfer matrices of the Kauffman state sum

A knot diagram cut into rows has its Kauffman states assembled from partial ones: a state of every
line between the rows and a corner at every crossing, which fit together in each row. The sum over
all Kauffman states is therefore a product of matrices, one for each row. Their indices are the
states of the line above the row and of the line below it.

## Main definitions

* `Published2.BorderedKnot.maximumMatrix R m k c`: the matrix of a maximum.
* `Published2.BorderedKnot.minimumMatrix R m k c`: the matrix of a minimum.
* `Published2.BorderedKnot.crossingMatrix w m k i`: the matrix of a crossing whose corners have the
  weights `w`.

## See more

* P. Ozsváth, Z. Szabó, *Kauffman states, bordered algebras, and a bigraded knot invariant*
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot

variable (R : Type*)

/-- The transfer matrix of a maximum. The entry of the states `x` above it and `y` below it is the
number of generators of the type DA bimodule of the maximum between these two states. The generators
do not depend on the directions of the strands; only the left end of the maximum is upward here.

See more: ozsvath-szabo-kauffman-states-bordered p.83
Convention: the two ends of the maximum are the points `c` and `c + 1` of the line below. -/
noncomputable def maximumMatrix [NatCast R] (m k c : ℕ) :
    Matrix (IdemState m k) (IdemState (m + 2) (k + 1)) R :=
  let X := maximum m k ∅ c true
  .of fun x y => (Nat.card {g : X.Gen // X.right g = x ∧ X.left g = y} : R)

/-- The transfer matrix of a minimum. The entry of the states `x` above it and `y` below it is the
number of generators of the type DA bimodule of the minimum between these two states, in its model
on partial Kauffman states. The generators do not depend on the directions of the strands; only the
left end of the minimum is upward here.

See more: ozsvath-szabo-kauffman-states-bordered p.89
Convention: the two ends of the minimum are the points `c` and `c + 1` of the line above. -/
noncomputable def minimumMatrix [NatCast R] (m k c : ℕ) :
    Matrix (IdemState m k) (IdemState (m - 2) (k - 1)) R :=
  let X := reducedMinimumOver m k ∅ c {c}
  .of fun x y => (Nat.card {g : X.Gen // X.right g = x ∧ X.left g = y} : R)

variable {R}

open Classical in
/-- The **transfer matrix of a crossing** whose corner `q` has the weight `w q`. The entry of the
states `x` above it and `y` below it is the weight of the corner that joins them in a partial
Kauffman state, and zero if no corner does.

See more: standard notion (transfer matrices of a state sum)
Convention: the row index is the state of the line above, the column index that of the line below, and an entry adds the weights of the partial Kauffman states between them. The crossing exchanges the points `i` and `i + 1`. -/
noncomputable def crossingMatrix [AddCommMonoid R] (w : Corner → R) (m k i : ℕ) :
    Matrix (IdemState m k) (IdemState m k) R :=
  .of fun x y => ∑ g : CrossingState m k i with g.upper = x ∧ g.lower = y, w g.corner

end Published2.BorderedKnot
