/-
The standard basis of a tensor product of irreducible modules of quantum `sl₂`.
-/
import Mathlib.Algebra.BigOperators.Fin

/-!
# States of a band of coloured strands

A strand of colour `n` stands for the irreducible module `V_n` of quantum `sl₂`, of dimension
`n + 1`, with its standard basis `e_0, …, e_n` of weight vectors, `e_a` having the weight
`n - 2 a`.  Parallel strands of the colours `j 0, …, j (m - 1)` stand for the tensor product of
their modules, and the basis vectors of the tensor product are labelled by one number for each
strand.  These labels are the states over which the state sums for the coloured Jones polynomial
run.

## Main definitions

* `Published3.QuantumSl2.BandState j`: the labels of the standard basis.
* `Published3.QuantumSl2.bandWeight x`: the weight of the basis vector with the label `x`.
-/

namespace Published3

namespace QuantumSl2

/-- The **states of a band of strands** of the colours `j 0, …, j (m - 1)`: the labels
`(x 0, …, x (m - 1))`, with `0 ≤ x i ≤ j i`, of the vectors `e_{x 0} ⊗ ⋯ ⊗ e_{x (m - 1)}` of the
standard basis of the tensor product `V_{j 0} ⊗ ⋯ ⊗ V_{j (m - 1)}`.  Here `V_n` is the
irreducible module of quantum `sl₂` of dimension `n + 1`, with the standard basis
`e_0, …, e_n`.  A band without strands has one state.

See more: garoufalidis-le-q-holonomic p.10
See more: garoufalidis-le-nahm-sums p.43
Convention: a colour is the highest weight of the module of its strand, so a strand of colour `n` has the `n + 1` states `0, …, n`, as in the second source; the first source takes the dimension as the colour. -/
abbrev BandState {m : ℕ} (j : Fin m → ℕ) : Type :=
  (i : Fin m) → Fin (j i + 1)

/-- The **weight of a state** `x` of a band of strands of the colours `j 0, …, j (m - 1)`: the sum
`∑ i, (j i - 2 x i)`.  It is the weight of the basis vector `e_{x 0} ⊗ ⋯ ⊗ e_{x (m - 1)}` of
`V_{j 0} ⊗ ⋯ ⊗ V_{j (m - 1)}`, on which the generator `K` of quantum `sl₂` at the parameter `v`
acts by `v` to this power.

See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-nahm-sums p.43
Convention: `e_0` is the vector of highest weight of a strand, and a colour is the highest weight of the module of its strand, one less than its dimension. -/
def bandWeight {m : ℕ} {j : Fin m → ℕ} (x : BandState j) : ℤ :=
  ∑ i, ((j i : ℤ) - 2 * (x i : ℕ))

end QuantumSl2

end Published3
