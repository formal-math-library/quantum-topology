/-
The denominator of the invariant form on the weight lattice of a Cartan datum.
-/
import Canon.QuantumInvariant.WeightForm
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# The denominator of the invariant form on weights

For a Cartan datum `C` on a finite index type, the invariant form `CartanDatum.weightForm` on
the weight lattice, normalised so that the short roots have the square length `2`, takes
rational values.  Weights are integer vectors of coordinates in the fundamental weights, as in
`Canon.RootSystem.Basic`.

## Main definitions

* `CartanDatum.formDenominator`: the least positive integer `L` with `L * (x, y)` an integer
  for all weights `x`, `y`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The least positive integer `L` such that `L * (x, y)` is an integer for all weights `x`
and `y`, for the form `CartanDatum.weightForm` in which the short roots have square length `2`.
It divides every integer with this property, and the determinant of the Cartan matrix for the
datum of a simple Lie algebra.

See more: sawin-roots-of-unity p.5
Convention: `L` is the least positive integer with this property; there is one for every Cartan datum, the values of the form having a common denominator; it is 1 for a datum with a singular Cartan matrix, for which the form is 0. -/
noncomputable def formDenominator : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ x y : I → ℤ, ∃ m : ℤ, n * C.weightForm x y = m}

end CartanDatum

end QuantumGroup
