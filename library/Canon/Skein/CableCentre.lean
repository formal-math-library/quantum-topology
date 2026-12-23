/-
The centres of the parallel strands that replace one band in a cable.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic

/-!
# The strands of a cable

In a cable a band of width `[-1, 1]` is replaced by `n` parallel bands, evenly spaced: their
centres are the numbers `-1 + (2 k + 1) / n` for `k < n`, numbered in increasing order, and each
has half the half-width `1 / n` of its share of the interval.

## Main definitions

* `Skein.cableCentre n k`: the centre of the strand number `k`.
* `Skein.cableStrand n k t`: the point of the parameter `t` of that strand.
-/

noncomputable section

namespace Skein

/-- The centre `-1 + (2 k + 1) / n` of the strand number `k` of a cable of `n` strands in the
interval `[-1, 1]`. -/
def cableCentre (n : ℕ) (k : Fin n) : ℝ := -1 + (2 * (k : ℝ) + 1) / n

/-- The point `cableCentre n k + t / (2 n)` with the parameter `t` of the strand number `k`: for
`t` in `[-1, 1]` these points form the piece of `[-1, 1]` that the strand covers. -/
def cableStrand (n : ℕ) (k : Fin n) (t : ℝ) : ℝ := cableCentre n k + t / (2 * n)

end Skein
