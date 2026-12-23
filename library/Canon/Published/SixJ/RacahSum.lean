import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Racah's sum

Racah's formula writes a `6j`-symbol as the product of four triangle coefficients, which are square
roots, and one rational number, an alternating sum of quotients of factorials. This sum depends only
on the face sums and the quadrilateral sums of the six labels.

## Main definitions

* `Published.SixJ.racahSum T Q`: the alternating sum.
-/

namespace Published.SixJ

open Finset Nat

/-- *Racah's sum* for the face sums `T₀, …, T₃` and the quadrilateral sums `Q₁, Q₂, Q₃` of the six
labels of a `6j`-symbol: the sum of
`(-1) ^ z (z + 1)! / ((z - T₀)! (z - T₁)! (z - T₂)! (z - T₃)! (Q₁ - z)! (Q₂ - z)! (Q₃ - z)!)` over all
`z` with `T a ≤ z ≤ Q b` for all `a` and `b`.

See more: taylor-woodward-6j-symbols-u p.15
Original citation: Racah, Theory of complex spectra II.
See more: standard notion (Gurau, The Ponzano-Regge asymptotic of the 6j symbol: an elementary proof,
arXiv:0808.3533, §2, (1) (after Racah, 1942))
Convention: the sum of Racah, which the page generalises to arbitrary `q`; it is the case `q = 1`, where `[n]! = n!`. The seven sums are natural numbers, although the labels may be half-integers. -/
def racahSum (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) : ℚ :=
  ∑ z ∈ Icc (univ.sup T) (univ.inf' univ_nonempty Q),
    (-1) ^ z * (z + 1)! / ((∏ a, (z - T a)!) * ∏ b, (Q b - z)! : ℕ)

end Published.SixJ
