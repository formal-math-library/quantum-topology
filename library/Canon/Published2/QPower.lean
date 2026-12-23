/-
The q-analogue of a power of a sum.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# The q-analogue of a power

* `Published2.qPower x a q n`: the product `(x + a) (x + a q) ⋯ (x + a q ^ (n - 1))`.
-/

namespace Published2

/-- The **q-analogue of the power** `(x + a) ^ n`: the product of the `n` factors `x + a q ^ j` with
`0 ≤ j < n`.

Original citation: Kac, Cheung, Quantum Calculus.
See more: standard notion (Koornwinder, Special functions and q-commuting variables, arXiv:q-alg/9608008,
(2.5))
Convention: a standard treatment writes the power of a difference, for which `a` is replaced by `-a`. -/
def qPower {R : Type*} [CommSemiring R] (x a q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (x + a * q ^ j)

end Published2
