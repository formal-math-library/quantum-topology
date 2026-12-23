/-
The two q-exponential series.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The two `q`-exponential series

For an element `q` of a commutative ring write `(j)_q = 1 + q + ⋯ + q^(j-1)` and
`(m)_q! = (1)_q (2)_q ⋯ (m)_q`.  The exponential series has two `q`-analogues,

`e_q(x) = ∑ x^m / (m)_q!` and `E_q(x) = ∑ q^(m(m-1)/2) x^m / (m)_q!`,

and `E_q(-x)` is the inverse of `e_q(x)`.

## Main definitions

* `Published3.qExpSeries q`: the series `e_q`.
* `Published3.secondQExpSeries q`: the series `E_q`.
-/

noncomputable section

namespace Published3

open Finset PowerSeries

variable {R : Type*} [CommRing R] (q : R)

/-- The **`q`-exponential series** `e_q(x) = ∑ x^m / (m)_q!` with base `q`, as a formal power series
in `x`: its coefficient at `x^m` is the inverse of the `q`-factorial `(m)_q! = (1)_q (2)_q ⋯ (m)_q`,
where `(j)_q = 1 + q + ⋯ + q^(j-1)`.

See more: lyubashenko-invariants-mcg p.23
See more: lyubashenko-invariants-mcg p.22
Convention: for any element `q` of a commutative ring; a coefficient is `0` where `(m)_q!` is no unit. -/
def qExpSeries : R⟦X⟧ :=
  PowerSeries.mk fun m => Ring.inverse (∏ j ∈ range m, ∑ l ∈ range (j + 1), q ^ l)

/-- The **second `q`-exponential series** `E_q(x) = ∑ q^(m(m-1)/2) x^m / (m)_q!` with base `q`, as a
formal power series in `x`.  The inverse of the `q`-exponential series `e_q(x)` is `E_q(-x)`, with
the coefficients `(-1)^m q^(m(m-1)/2) / (m)_q!`.

See more: standard textbooks
Convention: the notation is that of Kac and Cheung, Quantum calculus; for any element `q` of a commutative ring; a coefficient is `0` where `(m)_q!` is no unit. -/
def secondQExpSeries : R⟦X⟧ :=
  PowerSeries.mk fun m => q ^ m.choose 2 * coeff m (qExpSeries q)

end Published3

end
