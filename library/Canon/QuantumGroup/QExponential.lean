/-
The q-exponential of an element of a topological algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# The `q`-exponential

For a scalar `t` of a commutative ring `R` write `(j)_t = 1 + t + ⋯ + t^(j-1)` and
`(m)_t! = (1)_t (2)_t ⋯ (m)_t`.  The `q`-exponential with base `t` of an element `x` of an
`R`-algebra `A` is `∑_{m ≥ 0} x^m / (m)_t!`.

The algebra carries a topology, which says what the sum means: the topology of a completion, the
topology of pointwise convergence on the operators of a space on which `x` is locally nilpotent,
or any topology at all when `x` is nilpotent, where the sum is finite.

## Main definitions

* `QuantumGroup.qExponential t x`: the `q`-exponential with base `t` of `x`.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A]

/-- The `q`-exponential `exp_t x = ∑_{m ≥ 0} x ^ m / (m)_t!` with base `t`, a scalar of the
commutative ring `R`, of an element `x` of a topological `R`-algebra `A`.  Here
`(m)_t! = ∏_{j < m} (1 + t + ⋯ + t^j)`, the division is the multiplication by the inverse of the
image of this number in `A`, and the sum is taken unconditionally in the topology of `A`; it is
the finite sum when only finitely many terms are not `0`, as for a nilpotent `x`.

See more: lyubashenko-invariants-mcg p.23
See more: lyubashenko-invariants-mcg p.22
Convention: a term whose `(m)_t!` is not invertible in `A` is `0`; the value is `0` for a series without a sum and one of its sums, chosen by Mathlib's `tsum`, in a non-Hausdorff topology. -/
noncomputable def qExponential (t : R) (x : A) : A :=
  ∑' m : ℕ, Ring.inverse
      (algebraMap R A (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)) * x ^ m

end QuantumGroup
