/-
Quantum integers, quantum factorials and Gaussian binomial coefficients.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Order.Ring.Int

/-!
# Quantum numbers

For a unit `v` of a commutative ring `R` this file defines the balanced (symmetric) quantum
integers `[n]_v = v^(n-1) + v^(n-3) + ⋯ + v^(1-n)`, the quantum factorials `[n]_v!` and the
Gaussian binomial coefficients `[n choose k]_v`.  All three are given without division, so that
they make sense in the Laurent polynomial ring `ℤ[v, v⁻¹]` as well as in any field.

## Main definitions

* `QuantumGroup.qInt v n`: the quantum integer `[n]_v`, for every integer `n`.
* `QuantumGroup.qFactorial v n`: the quantum factorial `[n]_v! = [1]_v [2]_v ⋯ [n]_v`.
* `QuantumGroup.qBinomial v n k`: the Gaussian binomial coefficient, by the `q`-Pascal rule.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R]

/-- The balanced quantum integer `[n]_v = (v^n - v^(-n)) / (v - v⁻¹)` of an integer `n`, written
without division as `v^(n-1) + v^(n-3) + ⋯ + v^(1-n)` for `n ≥ 0` and as `-[-n]_v` for `n < 0`.
Here `v` is a unit of a commutative ring `R`.

See more: egno-tensor-categories p.118
See more: khovanov-lauda-iii p.6
Convention: balanced form, invariant under v ↦ v⁻¹; the quantum integer of -n is the negative of the quantum integer of n. -/
def qInt (v : Rˣ) (n : ℤ) : R :=
  (n.sign : R) * ∑ k ∈ Finset.range n.natAbs, ((v ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R)

/-- The quantum factorial `[n]_v! = [1]_v [2]_v ⋯ [n]_v`, with `[0]_v! = 1`.

See more: egno-tensor-categories p.119 -/
def qFactorial (v : Rˣ) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, qInt v ((k : ℤ) + 1)

/-- The balanced Gaussian binomial coefficient `[n choose k]_v` of natural numbers `n` and `k`,
defined by the `q`-Pascal rule
`[n+1 choose k+1]_v = v^(-(k+1)) [n choose k+1]_v + v^(n-k) [n choose k]_v`.  Multiplied by
`(v^k - v^(-k)) ⋯ (v - v⁻¹)` it gives `(v^n - v^(-n)) ⋯ (v^(n-k+1) - v^(-(n-k+1)))`, it satisfies
`[n choose k]_v [k]_v! [n-k]_v! = [n]_v!` for `k ≤ n`, and it vanishes for `k > n`.

See more: berenstein-zelevinsky-quantum-cluster p.9
Convention: balanced form, invariant under v ↦ v⁻¹; the quotient of the source, formed without division by the q-Pascal rule. -/
def qBinomial (v : Rˣ) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ n, Nat.succ k =>
    ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * qBinomial v n (k + 1) +
      ((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R) * qBinomial v n k

end QuantumGroup
