import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic

/-!
# Quantum integers

Symmetric quantum integers, factorials and binomial coefficients in a commutative ring with a
chosen unit `q`, defined without division.
-/

namespace Canon

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The sum `q^(n-1) + q^(n-3) + ⋯ + q^(1-n)` of `n` terms. -/
def qNat (n : ℕ) : R := ∑ j ∈ Finset.range n, ((q ^ ((n : ℤ) - 1 - 2 * j) : Rˣ) : R)

/-- The quantum integer `[n] = (q^n - q^(-n)) / (q - q⁻¹)`, as a Laurent polynomial in `q`.



-/
def qInt (n : ℤ) : R := if 0 ≤ n then qNat q n.natAbs else -qNat q n.natAbs

/-- The quantum factorial `[1][2] ⋯ [n]`.



-/
def qFactorial (n : ℕ) : R := ∏ j ∈ Finset.range n, qInt q (j + 1 : ℕ)

/-- The symmetric Gaussian binomial coefficient, by the Pascal recursion
`[n+1, k+1] = q^(k+1) [n, k+1] + q^(k-n) [n, k]`.


-/
def qBinom : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    ((q ^ ((k : ℤ) + 1) : Rˣ) : R) * qBinom n (k + 1) +
      ((q ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom n k

end Canon
