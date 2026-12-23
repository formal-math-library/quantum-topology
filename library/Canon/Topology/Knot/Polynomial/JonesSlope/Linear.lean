import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Real.Lemmas

open scoped LaurentPolynomial

namespace ColoredJones

def linearDegreeSlopes (J : ℕ → ℤ[T;T⁻¹]) : Set ℝ :=
  {x | ∃ (p N : ℕ) (a b c : ℕ → ℚ), 0 < p ∧
    (∀ n, a (n + p) = a n ∧ b (n + p) = b n ∧ c (n + p) = c n) ∧
    (∀ n, N ≤ n → ∃ k : ℤ, (J n).degree = ((k : ℤ) : WithBot ℤ) ∧
      (k : ℚ) / 2 = a n * n ^ 2 + b n * n + c n) ∧
    MapClusterPt x Filter.atTop (fun n => ((2 * b n : ℚ) : ℝ))}

end ColoredJones
