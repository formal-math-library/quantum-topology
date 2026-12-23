import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard family through a birth–death singularity

The function `x³ + s x` of one variable has two critical points for `s < 0` and none for `s > 0`.
Adding squares with signs in further variables gives the normal form of a one-parameter family of
functions near a parameter at which two critical points of consecutive indices cancel.

## Main definitions

* `Published2.BirthDeath.unfolding n k s`: the member with parameter `s` of the standard family in
  `n + 1` variables, whose critical points have the indices `k` and `k + 1`.
-/

namespace Published2.BirthDeath

/-- The **standard family through a birth–death singularity**, in `n + 1` variables and with index
`k ≤ n`.  Its member with the parameter `s` is the function
`x₀³ + s x₀ - x₁² - ⋯ - x_k² + x_{k+1}² + ⋯ + x_n²`.

See more: juhasz-tqft-via-surgery p.23
See more: jtz-naturality-mapping-class p.27
Convention: the constant term is zero, and two critical points die as `s` increases through `0`. -/
def unfolding (n k : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  x 0 ^ 3 + s * x 0 + ∑ i : Fin n, if (i : ℕ) < k then -x i.succ ^ 2 else x i.succ ^ 2

end Published2.BirthDeath
