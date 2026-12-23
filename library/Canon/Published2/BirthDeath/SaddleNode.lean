import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard unfolding of a saddle-node

A vector field that depends on a parameter has no zero near a point before a certain value of the
parameter, and two zeros after it. At this value the point is a saddle-node: along one line the
field is quadratic, across it linear. This file has the model of such a family.

## Main definitions

* `Published2.BirthDeath.saddleNodeField a μ s`: the vector field `(a x₀² + μ, s₁ x₁, …, sₙ xₙ)`.
-/

namespace Published2.BirthDeath

/-- The **standard unfolding of a saddle-node** on `ℝⁿ⁺¹`: the vector field with the components
`(a x₀² + μ, s₁ x₁, …, sₙ xₙ)`, for `a ≠ 0` and rates `sᵢ ≠ 0`. On the line of `x₀` it is the
unfolding `(a x₀² + μ) ∂/∂x₀` of the field `a x₀² ∂/∂x₀`, and across this line it is a standard
saddle. When `μ` changes its sign from that of `a` to the other one, two zeros are born at the origin.

See more: jtz-naturality-mapping-class p.29
Convention: `μ` stands for `b (μ - μ̄)` of the source, and the terms of higher order are dropped; the saddle is diagonal, with any rates `sᵢ`, which are `1` and `-1` in the source. The formula is kept if `a` or a rate is `0`, which the source excludes. -/
noncomputable def saddleNodeField {n : ℕ} (a μ : ℝ) (s : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (a * x 0 ^ 2 + μ) fun i => s i * x i.succ)

end Published2.BirthDeath
