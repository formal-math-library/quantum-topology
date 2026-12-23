import Canon.Manifold.DifferentialForm

/-!
# First-order differential operators on differential forms

A differential operator of order at most one sends a differential form to one whose coefficients are
combinations, with smooth coefficients, of the coefficients of the first form and their first
partial derivatives.  The exterior derivative and the products with a fixed form are examples.

## Main definitions

* `Published3.IsFirstOrderOperator I L`: the operator `L` on the forms of a manifold is a linear
  differential operator of order at most one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k l : ℕ}

/-- The operator `L`, from differential forms of degree `k` to forms of degree `l` on the manifold
`M`, is a **linear differential operator of order at most one** with smooth coefficients.  Read in
any chart, the value of `L η` at a point is the sum of `A (Dη)` and `B η`, where `Dη` is the
derivative of the form `η` read in the chart, and the linear maps `A` and `B` depend smoothly on the
point, but not on `η`.

Original citation: Wells, Differential Analysis on Complex Manifolds.
See more: standard notion (Wikipedia, Differential operator; Heitsch, The Lefschetz principle, fixed point
theory, and index theory)
Convention: only the values on smooth forms count; an operator on forms of all degrees is of order at most one when all its components are. -/
def IsFirstOrderOperator (L : ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) →
    (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] W) : Prop :=
  ∀ x₀ : M, ∃ (A : E → (E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W)
    (B : E → (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W),
    ContDiffOn ℝ ∞ A (extChartAt I x₀).target ∧ ContDiffOn ℝ ∞ B (extChartAt I x₀).target ∧
      ∀ η, Manifold.IsSmoothForm I η → ∀ z ∈ (extChartAt I x₀).target,
        Manifold.formInChartB I x₀ (L η) z =
          A z (fderivWithin ℝ (Manifold.formInChartB I x₀ η) (Set.range I) z) +
            B z (Manifold.formInChartB I x₀ η z)

end Published3
