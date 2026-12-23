import Canon.Probability.Finite.Expectation
import Canon.Analysis.Normed.Ring.AbsoluteConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic

open scoped ENNReal

noncomputable section

namespace PMF

/-- The geometric distribution with success probability `p > 0`: the distribution on the
positive integers giving `k` the probability `P(k) = q^{k-1} p`, `q = 1 - p`. It is the
distribution of the number `k` of independent Bernoulli trials with success probability `p`
executed up to and including the first success (`k - 1` failures, then a success). For `p = 1`
it is the point mass at `k = 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.1, Example 8.44.
Catalogue: nt-def-geometric-distribution. -/
def geometric (p : unitInterval) (hp : p ≠ 0) : PMF ℕ+ :=
  ⟨fun k => (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ ((k : ℕ) - 1) *
      (unitInterval.toNNReal p : ℝ≥0∞), by
    have hp0 : (unitInterval.toNNReal p : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 fun h => hp (Subtype.ext (congrArg NNReal.toReal h))
    have hq : (1 : ℝ≥0∞) - (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
        (unitInterval.toNNReal p : ℝ≥0∞) :=
      ENNReal.sub_eq_of_eq_add_rev ENNReal.coe_ne_top (by
        rw [← ENNReal.coe_add, unitInterval.toNNReal_symm_add_toNNReal, ENNReal.coe_one])
    rw [ENNReal.summable.hasSum_iff, tsum_pnat_eq_tsum_succ
      (f := fun k => (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (k - 1) *
        (unitInterval.toNNReal p : ℝ≥0∞))]
    simp only [Nat.add_sub_cancel]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hq,
      ENNReal.inv_mul_cancel hp0 ENNReal.coe_ne_top]⟩

variable {Ω : Type*}

/-- The expectation `E[X] = Σ_ω X(ω) P(ω) ∈ [0, ∞]` of a non-negative random variable `X` on a
countable sample space: the sum of a series of non-negative terms, which converges to a finite
value or diverges to `∞`, independently of the order of summation. For a real random variable
with negative values it is `E[X⁺]` (`ENNReal.ofReal` is `0` on negative reals).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.4, prose
(p. 272).
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
def lexpectation (P : PMF Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∑' ω, ENNReal.ofReal (X ω) * P ω

/-- A real random variable `X` on a countable sample space has *finite expectation* if the
series `E[X] = Σ_ω X(ω) P(ω)` converges absolutely. Then it converges, to the same value in
every order of summation.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.4, prose
(p. 272).
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
def HasFiniteExpectation (P : PMF Ω) (X : Ω → ℝ) : Prop :=
  AbsolutelySummable fun ω => X ω * (P ω).toReal

/-- The expectation `E[X] = Σ_ω X(ω) P(ω) ∈ ℝ` of a real random variable with finite expectation
(`PMF.HasFiniteExpectation`): the sum of the absolutely convergent series. Without finite
expectation the value is `0` and is not Shoup's `E[X]`. On a finite sample space it is the
expectation of `Canon.Probability.Finite.Expectation`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.4, prose
(p. 272).
Catalogue: nt-def-expectation-of-a-random-variable-over-a-countable-sample-spa. -/
def seriesExpectation (P : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑' ω, X ω * (P ω).toReal

open Classical in
/-- The expectation `E[X]` of an arbitrary real random variable `X` on a countable sample space,
from the expectations `E[X⁺], E[X⁻] ∈ [0, ∞]` of its positive and negative parts. It does not
exist (`none`) when `E[X⁺] = E[X⁻] = ∞`; otherwise it is `some (E[X⁺] - E[X⁻])`, which is `+∞`
when only `E[X⁺]` is infinite, `-∞` when only `E[X⁻]` is, and a real number when `X` has finite
expectation.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.4, unnumbered
(p. 273).
Catalogue: nt-def-expectation-of-a-general-possibly-infinite-possibly-non-exis. -/
def generalExpectation (P : PMF Ω) (X : Ω → ℝ) : Option EReal :=
  if P.lexpectation X⁺ = ∞ ∧ P.lexpectation X⁻ = ∞ then none
  else some ((P.lexpectation X⁺ : EReal) - P.lexpectation X⁻)

open Classical in
/-- The variance `Var[X] = E[(X - μ)²] ∈ [0, ∞]` of a real random variable `X` on a countable
sample space. It exists only when `X` has finite expectation `μ = E[X]`, and is `none`
otherwise; when it exists it may be finite or `∞`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.10.4, unnumbered
(p. 274).
Catalogue: nt-def-variance-2. -/
def generalVariance (P : PMF Ω) (X : Ω → ℝ) : Option ℝ≥0∞ :=
  if P.HasFiniteExpectation X then
    some (P.lexpectation fun ω => (X ω - P.seriesExpectation X) ^ 2)
  else none

end PMF
