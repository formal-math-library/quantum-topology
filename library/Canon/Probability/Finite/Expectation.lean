import Canon.Probability.Finite.Independence
import Canon.Algebra.Ring.Elementary
import Mathlib.RingTheory.Polynomial.Bernstein

open scoped ENNReal Polynomial

noncomputable section

namespace PMF

variable {Ω : Type*} [Fintype Ω]

/-- The expected value `E[X] = Σ_{ω ∈ Ω} X(ω) P(ω)` of the real random variable `X` on the finite
probability space `(Ω, P)`. Grouping by the values of `X`, it is `Σ_{s ∈ X(Ω)} s P[X = s]`.
Under a measurable structure with measurable singletons it is the integral
`∫ ω, X ω ∂P.toMeasure`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.4, unnumbered
(eq. 8.18–8.19).
Catalogue: nt-def-expected-value. -/
def expectation (P : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω, X ω * (P ω).toReal

/-- The variance `Var[X] = E[(X - μ)²]` of the real random variable `X`, where `μ = E[X]`. It
measures the spread of `X` around its expected value, and it is non-negative.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.4, p. 235,
unnumbered.
Catalogue: nt-def-variance. -/
def variance (P : PMF Ω) (X : Ω → ℝ) : ℝ :=
  P.expectation fun ω => (X ω - P.expectation X) ^ 2

/-- The covariance `Cov[X, Y] = E[XY] - E[X] E[Y]` of real random variables `X` and `Y` on the
same finite probability space. `Cov[X, X]` is `Var[X]`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.26,
unnumbered definition.
Catalogue: nt-def-covariance. -/
def covariance (P : PMF Ω) (X Y : Ω → ℝ) : ℝ :=
  P.expectation (X * Y) - P.expectation X * P.expectation Y

/-- The conditional expectation `E[X | B]` of the real random variable `X` given the event `B`:
the expected value of `X` under the conditional distribution `P(· | B)` (`PMF.filter`). It
equals `P[B]⁻¹ Σ_{ω ∈ B} X(ω) P(ω)`, and `Σ_{s ∈ X(Ω)} s P[X = s | B]`. The hypothesis `h` says
that `B` meets the support of `P`, which is Shoup's `P[B] ≠ 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.4, p. 237,
unnumbered (eq. 8.23).
Catalogue: nt-def-conditional-expectation-2. -/
def condExpectation (P : PMF Ω) (B : Set Ω) (h : ∃ ω ∈ B, ω ∈ P.support) (X : Ω → ℝ) : ℝ :=
  (P.filter B h).expectation X

end PMF

namespace ProbabilityTheory

/-- The sample mean `X̄ = (1/n) Σ_{i ∈ I} Xᵢ` of a finite family `{Xᵢ}_{i ∈ I}` of real random
variables, where `n = |I|`. It is a random variable on the common sample space. Shoup takes the
family non-empty, pairwise independent and identically distributed; those are hypotheses of the
theorems (`E[X̄] = μ`, `Var[X̄] = ν/n`, the weak law of large numbers), not of the definition.
The empty family has sample mean `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.5, p. 241,
unnumbered.
Catalogue: nt-def-sample-mean. -/
def sampleMean {Ω ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω => (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω

end ProbabilityTheory

/-- The `n`-th Bernstein approximation to `f : [0, 1] → ℝ`, the real polynomial
`B_{n,f} = Σ_{k=0}^n C(n, k) f(k/n) T^k (1 - T)^{n-k}`. Its terms are the Bernstein basis
polynomials `bernsteinPolynomial ℝ n k = C(n, k) T^k (1 - T)^{n-k}`, with `C(n, k)` the binomial
coefficient `Nat.choose`. The point `k/n` is taken in `[0, 1]` through the projection
`Set.projIcc 0 1`, which fixes it because `k ≤ n`. Any function `f` and any `n` are allowed;
`B_{0,f}` is the constant `f(0)`. Evaluated at `x ∈ [0, 1]` it is Mathlib's
`bernsteinApproximation n f x` for continuous `f`, the expected value of `f(S/n)` for `S` binomial
with parameters `n` and `x`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.27,
unnumbered construction.
Catalogue: nt-con-bernstein-polynomial. -/
def bernsteinApproxPolynomial (n : ℕ) (f : unitInterval → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) • bernsteinPolynomial ℝ n k
