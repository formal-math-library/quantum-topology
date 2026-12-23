import Canon.StateIntegral.Dilogarithm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-dimensional state integrals and their state sums

The integral `I_{A,B}(b)` of a product of quantum dilogarithms, the integral of the figure-eight
knot, and the finite data of their evaluations at `b ^ 2 = M / N`.

## Main definitions

* `StateIntegral.integrand`, `StateIntegral.value`: the integrand and the value of `I_{A,B}(b)`.
* `StateIntegral.dilogRatioIntegrand`, `StateIntegral.dilogRatioIntegral`: the ratio
  `Φ_b(x) / Φ_b(-x)` and its integral, which is the invariant of the figure-eight knot.
* `StateIntegral.summand`: the summand `g_k(x; q)`.
* `StateIntegral.stateSum`: the state sum `G_{M,N}`.
* `StateIntegral.saddles`: the set of points summed over in the evaluation.
* `StateIntegral.sumNormSqCyclicDilog`: the sum of `|D_n(x; ξ)| ^ 2` over the `n`-th roots of `ω`.
-/

noncomputable section

open Complex

namespace StateIntegral

/-- The integrand `Φ_b(x) ^ B exp (-π i A x ^ 2)` of the state integral `I_{A,B}(b)` at the point
`x = t + iε` of the line of integration.

See more: garoufalidis-kashaev-evaluation-state-integrals p.2
Convention: b is real and positive and 0 < ε < (b + 1/b)/2, so that the line lies in the strip where the quantum dilogarithm is given by its integral; other ε and b are outside the domain. -/
def integrand (A B : ℕ) (b ε : ℝ) (t : ℝ) : ℂ :=
  faddeevPhi b (t + ε * I) ^ B * exp (-(A : ℂ) * Real.pi * I * (t + ε * I) ^ 2)

/-- The **state integral** `I_{A,B}(b)`, the integral of `Φ_b(x) ^ B exp (-π i A x ^ 2)` along the
line `Im x = ε`, for `0 < A < B`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.2
Convention: only real b > 0 is taken, the standard setting of evaluation at b² = M/N, not all complex b with b² off (-∞, 0]; the height ε of the line is an argument with 0 < ε < (b + 1/b)/2; if the integrand is not integrable the value is 0, a default outside the domain. -/
def value (A B : ℕ) (b ε : ℝ) : ℂ :=
  ∫ t : ℝ, integrand A B b ε t

/-- The ratio `Φ_b(x) / Φ_b(-x)` of quantum dilogarithms at the point `x = t + iε` of a
horizontal line.

See more: standard textbooks
Convention: b is real and positive and 0 < ε < (b + 1/b)/2; where the denominator is 0 the value is 0, which happens only outside that domain. -/
def dilogRatioIntegrand (b ε : ℝ) (t : ℝ) : ℂ :=
  faddeevPhi b (t + ε * I) / faddeevPhi b (-(t + ε * I))

/-- The integral of the ratio `Φ_b(x) / Φ_b(-x)` along the line `Im x = ε`: the form in which
Andersen and Kashaev write the state integral of the figure-eight knot. It is a constant multiple
of `value 1 2 b ε`.

See more: standard textbooks
Convention: the height ε of the line is an argument with 0 < ε < (b + 1/b)/2 for real b > 0; without integrability the value is the default 0, outside that domain. -/
def dilogRatioIntegral (b ε : ℝ) : ℂ :=
  ∫ t : ℝ, dilogRatioIntegrand b ε t

/-- The rational function `g(z) = (-z) ^ A (1 - z) ^ (-B)`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.4
Convention: at z = 1, where the function has a pole, the value is the default 0. -/
def gluingFunction (A B : ℕ) (z : ℂ) : ℂ :=
  (-z) ^ A / (1 - z) ^ B

/-- The summand `g_k(x; q)` for an integer `k`: it is `1` for `k = 0` and is multiplied by
`g(x q ^ (k + 1))` from `k` to `k + 1`. So for `k ≥ 0` it is
`(-x) ^ (A k) q ^ (A k (k + 1) / 2) / (q x; q)_k ^ B`. It is the factor by which the integrand
shifted by `i (b + b⁻¹) / 2` changes under a translation by `i b k`, at `x = exp (2πbz)`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
See more: garoufalidis-kashaev-evaluation-state-integrals p.7
Convention: negative indices are those of the quasi-periodic extension on p.7; where a factor has a pole or is zero, the value follows from the convention that division by 0 gives 0. -/
def summand (A B : ℕ) (x q : ℂ) : ℤ → ℂ
  | Int.ofNat k => ∏ j ∈ Finset.range k, gluingFunction A B (x * q ^ ((j : ℤ) + 1))
  | Int.negSucc k => (∏ j ∈ Finset.range (k + 1), gluingFunction A B (x * q ^ (-(j : ℤ))))⁻¹

/-- The root of unity `exp (2 π i M / N)`, the value of `exp (2 π i b ^ 2)` at `b ^ 2 = M / N`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.4
Convention: M and N are positive in the source; at N = 0 the value is the default 1. -/
def rootOfUnity (M N : ℕ) : ℂ :=
  exp (2 * Real.pi * I * M / N)

/-- The coupled truncated **state sum** `G_{M,N}(x, y)`: the sum over `0 ≤ k < MN` of
`g_{kP}(x; q₊) g_{kQ}(y; q₋)`, where `q₊ = exp (2πiM/N)` and `q₋ = exp (2πiN/M)`, and `P`, `Q` are
integers with `MP + NQ = 1`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
Convention: P and Q are arguments, to be taken with MP + NQ = 1; the sum does not depend on that choice on the locus used by the source. -/
def stateSum (A B M N : ℕ) (P Q : ℤ) (x y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (M * N),
    summand A B x (rootOfUnity M N) (k * P) * summand A B y (rootOfUnity N M) (k * Q)

/-- The set `S` of the points `w` with `g(exp (2πsw)) = 1` and `0 < s Im w - h < 1`, over which
the evaluation of `I_{A,B}` is summed; here `h` is the real parameter which the source calls
lambda and `s = √(MN)`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.4
Convention: s is an argument, positive in the source; h is meant generic, so that no solution lies on either edge of the band, which are excluded. -/
def saddles (A B : ℕ) (s h : ℝ) : Set ℂ :=
  {w | gluingFunction A B (exp (2 * Real.pi * s * w)) = 1 ∧ 0 < s * w.im - h ∧ s * w.im - h < 1}

/-- The sum over the complex numbers `x` with `x ^ n = ω` of the squared moduli of the cyclic
dilogarithms `D_n(x; ξ)`. It is the sum over these roots of the products over `1 ≤ j < n` of
`|1 - ξ ^ j x| ^ (2j / n)`.

See more: standard textbooks
Convention: n is at least 1 and ω has modulus 1; the roots are counted without multiplicity. -/
def sumNormSqCyclicDilog (n : ℕ) (ω ξ : ℂ) : ℝ :=
  ∑ x ∈ Polynomial.nthRootsFinset n ω, ‖cyclicDilog n x ξ‖ ^ 2

end StateIntegral
