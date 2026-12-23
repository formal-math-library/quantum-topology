import Canon.StateIntegral.Basic

/-!
# The exponent of the quantum dilogarithm at rational points

Let `M` and `N` be coprime positive integers, `b = √(M / N)` and `s = √(MN)`. At `b` Faddeev's
quantum dilogarithm has a closed form: its value at `z / (2πs) - i (b + b⁻¹) / 2` is the
exponential of a combination of `Li₂ (exp z)`, of `log (1 - exp z)` and of the logarithms of the
factors of two cyclic dilogarithms. This file defines that combination.

## Main definitions

* `Published.StateIntegral.evaluationExponent M N z`: the exponent of the closed form.
-/

noncomputable section

open Complex StateIntegral

namespace Published.StateIntegral

/-- The **exponent of the closed form** of Faddeev's quantum dilogarithm at `b ^ 2 = M / N`:
`i Li₂(e^z) / (2πMN) + (1 + iz / (2πMN)) log (1 - e^z)` minus the logarithms of the cyclic
dilogarithms `D_N(e^(z/N); q₊)` and `D_M(e^(z/M); q₋)`, which are the sums of
`(k / N) log (1 - q₊ ^ k e^(z/N))` over `0 < k < N` and of `(k / M) log (1 - q₋ ^ k e^(z/M))` over
`0 < k < M`. Here `q₊ = exp (2πiM / N)` and `q₋ = exp (2πiN / M)`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.6
Convention: M and N are coprime and positive; dilogarithm and logarithms are principal, the branch that fits wherever exp z is off the ray [1, ∞), on which the formula is a default. -/
def evaluationExponent (M N : ℕ) (z : ℂ) : ℂ :=
  I / (2 * Real.pi * M * N) * dilog (exp z) +
    (1 + I * z / (2 * Real.pi * M * N)) * log (1 - exp z) -
    ∑ k ∈ Finset.Ico 1 N, (k / N : ℂ) * log (1 - rootOfUnity M N ^ k * exp (z / N)) -
    ∑ k ∈ Finset.Ico 1 M, (k / M : ℂ) * log (1 - rootOfUnity N M ^ k * exp (z / M))

end Published.StateIntegral
