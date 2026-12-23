import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The series behind the Drinfeld polynomials

The eigenvalues of the operators `φ^+_{i,r}` on a highest ℓ-weight vector of a finite-dimensional
simple module over a quantum affine algebra are the coefficients of the power series
`q_i ^ deg P_i * P_i(q_i⁻² u) / P_i(u)` of a polynomial `P_i` with constant term `1`, the Drinfeld
polynomial.  The equation determines a power series with constant term `1` for every highest
ℓ-weight, also when the module has infinite dimension.

## Main definitions

* `Published2.QuantumLoop.drinfeldSeries b Φ`: the power series `P` with constant term `1` and
  `Φ(u) P(u) = Φ(0) P(b u)`.
-/

noncomputable section

namespace Published2.QuantumLoop

variable {K : Type*} [Field K] (b : K) (Φ : PowerSeries K)

/-- The coefficients `Pₙ` of the power series `P` with `Φ(u) P(u) = Φ(0) P(b u)`: the first is `1`,
and the equation gives `Φ₀ (bⁿ - 1) Pₙ = Φₙ P₀ + ⋯ + Φ₁ Pₙ₋₁`. -/
def drinfeldCoeff : ℕ → K
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), PowerSeries.coeff (n + 1 - k) Φ * drinfeldCoeff k) /
      (PowerSeries.constantCoeff Φ * (b ^ (n + 1) - 1))

/-- The **Drinfeld series** of a power series `Φ`: the power series `P` with constant term `1` and
`Φ(u) P(u) = Φ(0) P(b u)`.  When `b = q_i⁻²` and the coefficients of `Φ` are the eigenvalues of
`φ^+_{i,r}`, `r ≥ 0`, on a highest ℓ-weight vector of a finite-dimensional simple module over a
quantum affine algebra, it is the Drinfeld polynomial `P_i` of the module.

The coefficients that the equation does not determine are zero: all but the first one when
`Φ(0) = 0`, and that of `uⁿ` when `bⁿ = 1`.

See more: chari-a-n-pressley-quantum-affine-algebras p.10
Convention: for `Φ(0) ≠ 0` and `b` not a root of unity, as in the source, there is exactly one such series; elsewhere the coefficients that the equation does not determine are taken to be zero. The field is arbitrary, and `Φ` need not be the expansion of a rational function. -/
def drinfeldSeries : PowerSeries K :=
  PowerSeries.mk (drinfeldCoeff b Φ)

end Published2.QuantumLoop
