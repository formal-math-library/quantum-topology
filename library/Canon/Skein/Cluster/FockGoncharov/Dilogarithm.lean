import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The quantum dilogarithm as a formal power series

The quantum dilogarithm of Fock and Goncharov is the series
`Ψ_q(x) = ∏_{a ≥ 1} (1 + q^{2a-1} x)⁻¹ = 1 / ((1 + q x) (1 + q³ x) (1 + q⁵ x) ⋯)`
in two commuting variables `q` and `x`.  Expanded in powers of `x` it is
`Ψ_q(x) = ∑_{n ≥ 0} (-q)^n / ((1 - q²) (1 - q⁴) ⋯ (1 - q^{2n})) x^n`,
and this expansion is taken here as its definition.  The source works with coefficients in the
Laurent series `ℤ((q))`; the coefficients of `Ψ_q(x)` are power series in `q`, and the series is
defined here over the power series in `q` with coefficients in any commutative ring.

## Main definitions

* `PowerSeries.quantumDilogarithm R`: the series `Ψ_q(x)`, a power series in `x` whose
  coefficients are power series in `q` over `R`.
* `PowerSeries.quantumDilogarithmShiftRatio R a`: the quotient `Ψ_q(q^{2a} x) / Ψ_q(x)`.
* `PowerSeries.qDilogarithm A`: the series `∑_{n ≥ 1} ((-1)^n / n) (q^n / (1 - q^{2n})) x^n` over
  a `ℚ`-algebra `A`.

The difference relation `Ψ_q(q² x) = (1 + q x) Ψ_q(x)`, the fact that it determines `Ψ_q(x)` up
to a factor free of `x`, and the product formula are proved in the test file of this module.
-/

noncomputable section

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The quantum dilogarithm `Ψ_q(x) = ∏_{a ≥ 1} (1 + q^{2a-1} x)⁻¹`, expanded in powers of `x`:
the coefficient of `x^n` is `(-q)^n / ((1 - q²) (1 - q⁴) ⋯ (1 - q^{2n}))`.  It is a power series
in `x` whose coefficients are power series in `q`: the variable `X` of the inner ring `R⟦X⟧` is
`q`, and the variable of the outer ring is `x`. -/
def quantumDilogarithm : PowerSeries (PowerSeries R) :=
  mk fun n => (-X : PowerSeries R) ^ n *
    invOfUnit (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) 1

/-- The quotient `Ψ_q(q^{2a} x) / Ψ_q(x)` of the quantum dilogarithm with its argument rescaled
by `q^{2a}` by the quantum dilogarithm itself. -/
def quantumDilogarithmShiftRatio (a : ℕ) : PowerSeries (PowerSeries R) :=
  rescale ((X : PowerSeries R) ^ (2 * a)) (quantumDilogarithm R) *
    invOfUnit (quantumDilogarithm R) 1

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The series `∑_{n ≥ 1} ((-1)^n / n) (q^n / (1 - q^{2n})) x^n` over a `ℚ`-algebra `A`, a power
series in `x` whose coefficients are power series in `q`. -/
def qDilogarithm : PowerSeries (PowerSeries A) :=
  mk fun n => if n = 0 then 0 else
    C (algebraMap ℚ A ((-1 : ℚ) ^ n / n)) * (X : PowerSeries A) ^ n *
      invOfUnit (1 - (X : PowerSeries A) ^ (2 * n)) 1

/-- The coefficient of `x^n` in the quantum dilogarithm. -/
@[simp]
theorem coeff_quantumDilogarithm (n : ℕ) :
    coeff n (quantumDilogarithm R) = (-X : PowerSeries R) ^ n *
      invOfUnit (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) 1 :=
  coeff_mk _ _

/-- The coefficient of `x^n` in the series `PowerSeries.qDilogarithm`. -/
@[simp]
theorem coeff_qDilogarithm (n : ℕ) :
    coeff n (qDilogarithm A) = if n = 0 then 0 else
      C (algebraMap ℚ A ((-1 : ℚ) ^ n / n)) * (X : PowerSeries A) ^ n *
        invOfUnit (1 - (X : PowerSeries A) ^ (2 * n)) 1 :=
  coeff_mk _ _

end PowerSeries
