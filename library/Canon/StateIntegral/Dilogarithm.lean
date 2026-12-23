import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Faddeev's, the cyclic and the Rogers dilogarithm

The special functions in terms of which one-dimensional state integrals are evaluated at rational
values of `b ^ 2`.

## Main definitions

* `Complex.faddeevPhi b z`: Faddeev's quantum dilogarithm `Φ_b`, continued to the plane.
* `Complex.cyclicDilog n x q`: the cyclic dilogarithm `D_n(x; q)`.
* `Complex.cyclicDilogFull n x q`: its variant with the factor of index `n`.
* `Complex.rogersDilogAt z ℓ`: the Rogers dilogarithm `R` computed with the logarithm `ℓ` of `z`.
-/

noncomputable section

namespace Complex

open Real in
/-- Faddeev's **quantum dilogarithm** `Φ_b`, a meromorphic function of `z` for each real `b ≠ 0`;
it is the same for `b` and `-b`, so below `b` stands for `|b|`. In
the strip `|Im z| < (b + b⁻¹) / 2` it is the exponential of the integral of
`exp (-2izw) / (4 w sinh (bw) sinh (w/b))` along a horizontal line which passes above the origin and
below every other pole of the integrand, here `Im w = π min (b, b⁻¹) / 2`; there it agrees with
`Complex.faddeevDilog (π / b ^ 2)` at `-2πiz / b`. Outside the strip it is continued by the
functional equation `Φ_b(z - iβ/2) = (1 + exp (2πβz)) Φ_b(z + iβ/2)` with `β = min (b, b⁻¹)`,
applied as many times as are needed to return to the strip.

See more: standard textbooks
See more: garoufalidis-kashaev-evaluation-state-integrals p.14
Convention: b is real and not 0, usually positive (γ = π/b² on the entry; Φ_{-b} = Φ_b), where the product for Im(b²) > 0 does not apply and the integral is the definition; at b = 0, outside the domain, the default is 1, and at a pole it is 0. -/
def faddeevPhi (b : ℝ) (z : ℂ) : ℂ :=
  let a : ℝ := |b|
  let c : ℝ := π * min a a⁻¹ / 2
  let strip : ℂ → ℂ := fun u => exp (∫ t : ℝ, exp (-2 * I * u * (t + c * I)) /
    (4 * sinh (a * (t + c * I)) * sinh ((t + c * I) / a) * (t + c * I)))
  let β : ℝ := min a a⁻¹
  let n : ℕ := ⌊|z.im| / β⌋₊
  if 0 < a ∧ |z.im| < (a + a⁻¹) / 2 then strip z
  else if 0 < a ∧ 0 < z.im then strip (z - n * β * I) /
    ∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I)))
  else if 0 < a then strip (z + n * β * I) *
    ∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z + (j + 1 / 2) * β * I)))
  else 1

/-- The **cyclic dilogarithm** `D_n(x; q)`: the product over `1 ≤ k < n` of the powers
`(1 - q ^ k x) ^ (k / n)`, with principal powers. It is `1` for `n = 1`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
Convention: each fractional power is the principal one; the source leaves the n-th root open and is used here with n at least 1. -/
def cyclicDilog (n : ℕ) (x q : ℂ) : ℂ :=
  ∏ k ∈ Finset.Ico 1 n, (1 - q ^ k * x) ^ ((k : ℂ) / n)

/-- The variant `D̸_n(x; q)` of the cyclic dilogarithm: the product over `1 ≤ k ≤ n` of the powers
`(1 - x q ^ k) ^ (k / n)`, with principal powers, so it is `(1 - x q ^ n) D_n(x; q)`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
Convention: each fractional power is the principal one; the source leaves the n-th root open and is used here with n at least 1. -/
def cyclicDilogFull (n : ℕ) (x q : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - x * q ^ k) ^ ((k : ℂ) / n)

/-- The **Rogers dilogarithm** `R(z) = Li₂(z) + log z log (1 - z) / 2 - π ^ 2 / 6` on the sheet
where `ℓ` is the logarithm of `z`, so `ℓ` is a number with `exp ℓ = z`; `Li₂` and `log (1 - z)` are
principal. The normalisation without the constant is `rogersDilogAt z (log z) + π ^ 2 / 6`.

See more: garoufalidis-kashaev-evaluation-state-integrals p.3
Convention: the standard special setting in which the source evaluates R: z off the ray [1, ∞), lifted to the cover by a chosen logarithm ℓ of z, with log(1 - z) and Li₂ principal, so a single value and not a class on all sheets; for other pairs z, ℓ the same formula is a default. -/
def rogersDilogAt (z ℓ : ℂ) : ℂ :=
  dilog z + 1 / 2 * ℓ * log (1 - z) - (Real.pi : ℂ) ^ 2 / 6

end Complex
