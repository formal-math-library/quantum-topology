/-
The integral analogue, for Faddeev's quantum dilogarithm, of Ramanujan's summation formula.
-/
import Canon.StateIntegral.ComplexDilogarithm

/-!
# The beta integral of Faddeev's quantum dilogarithm

The Fourier transform of a ratio `Φ_b(x + u) / Φ_b(x + v)` of shifted quantum dilogarithms is again
a product of values of the quantum dilogarithm. This is the analogue of Ramanujan's summation
formula, and of the beta integral, with the quantum dilogarithm in place of the `q`-factorials and
of the gamma function.

## Main definitions

* `Published3.ramanujanConstant b`: the constant `ζ_o` of the formula.
* `Published3.ramanujanIntegral b u v w`: the integral.
* `Published3.ramanujanValue b u v w`: its value in closed form.
-/

open Complex

noncomputable section

namespace Published3

/-- The point `c_b = i (b + b⁻¹) / 2`, the first pole of the quantum dilogarithm `Φ_b`. -/
def dilogarithmPole (b : ℂ) : ℂ := I * (b + b⁻¹) / 2

/-- **The constant of the beta integral** of Faddeev's quantum dilogarithm `Φ_b`: the number
`ζ_o = exp (π i (1 - 4 c_b²) / 12)`, where `c_b = i (b + b⁻¹) / 2`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.29
Convention: `b` is not zero; at `b = 0` the formula is a default. -/
def ramanujanConstant (b : ℂ) : ℂ :=
  exp (Real.pi * I * (1 - 4 * dilogarithmPole b ^ 2) / 12)

/-- **The beta integral** of Faddeev's quantum dilogarithm, the integral analogue of Ramanujan's
summation formula: the Fourier integral of `Φ_b(x + u) / Φ_b(x + v)` over the real line, at the
frequency `w`, with the exponential `exp (2 π i w x)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.30
Convention: the parameters satisfy `Im (v + c_b) > 0`, `Im (c_b - u) > 0` and `Im (v - u) < Im w < 0`, with `c_b = i (b + b⁻¹) / 2` and `b` of positive real part; elsewhere the value is `0` if the integral diverges. -/
def ramanujanIntegral (b u v w : ℂ) : ℂ :=
  ∫ x : ℝ, faddeevPhiC b (x + u) / faddeevPhiC b (x + v) * exp (2 * Real.pi * I * w * x)

/-- **The value of the beta integral** of Faddeev's quantum dilogarithm in closed form:
`ζ_o exp (-2 π i w (v + c_b)) Φ_b(u - v - c_b) Φ_b(w + c_b) / Φ_b(u - v + w - c_b)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.30
Convention: the parameters are those for which the integral converges; elsewhere the formula is a default. -/
def ramanujanValue (b u v w : ℂ) : ℂ :=
  let c := dilogarithmPole b
  ramanujanConstant b * exp (-2 * Real.pi * I * w * (v + c)) *
    (faddeevPhiC b (u - v - c) * faddeevPhiC b (w + c) / faddeevPhiC b (u - v + w - c))

end Published3
