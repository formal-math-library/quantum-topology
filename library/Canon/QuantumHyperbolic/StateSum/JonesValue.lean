/-
The value of the coloured Jones polynomial of a link that quantum hyperbolic invariants are
compared with.
-/
import Canon.ColoredJones.OfLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The coloured Jones value at the `N`-th root of unity

Quantum hyperbolic invariants of links in the 3-sphere are compared with the number `J_N` of the
link: its coloured Jones polynomial for the colour `N`, `1` on the unknot, taken at
`q = exp (2πi / N)`, `q` being the variable of Murakami and Murakami.  By their theorem this number
is Kashaev's invariant.

## Main definition

* `QuantumHyperbolic.jonesValue L N`: the number `J_N(L)`.
-/

noncomputable section

open LaurentPolynomial

open scoped Manifold Real

namespace QuantumHyperbolic

/-- The number `J_N(L)` of a link `L` of the 3-sphere: the coloured Jones polynomial with colour
`N` on every component and value `1` on the unknot, a Laurent polynomial in `q^{1/4}`, taken at
`q = exp (2πi / N)`, that is at `q^{1/4} = exp (πi / (2N))`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.40
See more: ohtsuki-problems-invariants p.115
See more: murakami-murakami-colored-jones-volume p.4
Convention: `q` is the variable of `ColoredJones.ofLink` and of Murakami and Murakami, in which the value is Kashaev's invariant: the inverse of Jones's `t`, so `q⁻¹ + q⁻³ - q⁻⁴` for colour 2 on the right-handed trefoil; at `N = 0`, outside the source's range, the value is `0`. -/
def jonesValue {k : ℕ} [NeZero k]
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (N : ℕ) : ℂ :=
  eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (π * Complex.I / (2 * N))) (Complex.exp_ne_zero _))
    (ColoredJones.ofLink L N)

end QuantumHyperbolic

end
