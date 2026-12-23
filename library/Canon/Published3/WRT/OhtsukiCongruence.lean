/-
Congruences between complex numbers and power series in `q - 1`, and the Laplace transform.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Congruences and the Laplace transform for the Ohtsuki series

The quantum invariants of a rational homology 3-sphere at the roots of unity `ζ` of prime order `p`
determine a power series in `q - 1` with rational coefficients, the Ohtsuki series. The two are
compared modulo powers of `ζ - 1`, over the rational numbers whose denominators are prime to `p`.
For a surgery on a knot the series is a formal Gaussian integral, which is called a Laplace
transform.

## Main definitions

* `Published3.IsOhtsukiCongruent p N ζ F x`: the number `x` is congruent to the series `F` at `ζ`
  modulo `(ζ - 1) ^ N`.
* `Published3.surgeryLaplaceTransform f`: the Laplace transform for the framing `f`.
-/

noncomputable section

open PowerSeries LaurentPolynomial

namespace Published3

/-- The complex number `x` is **congruent to the power series** `F = ∑ Fₙ (q - 1)ⁿ` at `q = ζ`
modulo `(ζ - 1) ^ N` in the ring `ℤ_(p)[ζ]`. Here `ℤ_(p)` consists of the fractions whose
denominators are prime to `p`. The condition is that `Fₙ` is in `ℤ_(p)` for all `n < N`, and that
`x` differs from `∑_{n < N} Fₙ (ζ - 1)ⁿ` by a multiple of `(ζ - 1) ^ N` in `ℤ_(p)[ζ]`.

See more: standard notion (Le, On perturbative PSU(n) invariants of rational homology 3-spheres,
arXiv:math/9802032, Theorem 1.7 and the map p_r before it, and operator Γ_b after (2.9); Habiro and
Lê, Unified quantum invariants for integral homology spheres associated with simple Lie algebras,
arXiv:1503.03549 (after Ohtsuki, 1996))
Convention: there `p` is an odd prime and `ζ` a primitive `p`-th root of unity, so that modulo `p` is modulo `(ζ - 1) ^ (p - 1)`; here `p` is any natural number and `ζ` any complex number. -/
def IsOhtsukiCongruent (p N : ℕ) (ζ : ℂ) (F : ℚ⟦X⟧) (x : ℂ) : Prop :=
  (∀ n < N, (coeff n F).den.Coprime p) ∧
    ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧
      x - ∑ n ∈ Finset.range N, ((coeff n F : ℚ) : ℂ) * (ζ - 1) ^ n = (ζ - 1) ^ N * (c / m)

/-- The **Laplace transform** for the surgery on a knot with framing `f ≠ 0`, a formal Gaussian
integral. It is the linear map from Laurent polynomials in `y` to power series that sends `y ^ e` to
`q ^ (-e² / 4f)`. The coefficients are power series in `q - 1`, the variable of the power series
being `q - 1`.

See more: standard notion (Le, On perturbative PSU(n) invariants of rational homology 3-spheres,
arXiv:math/9802032, Theorem 1.7 and the map p_r before it; operator Γ_b after (2.9) (after Ohtsuki,
1996))
Convention: no class of exponents is selected, unlike in the transform of Gukov and Manolescu, where `y = x^(1/2)`; the framing may be rational; for `f = 0`, outside the domain, every power of `y` goes to `1`. -/
def surgeryLaplaceTransform (f : ℚ) : ℚ⟦X⟧[T;T⁻¹] →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  Finsupp.linearCombination ℚ⟦X⟧
      (fun e : ℤ => PowerSeries.binomialSeries ℚ (-(e : ℚ) ^ 2 / (4 * f))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv _).toLinearMap

end Published3

end
