import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Expansion of an integer Laurent polynomial at `q = e^h`

Quantum knot invariants are Laurent polynomials with integer coefficients in a variable `q`
(or in a root of it, such as `q^{1/2}` or the Kauffman variable `A` with `q = A⁻⁴`).  Their
finite type coefficients are read off after the substitution `q = e^h`: every power `q^n`
becomes the exponential series `e^{n h}` and the polynomial becomes a formal power series
in `h` with rational coefficients.

* `LaurentPolynomial.expSubstB` is the substitution `q = e^h`: the ring homomorphism
  `ℤ[q;q⁻¹] →+* ℚ⟦h⟧` with `q ↦ e^h`.
* `PowerSeries.expUnitB c` is the series `e^{c h}`, bundled with its inverse `e^{-c h}`, and
  `LaurentPolynomial.expExpansion c` is the ring homomorphism `ℤ[T;T⁻¹] →+* ℚ⟦h⟧` with
  `T ↦ e^{c h}`, which is the substitution followed by the rescaling of `h` by `c`
  (`PowerSeries.rescale c`).  It serves a polynomial written in a root of `q`: for
  `T = q^{1/2}` the substitution `q = e^h` is `T = e^{h/2}`, and for `A = q^{-1/4}` it is
  `A = e^{-h/4}`.
-/

/-- The exponential series `e^{c h} = ∑ cⁿ hⁿ / n!` as a unit of `ℚ⟦h⟧`, with inverse
`e^{-c h}`. -/
noncomputable def PowerSeries.expUnitB (c : ℚ) : (PowerSeries ℚ)ˣ where
  val := PowerSeries.rescale c (PowerSeries.exp ℚ)
  inv := PowerSeries.rescale (-c) (PowerSeries.exp ℚ)
  val_inv := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
    simp
  inv_val := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero]
    simp

/-- The ring homomorphism `ℤ[T;T⁻¹] →+* ℚ⟦h⟧` that sends `T` to the exponential series
`e^{c h}` (and so `T⁻¹` to `e^{-c h}`), for a rational number `c`.  The coefficient of `hⁿ` in
the image of `∑ aₖ Tᵏ` is `∑ aₖ (c k)ⁿ / n!`. -/
noncomputable def LaurentPolynomial.expExpansion (c : ℚ) :
    LaurentPolynomial ℤ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.expUnitB c)

/-- The substitution `q = e^h` in an integer Laurent polynomial `p(q)`, expanded into a formal
power series in `h`: the ring homomorphism `ℤ[q;q⁻¹] →+* ℚ⟦h⟧` that sends the variable `q` to
the exponential series `e^h = ∑ hⁿ / n!` (and so `q⁻¹` to `e^{-h}`).  The coefficient of `hⁿ`
in the image of `∑ aₖ qᵏ` is `∑ aₖ kⁿ / n!`.

See more: cdm-vassiliev-book p.88; cdm-vassiliev-book p.84; cdm-vassiliev-book p.323 -/
noncomputable def LaurentPolynomial.expSubstB : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
  LaurentPolynomial.expExpansion 1
