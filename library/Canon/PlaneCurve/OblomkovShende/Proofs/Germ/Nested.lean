/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.HilbertSeries

/-!
# The series of the nested schemes

The even coefficients of the series of the nested Hilbert schemes are those of the series of the
germ, with `A` read as the square of the variable.

## Main results

* `SkeinStructure.PlaneCurve.coeff_nestedHilbertSeries`
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open AlgebraicTopology
open _root_.PlaneCurve

/-- The coefficient of `q ^ (2 l)` is that of `Q ^ l` at `A = a²`. -/
theorem coeff_nestedHilbertSeries (f : convergentSeries) (l : ℕ) :
    (nestedHilbertSeries f).coeff (2 * l : ℤ) =
      Polynomial.aeval (LaurentPolynomial.T 2) (PowerSeries.coeff l (germSeries f)) := by
  have hinj : Function.Injective
      (Polynomial.aeval (LaurentPolynomial.T 2) : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ) := by
    have h : (Polynomial.aeval (LaurentPolynomial.T 2) :
        Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom =
          Polynomial.toLaurent.comp (Polynomial.expand ℤ 2).toRingHom :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [LaurentPolynomial.T_pow])
    intro p q hpq
    exact Polynomial.expand_injective Nat.two_pos (Polynomial.toLaurent_injective
      ((RingHom.congr_fun h p).symm.trans (hpq.trans (RingHom.congr_fun h q))))
  rw [nestedHilbertSeries, show (2 * l : ℤ) = ((2 * l : ℕ) : ℤ) by push_cast; rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, if_pos (even_two_mul l),
    Nat.mul_div_cancel_left l two_pos, germSeries, PowerSeries.coeff_mk]
  refine Eq.trans ?_ ((Polynomial.aeval (LaurentPolynomial.T 2) :
    Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toAddMonoidHom.map_finsum_of_injective hinj
      fun m : ℕ => eulerCharacteristic (nestedHilbertSpace f l m) •
        (-Polynomial.X : Polynomial ℤ) ^ m).symm
  exact finsum_congr fun m => by simp [zsmul_eq_mul]

end SkeinStructure.PlaneCurve
