import Canon.Topology.Knot.VolumeConjecture.QuantumHyperbolic
import Canon.Topology.Knot.VolumeConjecture.QuantumHyperbolic.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Complex

namespace QT.Witnesses.Topology.Knot.VolumeConjecture.QuantumHyperbolic

/-- The primitive cube root of unity `ω = exp(2πi/3)`. -/
def omega3 : ℂ := exp (2 * Real.pi * I / 3)

theorem isPrimitiveRoot_omega3 : IsPrimitiveRoot omega3 3 := by
  simpa [omega3] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omega3_pow_three : omega3 ^ 3 = 1 := isPrimitiveRoot_omega3.pow_eq_one

theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h := isPrimitiveRoot_omega3.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using h

/-- Kashaev's cyclic quantum dilogarithm at `N = 3`: `w(x, y | n) = ∏_{j=1}^n y / (1 - x ω^j)`. -/
def cyclicDilog (x y : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, y / (1 - x * omega3 ^ (j + 1))

/-- `(1 - xω)(1 - xω²)(1 - xω³) = 1 - x³`. -/
theorem prod_one_sub_mul_omega3 (x : ℂ) :
    (1 - x * omega3) * (1 - x * omega3 ^ 2) * (1 - x * omega3 ^ 3) = 1 - x ^ 3 := by
  linear_combination (-x * omega3 + x ^ 2 * omega3 ^ 3) * one_add_omega3_add_sq -
    x ^ 3 * (omega3 ^ 3 + 1) * omega3_pow_three

/-- On the Fermat curve `x³ + y³ = 1` (with `x³ ≠ 1`) the cyclic dilogarithm is `3`-periodic. -/
theorem cyclicDilog_add_three {x y : ℂ} (hxy : x ^ 3 + y ^ 3 = 1) (hx : x ^ 3 ≠ 1) (n : ℕ) :
    cyclicDilog x y (n + 3) = cyclicDilog x y n := by
  have ha : (omega3 ^ n) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega3_pow_three, one_pow]
  have hp := prod_one_sub_mul_omega3 (x * omega3 ^ n)
  have hprod : (1 - x * (omega3 ^ n * omega3 ^ (0 + 1))) *
      (1 - x * (omega3 ^ n * omega3 ^ (1 + 1))) * (1 - x * (omega3 ^ n * omega3 ^ (2 + 1))) =
      1 - x ^ 3 := by
    linear_combination hp - x ^ 3 * ha
  have hne : 1 - x ^ 3 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [cyclicDilog, Finset.prod_range_add, ← cyclicDilog]
  conv_rhs => rw [← mul_one (cyclicDilog x y n)]
  congr 1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_add]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq]
  · simp only [← pow_add] at hprod ⊢
    linear_combination hxy - hprod
  · simp only [← pow_add] at hprod ⊢
    rw [hprod]; exact hne

end QT.Witnesses.Topology.Knot.VolumeConjecture.QuantumHyperbolic
