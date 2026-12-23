/-
Tests for the derivative of Laurent series as a derivation.
-/
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Tests for `d/dt`

* its values on `a t ^ n`, its linearity over the coefficients and its agreement with the
  derivative of power series.
-/

noncomputable section

namespace LaurentSeries.DerivationTests

open scoped LaurentSeries PowerSeries

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

theorem derivationT_single (n : ℤ) (a : R) :
    LaurentSeries.derivationT k R (HahnSeries.single n a) = HahnSeries.single (n - 1) (n • a) := by
  rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single]
  simp

theorem derivationT_C_mul (r : R) (f : R⸨X⸩) :
    LaurentSeries.derivationT k R (HahnSeries.C r * f) =
      HahnSeries.C r * LaurentSeries.derivationT k R f := by
  simp only [LaurentSeries.derivationT_apply, HahnSeries.C_mul_eq_smul, map_smul]

theorem derivationT_ofPowerSeries (p : R⟦X⟧) :
    LaurentSeries.derivationT k R (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivationT k R p) := by
  ext n
  rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right]
  change (n + 1) • ((p : R⸨X⸩)).coeff (n + 1) =
    ((PowerSeries.derivative R p : R⟦X⟧) : R⸨X⸩).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · rw [if_pos h]
    rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · rw [if_pos (by lia), smul_zero]
  · rw [if_neg (by lia), if_neg (by lia), PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show ((m : ℤ) + 1).natAbs = m + 1 by lia, Int.natAbs_natCast, zsmul_eq_mul]
    push_cast
    ring

theorem derivationT_inv_t {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    LaurentSeries.derivationT k R (HahnSeries.single (-1) 1) = -HahnSeries.single (-2) 1 := by
  rw [derivationT_single]
  simp

/-- The differential does not depend on the ring `k`: it is the `R`-linear differential, got with
`k = R`. -/
theorem derivationT_eq_self (f : R⸨X⸩) :
    LaurentSeries.derivationT k R f = LaurentSeries.derivationT R R f :=
  rfl

/-- The differential is linear over `R`, also on a scalar multiple in the module structure. -/
theorem derivationT_smul (r : R) (f : R⸨X⸩) :
    LaurentSeries.derivationT k R (r • f) = r • LaurentSeries.derivationT k R f := by
  rw [← HahnSeries.C_mul_eq_smul, derivationT_C_mul, HahnSeries.C_mul_eq_smul]

/-- The coordinate has differential `1` and the constants have differential `0`. -/
theorem derivationT_t_and_C (a : R) :
    LaurentSeries.derivationT k R (HahnSeries.single 1 1) = 1 ∧
      LaurentSeries.derivationT k R (HahnSeries.C a) = 0 := by
  constructor
  · rw [derivationT_single, one_smul, sub_self]; rfl
  · rw [HahnSeries.C_apply, derivationT_single, zero_smul, HahnSeries.single_eq_zero]

end LaurentSeries.DerivationTests

end
