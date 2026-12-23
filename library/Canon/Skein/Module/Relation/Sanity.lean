import Canon.Skein.Module.Relation
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Tests for the formal series `t` and `s`

`Kauffman.seriesT` is the series `t = e^{h/4}` of `ℂ[[h]]`, kept as a unit of the ring of Hahn
series over `ℕ`.  Its coefficients and those of its inverse and of its square `s = t ^ 2` are
computed, `s` is identified with `e^{h/2}`, and `t` is characterised as the series with constant
term `1` whose derivative is a quarter of itself.
-/

namespace Kauffman.SeriesSanity

open PowerSeries

/-- The coefficient of `h ^ n` in `t` is `(1/4) ^ n / n!`. -/
theorem coeff_seriesT (n : ℕ) :
    (seriesT : HahnSeries ℕ ℂ).coeff n = (1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := by
  simp only [seriesT, HahnSeries.toPowerSeries_symm_apply_coeff, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The coefficient of `h ^ n` in `t⁻¹` is `(-1/4) ^ n / n!`: the inverse is `e^{-h/4}`. -/
theorem coeff_seriesT_inv (n : ℕ) :
    ((seriesT⁻¹ : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ).coeff n =
      (-1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := by
  change (HahnSeries.toPowerSeries.symm (rescale (-1 / 4 : ℂ) (exp ℂ))).coeff n = _
  simp only [HahnSeries.toPowerSeries_symm_apply_coeff, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The first three coefficients of `t` are `1`, `1/4` and `1/32`. -/
theorem coeff_seriesT_zero_one_two :
    (seriesT : HahnSeries ℕ ℂ).coeff 0 = 1 ∧ (seriesT : HahnSeries ℕ ℂ).coeff 1 = 1 / 4 ∧
      (seriesT : HahnSeries ℕ ℂ).coeff 2 = 1 / 32 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [coeff_seriesT] <;> norm_num [Nat.factorial]

/-- The series `s = t ^ 2` is the exponential series `e^{h/2}`. -/
theorem seriesT_sq :
    ((seriesT ^ 2 : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ) =
      HahnSeries.toPowerSeries.symm (rescale (1 / 2 : ℂ) (exp ℂ)) := by
  rw [Units.val_pow_eq_pow_val, sq]
  change HahnSeries.toPowerSeries.symm (rescale (1 / 4 : ℂ) (exp ℂ)) *
    HahnSeries.toPowerSeries.symm (rescale (1 / 4 : ℂ) (exp ℂ)) = _
  rw [← map_mul, exp_mul_exp_eq_exp_add]
  norm_num

/-- The coefficient of `h ^ n` in `s = t ^ 2` is `(1/2) ^ n / n!`. -/
theorem coeff_seriesT_sq (n : ℕ) :
    ((seriesT ^ 2 : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ).coeff n =
      (1 / 2 : ℂ) ^ n / (n.factorial : ℂ) := by
  rw [seriesT_sq]
  simp only [HahnSeries.toPowerSeries_symm_apply_coeff, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The series `t` is not `1`, and `s = t ^ 2` is not `t`: their coefficients of `h` are `1/4`
and `1/2`. -/
theorem seriesT_ne_one_and_sq_ne :
    seriesT ≠ 1 ∧ seriesT ^ 2 ≠ seriesT := by
  constructor
  · intro h
    have h1 := congrArg (fun u : (HahnSeries ℕ ℂ)ˣ => (u : HahnSeries ℕ ℂ).coeff 1) h
    simp only [coeff_seriesT] at h1
    norm_num [HahnSeries.coeff_one] at h1
  · intro h
    have h1 := congrArg (fun u : (HahnSeries ℕ ℂ)ˣ => (u : HahnSeries ℕ ℂ).coeff 1) h
    simp only [coeff_seriesT, coeff_seriesT_sq] at h1
    norm_num at h1

/-- As a power series, `t` has constant term `1` and its derivative is a quarter of itself. -/
theorem derivative_seriesT :
    constantCoeff (HahnSeries.toPowerSeries (seriesT : HahnSeries ℕ ℂ)) = 1 ∧
      d⁄dX ℂ (HahnSeries.toPowerSeries (seriesT : HahnSeries ℕ ℂ)) =
        (1 / 4 : ℂ) • HahnSeries.toPowerSeries (seriesT : HahnSeries ℕ ℂ) := by
  have hc : ∀ n, coeff n (HahnSeries.toPowerSeries (seriesT : HahnSeries ℕ ℂ)) =
      (1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := fun n => by
    rw [← coeff_seriesT n, HahnSeries.toPowerSeries_apply, PowerSeries.coeff_mk]
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]
    simp
  · ext n
    rw [coeff_derivative, hc, coeff_smul, hc, Nat.factorial_succ, smul_eq_mul, pow_succ]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    push_cast
    field_simp

/-- A power series with constant term `1` whose derivative is a quarter of itself is `t`: the
series `t` is the exponential `e^{h/4}`. -/
theorem eq_seriesT_of_derivative (f : PowerSeries ℂ) (h0 : constantCoeff f = 1)
    (hd : d⁄dX ℂ f = (1 / 4 : ℂ) • f) :
    f = HahnSeries.toPowerSeries (seriesT : HahnSeries ℕ ℂ) := by
  have hc : ∀ n, coeff n f = (1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_smul, ih] at h1
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [Nat.factorial_succ]
      push_cast
      rw [eq_div_iff (mul_ne_zero hn hf)]
      calc coeff (n + 1) f * (((n : ℂ) + 1) * (n.factorial : ℂ))
          = coeff (n + 1) f * ((n : ℂ) + 1) * (n.factorial : ℂ) := by ring
        _ = (1 / 4 : ℂ) • ((1 / 4 : ℂ) ^ n / (n.factorial : ℂ)) * (n.factorial : ℂ) := by rw [h1]
        _ = (1 / 4 : ℂ) ^ (n + 1) := by
          rw [smul_eq_mul, pow_succ]
          field_simp
  ext n
  rw [hc, HahnSeries.toPowerSeries_apply, PowerSeries.coeff_mk, coeff_seriesT]

end Kauffman.SeriesSanity
