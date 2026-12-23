import Canon.VolumeConjecture.Modularity.Proofs.Effective.Budget
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Table

/-!
# Rational bounds of exponentials and sines

The certificates of the effective estimates decide inequalities between rational numbers.  Here are
a rational number above the exponential of a rational number and, from Taylor polynomials, rational
numbers below and above the sine of `π t` for rational `t` in the unit interval.

## Main definitions

* `VolumeConjecture.ModularityAux.expUpper`: the bound of the exponential.
* `VolumeConjecture.ModularityAux.sinPiLower`, `sinPiUpper`: the bounds of the sine.

## Main results

* `VolumeConjecture.ModularityAux.exp_le_expUpper`
* `VolumeConjecture.ModularityAux.sinPiLower_le`, `le_sinPiUpper`
-/

noncomputable section

open Real VolumeConjecture.Expansion.GridTable

namespace VolumeConjecture.ModularityAux

/-- A rational number above `exp x`. -/
def expUpper (x : ℚ) : ℚ :=
  (27182818287 / 10000000000 : ℚ) ^ ⌈x⌉.toNat * expNegUpper ((⌈x⌉.toNat : ℚ) - x)

theorem exp_le_expUpper (x : ℚ) : exp (x : ℝ) ≤ expUpper x := by
  set k := ⌈x⌉.toNat
  have hk : x ≤ (k : ℚ) := (Int.le_ceil x).trans (by exact_mod_cast Int.self_le_toNat ⌈x⌉)
  have h := exp_neg_le_expNegUpper (sub_nonneg.2 hk)
  have he : exp (k : ℝ) ≤ ((27182818287 / 10000000000 : ℚ) : ℝ) ^ k := by
    rw [← exp_one_pow]
    refine pow_le_pow_left₀ (exp_pos _).le ?_ k
    push_cast
    linarith [exp_one_lt_d9]
  rw [show (x : ℝ) = k + -(((k : ℚ) - x : ℚ) : ℝ) by push_cast; ring, exp_add]
  have := mul_le_mul he h (exp_pos _).le (by positivity)
  rw [expUpper]
  push_cast at this ⊢
  exact this

/-- A rational number below `sin (π t)` for `t` in the unit interval. -/
def sinPiLower (t : ℚ) : ℚ :=
  let u := min t (1 - t)
  piLower * u - (piUpper * u) ^ 3 / 6 + (piLower * u) ^ 5 / 120 - (piUpper * u) ^ 7 / 5040

/-- A rational number above `sin (π t)` for `t` in the unit interval. -/
def sinPiUpper (t : ℚ) : ℚ :=
  let u := min t (1 - t)
  piUpper * u - (piLower * u) ^ 3 / 6 + (piUpper * u) ^ 5 / 120

theorem sin_pi_mul_min (t : ℝ) : sin (π * min t (1 - t)) = sin (π * t) := by
  rcases min_choice t (1 - t) with h | h <;> rw [h]
  rw [show π * (1 - t) = π - π * t by ring, sin_pi_sub]

theorem pi_mul_min_mem {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ ((min t (1 - t) : ℚ) : ℝ) ∧
      (piLower : ℝ) * (min t (1 - t) : ℚ) ≤ π * (min t (1 - t) : ℚ) ∧
      π * (min t (1 - t) : ℚ) ≤ (piUpper : ℝ) * (min t (1 - t) : ℚ) ∧
      (0 : ℝ) ≤ piLower := by
  have hu : 0 ≤ ((min t (1 - t) : ℚ) : ℝ) := Rat.cast_nonneg.2 (le_min h0 (sub_nonneg.2 h1))
  exact ⟨hu, mul_le_mul_of_nonneg_right between_pi.1 hu,
    mul_le_mul_of_nonneg_right between_pi.2 hu, Rat.cast_nonneg.2 (by norm_num [piLower])⟩

theorem sinPiLower_le {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (sinPiLower t : ℝ) ≤ sin (π * t) := by
  obtain ⟨hu, ha, hb, hp⟩ := pi_mul_min_mem h0 h1
  have h := Canon.taylor_seven_le_sin (x := π * (min t (1 - t) : ℚ)) (by positivity)
  rw [← sin_pi_mul_min]
  have := pow_le_pow_left₀ (mul_nonneg pi_pos.le hu) hb 3
  have := pow_le_pow_left₀ (mul_nonneg hp hu) ha 5
  have := pow_le_pow_left₀ (mul_nonneg pi_pos.le hu) hb 7
  simp only [sinPiLower]
  push_cast at *
  linarith

theorem le_sinPiUpper {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : sin (π * t) ≤ (sinPiUpper t : ℝ) := by
  obtain ⟨hu, ha, hb, hp⟩ := pi_mul_min_mem h0 h1
  have h := Canon.sin_le_taylor_five (x := π * (min t (1 - t) : ℚ)) (by positivity)
  rw [← sin_pi_mul_min]
  have := pow_le_pow_left₀ (mul_nonneg hp hu) ha 3
  have := pow_le_pow_left₀ (mul_nonneg pi_pos.le hu) hb 5
  simp only [sinPiUpper]
  push_cast at *
  linarith

end VolumeConjecture.ModularityAux

end
