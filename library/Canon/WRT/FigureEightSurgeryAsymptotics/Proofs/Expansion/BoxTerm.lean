import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.RateBounded

/-!
# The summands over the boxes at the cell centres

At the centres of the cells the summand over the square is the term of the lattice sum, and
vanishes left of the origin; the summand over the translate by `π` of one coordinate, displaced
by half a cell, is that term up to a constant of modulus `1/2` that depends only on `p`, `r` and
the chosen linear phases.

## Main results

* `WRT.FigureEightAsymptotics.latticeTerm_eq_boxSummand`: the square.
* `WRT.FigureEightAsymptotics.boxSummand_eq_zero_of_neg`: left of the origin.
* `WRT.FigureEightAsymptotics.latticeTerm_eq_boxSummand_left`,
  `WRT.FigureEightAsymptotics.latticeTerm_eq_boxSummand_right`: the two translates.
-/

noncomputable section

open Complex
open VolumeConjecture.Expansion
open scoped Real

namespace WRT.FigureEightAsymptotics

variable {r m a b : ℕ} {p : ℤ}

/-- The angle of a cell centre, displaced by `h / r`. -/
theorem boxAngle_cellCenter (r : ℕ) (h : ℝ) (j : Fin 2 → ℤ) (i : Fin 2) :
    boxAngle r h (complexPoint (cellCenter r j) 0 i) = (π * (2 * (j i : ℂ) + 1) + h) / r := by
  simp only [boxAngle, complexPoint, cellCenter, Pi.zero_apply, ofReal_zero, zero_mul, add_zero]
  push_cast
  ring

/-- At a point of the square the continued factor is the inverse of the sine product. -/
theorem factorExt_lattice (hr : 32 ≤ r) (ha : 8 * (2 * a + 1) < 5 * r) :
    factorExt r (π * (2 * (a : ℂ) + 1) / r) = ((sineProduct r a : ℂ))⁻¹ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e : (π * (2 * (a : ℂ) + 1) / r).re = π * (2 * a + 1) / r := by
    rw [show π * (2 * (a : ℂ) + 1) / r = ((π * (2 * a + 1) / r : ℝ) : ℂ) by push_cast; rfl,
      ofReal_re]
  have h0 : 0 < π * (2 * (a : ℝ) + 1) / r := by positivity
  have h1 : π * (2 * (a : ℝ) + 1) / r < π / 2 + π / 8 := by
    have : 8 * (2 * (a : ℝ) + 1) < 5 * r := by exact_mod_cast ha
    rw [div_lt_iff₀ hr0]
    nlinarith [Real.pi_pos]
  rw [factorExt_eq_factor hr ⟨by rw [e]; linarith [Real.pi_pos], e ▸ h1⟩ (e ▸ h0),
    factor_lattice (by omega), ofReal_inv]

/-- **Over the square** the summand at a cell centre is the term of the lattice sum. -/
theorem latticeTerm_eq_boxSummand (hr : 32 ≤ r) (ha : 8 * (2 * a + 1) < 5 * r)
    (hb : 8 * (2 * b + 1) < 5 * r) :
    latticeTerm p r a b =
      boxSummand p r 0 0 0 (complexPoint (cellCenter r ![(a : ℤ), b]) 0) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [boxSummand, boxAngle_cellCenter, Prod.fst_zero, Prod.snd_zero, ofReal_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
  rw [factorExt_lattice hr ha, factorExt_lattice hr hb, boxPhase, latticeTerm]
  push_cast
  simp only [Prod.fst_zero, Prod.snd_zero, ofReal_zero]
  have hexp : (r : ℂ) / (4 * π) * (π * I * (π * (2 * (b : ℂ) + 1) / r - π * (2 * a + 1) / r) +
      I * p * (π * (2 * (b : ℂ) + 1) / r - π * (2 * a + 1) / r) ^ 2 / 4 -
        I * (0 * (π * (2 * (a : ℂ) + 1) / r) + 0 * (π * (2 * b + 1) / r))) =
      π * I * ((b : ℂ) - a) / 2 + π * I * p * ((b : ℂ) - a) ^ 2 / (4 * r) := by
    field_simp
    ring
  rw [hexp, show (π * (2 * (b : ℂ) + 1) / r - π * (2 * a + 1) / r - 0) / 2 =
    π * ((b : ℂ) - a) / r by ring, Complex.exp_add]
  ring

/-- Left of the origin the summand over the square vanishes at the cell centres. -/
theorem boxSummand_eq_zero_of_neg {c : ℝ} {κ h : ℝ × ℝ} {j : Fin 2 → ℤ}
    (hj : j 0 < 0 ∧ h.1 = 0 ∧ -j 0 ≤ collarSteps r ∨ j 1 < 0 ∧ h.2 = 0 ∧ -j 1 ≤ collarSteps r) :
    boxSummand p r c κ h (complexPoint (cellCenter r j) 0) = 0 := by
  have key : ∀ i, j i < 0 → -j i ≤ collarSteps r →
      factorExt r ((π * (2 * (j i : ℂ) + 1) + (0 : ℝ)) / r) = 0 := fun i h1 h2 => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j i = -(n : ℤ) - 1 := ⟨(-j i - 1).toNat, by omega⟩
    rw [hn, show ((π : ℂ) * (2 * ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1) + (0 : ℝ)) / r =
      -((2 * n + 1) * π / r) by push_cast; ring]
    exact factorExt_eq_zero (by omega)
  rcases hj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [boxSummand, boxAngle_cellCenter, boxAngle_cellCenter, h2, key 0 h1 h3]
    simp
  · rw [boxSummand, boxAngle_cellCenter, boxAngle_cellCenter, h2, key 1 h1 h3]
    simp

/-- The constant in front of the summand over a translate. -/
def translateConst (p : ℤ) (r : ℕ) (e n : ℤ) : ℂ :=
  1 / 2 * (-1) ^ n * cexp (π * I * r * (p - 4 * e) / 16)

/-- The constant of a translate has modulus `1/2`. -/
theorem norm_translateConst (p : ℤ) (r : ℕ) (e n : ℤ) : ‖translateConst p r e n‖ = 1 / 2 := by
  rw [translateConst, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    show (π : ℂ) * I * r * (p - 4 * e) / 16 = ((π * r * (p - 4 * e) / 16 : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  norm_num

/-- The continued factor at a point of a translate, displaced by half a cell. -/
theorem inv_sineProduct_eq (ha : m < a + collarSteps (2 * m + 1))
    (ha' : a + collarSteps (2 * m + 1) ≤ 2 * m) :
    ((sineProduct (2 * m + 1) a : ℂ))⁻¹ = (-1) ^ ((a : ℤ) - m) / 2 *
      factorExt (2 * m + 1)
        ((π * (2 * (((a : ℤ) - m : ℤ) : ℂ) + 1) + (-π : ℝ)) / (2 * m + 1 : ℕ)) := by
  have hm : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ((π : ℂ) * (2 * (((a : ℤ) - m : ℤ) : ℂ) + 1) + (-π : ℝ)) / (2 * m + 1 : ℕ) =
      π * (2 * (a : ℂ) + 1) / (2 * m + 1 : ℕ) - π := by
    rw [eq_sub_iff_add_eq, div_add' _ _ _ hm]
    push_cast
    ring
  have hsign : ((-1 : ℂ)) ^ ((a : ℤ) - m) = (-1) ^ (m + a) := by
    rw [← zpow_natCast, show ((m + a : ℕ) : ℤ) = ((a : ℤ) - m) + 2 * (m : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have h2 : ((-1 : ℂ) ^ (m + a)) * (-1) ^ (m + a) = 1 := by
    rw [← mul_pow]; norm_num
  rw [e, factorExt_translate ha ha', hsign]
  linear_combination -((sineProduct (2 * m + 1) a : ℂ))⁻¹ * h2

/-- **Over the translate of the first coordinate**, with linear phases chosen by `k` and `l`. -/
theorem latticeTerm_eq_boxSummand_left (hm : 16 ≤ m) (ha : m < a + collarSteps (2 * m + 1))
    (ha' : a + collarSteps (2 * m + 1) ≤ 2 * m) (hb : 8 * (2 * b + 1) < 5 * (2 * m + 1))
    (k l : ℤ) :
    latticeTerm p (2 * m + 1) a b = translateConst p (2 * m + 1) 1 l *
      boxSummand p (2 * m + 1) π (-(p * π / 2) + 2 * π + 4 * π * k, p * π / 2 + 4 * π * l) (-π, 0)
        (complexPoint (cellCenter (2 * m + 1) ![(a : ℤ) - m, b]) 0) := by
  have hr0 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [boxSummand, boxAngle_cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_natCast, ofReal_zero, add_zero]
  rw [factorExt_lattice (by omega) hb, boxPhase, latticeTerm, ofReal_mul, div_eq_mul_inv,
    mul_inv, inv_sineProduct_eq ha ha', translateConst]
  set r := 2 * m + 1 with hr
  set E := factorExt r ((π * (2 * (((a : ℤ) - m : ℤ) : ℂ) + 1) + (-π : ℝ)) / r)
  set j : ℤ := (a : ℤ) - m with hj
  have ha0 : (a : ℂ) = j + m := by rw [hj]; push_cast; ring
  have hrC : (r : ℂ) = 2 * m + 1 := by rw [hr]; push_cast; ring
  set α : ℂ := (π * (2 * (j : ℂ) + 1) + (-π : ℝ)) / r with hα
  set β : ℂ := π * (2 * (b : ℂ) + 1) / r with hβ
  have hsin : Complex.sin ((β - α - π) / 2) = (Real.sin (π * ((b : ℝ) - a) / r) : ℂ) := by
    rw [ofReal_sin]
    congr 1
    rw [hrC] at hr0
    push_cast [hα, hβ, ha0, hrC]
    field_simp
    ring
  have hexp : cexp (π * I * r * (p - 4 * 1) / 16) *
      cexp ((r : ℂ) / (4 * π) * (π * I * (β - α) + I * p * (β - α) ^ 2 / 4 -
        I * (((-(p * π / 2) + 2 * π + 4 * π * k : ℝ) : ℂ) * α +
          ((p * π / 2 + 4 * π * l : ℝ) : ℂ) * β))) * ((-1) ^ l) * ((-1) ^ j)⁻¹ =
      cexp (π * I * ((b : ℂ) - a) / 2) * cexp (π * I * p * ((b : ℂ) - a) ^ 2 / (4 * r)) := by
    have e1 : ((-1 : ℂ)) ^ l = cexp ((l : ℂ) * (π * I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have e2 : (((-1 : ℂ)) ^ j)⁻¹ = cexp (-((j : ℂ) * (π * I))) := by
      rw [Complex.exp_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(j + k * j + l * b), ?_⟩
    rw [hα, hβ, ha0, hrC]
    push_cast
    field_simp
    rw [hrC] at hr0
    field_simp
    ring
  have hj2 : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by rw [← mul_zpow]; norm_num
  rw [← hsin, mul_assoc (Complex.sin _) (cexp _) (cexp _), ← hexp]
  push_cast
  field_simp

/-- **Over the translate of the second coordinate**, with linear phases chosen by `k` and `l`. -/
theorem latticeTerm_eq_boxSummand_right (hm : 16 ≤ m) (ha : 8 * (2 * a + 1) < 5 * (2 * m + 1))
    (hb : m < b + collarSteps (2 * m + 1)) (hb' : b + collarSteps (2 * m + 1) ≤ 2 * m)
    (k l : ℤ) :
    latticeTerm p (2 * m + 1) a b = translateConst p (2 * m + 1) (-1) k *
      boxSummand p (2 * m + 1) (-π)
        (p * π / 2 + 4 * π * k, -(p * π / 2) + 2 * π + 4 * π * l) (0, -π)
        (complexPoint (cellCenter (2 * m + 1) ![(a : ℤ), (b : ℤ) - m]) 0) := by
  have hr0 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [boxSummand, boxAngle_cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_natCast, ofReal_zero, add_zero]
  rw [factorExt_lattice (by omega) ha, boxPhase, latticeTerm, ofReal_mul, div_eq_mul_inv,
    mul_inv, inv_sineProduct_eq hb hb', translateConst]
  set r := 2 * m + 1 with hr
  set E := factorExt r ((π * (2 * (((b : ℤ) - m : ℤ) : ℂ) + 1) + (-π : ℝ)) / r)
  set j : ℤ := (b : ℤ) - m with hj
  have hb0 : (b : ℂ) = j + m := by rw [hj]; push_cast; ring
  have hrC : (r : ℂ) = 2 * m + 1 := by rw [hr]; push_cast; ring
  set β : ℂ := (π * (2 * (j : ℂ) + 1) + (-π : ℝ)) / r with hβ
  set α : ℂ := π * (2 * (a : ℂ) + 1) / r with hα
  have hsin : Complex.sin ((β - α - ((-π : ℝ) : ℂ)) / 2) =
      (Real.sin (π * ((b : ℝ) - a) / r) : ℂ) := by
    rw [ofReal_sin]
    congr 1
    rw [hrC] at hr0
    push_cast [hα, hβ, hb0, hrC]
    field_simp
    ring
  have hexp : cexp (π * I * r * (p - 4 * (-1)) / 16) *
      cexp ((r : ℂ) / (4 * π) * (π * I * (β - α) + I * p * (β - α) ^ 2 / 4 -
        I * (((p * π / 2 + 4 * π * k : ℝ) : ℂ) * α +
          ((-(p * π / 2) + 2 * π + 4 * π * l : ℝ) : ℂ) * β))) * ((-1) ^ k) * ((-1) ^ j)⁻¹ =
      cexp (π * I * ((b : ℂ) - a) / 2) * cexp (π * I * p * ((b : ℂ) - a) ^ 2 / (4 * r)) := by
    have e1 : ((-1 : ℂ)) ^ k = cexp ((k : ℂ) * (π * I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have e2 : (((-1 : ℂ)) ^ j)⁻¹ = cexp (-((j : ℂ) * (π * I))) := by
      rw [Complex.exp_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(j + k * a + l * j), ?_⟩
    rw [hα, hβ, hb0, hrC]
    push_cast
    field_simp
    rw [hrC] at hr0
    field_simp
    ring
  have hj2 : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by rw [← mul_zpow]; norm_num
  rw [← hsin, mul_assoc (Complex.sin _) (cexp _) (cexp _), ← hexp]
  push_cast
  field_simp

end WRT.FigureEightAsymptotics

end
