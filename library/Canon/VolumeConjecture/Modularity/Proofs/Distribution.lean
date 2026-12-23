import Canon.VolumeConjecture.Modularity.Proofs.LevelShift

/-!
# The distribution relation of the dilogarithms

The sum of an integral `∫ exp ((2 u - 1) z) φ z / sinh z` over the `c` points `u = (g + t) / c` is
the integral of `exp ((2 t - 1) z / c) φ z / sinh (z / c)`.  For `φ` holomorphic and bounded up to
the line `Im z = c π / 2` this line carries the integral at `t` of the dilated weight.

## Main results

* `VolumeConjecture.ModularityAux.sum_sechIntegral_progression`: the general relation.
* `VolumeConjecture.ModularityAux.sum_levelDilog_progression`: the levels `L` and `L / c`.
* `VolumeConjecture.ModularityAux.sum_dilog_progression`: `∑ dilog ((g + t) / c) = dilog t / c`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset Canon.QuantumDilog
open scoped Real

namespace VolumeConjecture.ModularityAux

open Expansion

variable {c : ℕ} {t : ℂ}

/-- The sum of a geometric progression of the integrands. -/
theorem sum_exp_progression (hc : 0 < c) (t : ℂ) {z : ℂ} (hz : sinh (z / c) ≠ 0) :
    ∑ g ∈ range c, exp ((2 * ((g + t) / c) - 1) * z) =
      exp ((2 * t - 1) * (z / c)) * sinh z / sinh (z / c) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have key : ∀ m : ℕ, (∑ g ∈ range m, exp ((2 * ((g + t) / c) - 1) * z)) * sinh (z / c) =
      exp ((2 * t - 1) * (z / c) - z + m * (z / c)) * sinh (m * (z / c)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, ih, Complex.sinh, Complex.sinh, Complex.sinh]
      simp only [mul_div_assoc', mul_sub, ← exp_add]
      push_cast
      field_simp
      ring_nf
  rw [eq_div_iff hz, key c, mul_div_cancel₀ _ hcC]
  ring_nf

/-- **Distribution relation.** -/
theorem sum_sechIntegral_progression (hc : 0 < c) {φ : ℂ → ℂ} {h h' : ℝ → ℂ} {C : ℝ}
    (hφ : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ c * (π / 2) → DifferentiableAt ℂ φ z)
    (hC : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ c * (π / 2) → ‖φ z‖ ≤ C)
    (hh : ∀ s, h s = φ (contour s) / sinh (contour s))
    (hh' : ∀ s, h' s = c * φ (c * contour s) / sinh (contour s))
    (ht : 0 < t.re) (ht' : t.re < 1) :
    ∑ g ∈ range c, sechIntegral h ((g + t) / c) = sechIntegral h' t := by
  have hπ := Real.pi_pos
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hwidth : π / 2 ≤ c * (π / 2) := le_mul_of_one_le_left (by positivity) hc1
  have hline : ∀ s : ℝ, π / 2 ≤ (contour s).im ∧ (contour s).im ≤ c * (π / 2) := fun s => by
    simp [contour, hwidth]
  have hS : ∀ s, sinh (contour s) ≠ 0 := fun s => by
    rw [sinh_contour]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.cosh_pos s).ne')
  have hcont : Continuous h := by
    rw [funext hh]
    refine Continuous.div (continuous_iff_continuousAt.2 fun s =>
      (hφ _ (hline s).1 (hline s).2).continuousAt.comp
        (by unfold contour; fun_prop)) (by unfold contour; fun_prop) hS
  have hbd : ∀ s, ‖h s‖ ≤ C / Real.cosh s := fun s => by
    rw [hh, norm_div, sinh_contour, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos s)]
    exact div_le_div_of_nonneg_right (hC _ (hline s).1 (hline s).2) (Real.cosh_pos s).le
  obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / c) (b := π / 2)
    (by positivity) (half_lt_self hπ)
  have hden : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ c * (π / 2) →
      k * Real.exp (|z.re| / c) ≤ ‖sinh (z / c)‖ := fun z h1 h2 => by
    have h := hsinh (z / c) (by rw [div_natCast_im]; gcongr)
      (by rw [div_natCast_im, div_le_iff₀' hcR]; exact h2)
    rwa [div_natCast_re, abs_div, Nat.abs_cast] at h
  set f : ℂ → ℂ := fun z => exp ((2 * t - 1) * (z / c)) * φ z / sinh (z / c) with hf
  have hne : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ c * (π / 2) → sinh (z / c) ≠ 0 := fun z h1 h2 =>
    norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hk (Real.exp_pos _)) (hden z h1 h2))
  have hmove : ∫ x : ℝ, f (x + (π / 2 : ℝ) * I) = ∫ x : ℝ, f (x + (c * (π / 2) : ℝ) * I) := by
    refine integral_horizontal_eq (C := Real.exp (π * |t.im|) * C / k)
      (κ := (1 - |2 * t.re - 1|) / c) hwidth
      (div_pos (sub_pos.2 (abs_lt.2 ⟨by linarith, by linarith⟩)) hcR) ?_ ?_
    · intro z h1 h2
      exact ((by fun_prop : DifferentiableAt ℂ (fun w => exp ((2 * t - 1) * (w / c))) z).fun_mul
        (hφ z h1 h2)).fun_div (by fun_prop) (hne z h1 h2)
    · intro z h1 h2
      have hnum : ‖exp ((2 * t - 1) * (z / c))‖ ≤
          Real.exp (|2 * t.re - 1| * (|z.re| / c) + π * |t.im|) := by
        rw [norm_exp, Real.exp_le_exp, mul_re, div_natCast_re, div_natCast_im]
        have h3 := le_abs_self ((2 * t.re - 1) * (z.re / c))
        have h4 := neg_le_abs (2 * t.im * (z.im / c))
        rw [abs_mul, abs_div, Nat.abs_cast] at h3
        rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, abs_two, abs_of_nonneg
          (le_trans (half_pos hπ).le h1)] at h4
        have h5 : z.im / c ≤ π / 2 := (div_le_iff₀' hcR).2 h2
        simp
        nlinarith [mul_le_mul_of_nonneg_left h5 (abs_nonneg t.im)]
      calc ‖f z‖ = ‖exp ((2 * t - 1) * (z / c))‖ * ‖φ z‖ / ‖sinh (z / c)‖ := by simp [hf]
        _ ≤ Real.exp (|2 * t.re - 1| * (|z.re| / c) + π * |t.im|) * C /
              (k * Real.exp (|z.re| / c)) := by
            have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z h1 h2)
            gcongr
            exacts [hC z h1 h2, hden z h1 h2]
        _ = _ := by
            rw [show -((1 - |2 * t.re - 1|) / c * |z.re|) =
              |2 * t.re - 1| * (|z.re| / c) + -(|z.re| / c) by ring, Real.exp_add, Real.exp_add,
              Real.exp_neg]
            field_simp
  simp only [sechIntegral]
  rw [← integral_finsetSum]
  swap
  · intro g hg
    have hg' : (g : ℝ) + 1 ≤ c := by exact_mod_cast Finset.mem_range.1 hg
    have hre : ((g + t) / c).re = ((g : ℝ) + t.re) / c := by simp [div_natCast_re]
    exact integrable_integrand hcont hbd (hre ▸ div_pos (by positivity) hcR)
      (hre ▸ (div_lt_one hcR).2 (by linarith))
  calc ∫ s : ℝ, ∑ g ∈ range c, exp ((2 * ((g + t) / c) - 1) * contour s) * h s
      = ∫ s : ℝ, f (s + (π / 2 : ℝ) * I) := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        have hc' : (s : ℂ) + (π / 2 : ℝ) * I = contour s := by simp [contour]
        have h1 := hne _ (hline s).1 (hline s).2
        have h2 := hS s
        simp only [← sum_mul, sum_exp_progression hc t h1, hh, hf, hc']
        field_simp
    _ = (c : ℝ) • ∫ u : ℝ, f ((c * u : ℝ) + (c * (π / 2) : ℝ) * I) := by
        rw [hmove, Measure.integral_comp_mul_left (fun x : ℝ => f (x + (c * (π / 2) : ℝ) * I)),
          smul_smul, abs_of_pos (inv_pos.2 hcR), mul_inv_cancel₀ hcR.ne', one_smul]
    _ = _ := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hc' : ((c * u : ℝ) : ℂ) + (c * (π / 2) : ℝ) * I = c * contour u := by
          simp [contour]; ring
        simp only [hc', hf, hh', Complex.real_smul, ofReal_natCast,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)]
        ring

/-- The distribution relation between the levels `L` and `L / c`. -/
theorem sum_levelDilog_progression (hc : 0 < c) {L : ℝ} (hL : (c : ℝ) ≤ L) (ht : 0 < t.re)
    (ht' : t.re < 1) :
    ∑ g ∈ range c, levelDilog L ((g + t) / c) = levelDilog (L / c) t := by
  have hπ := Real.pi_pos
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hL0 : 0 < L := hcR.trans_le hL
  obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / L) (b := π / 2)
    (by positivity) (half_lt_self hπ)
  have hden : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ c * (π / 2) →
      k ≤ ‖sinh (z / L)‖ ∧ 1 ≤ ‖z‖ := fun z h1 h2 => by
    refine ⟨(le_mul_of_one_le_right hk.le (Real.one_le_exp (abs_nonneg _))).trans
      (hsinh (z / L) (by rw [div_ofReal_im]; gcongr) ?_),
      le_trans (by linarith [Real.pi_gt_three]) ((h1.trans (le_abs_self _)).trans
        (abs_im_le_norm z))⟩
    rw [div_ofReal_im, div_le_iff₀' hL0]
    exact h2.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  refine sum_sechIntegral_progression hc (φ := fun z => (4 * z * sinh (z / L))⁻¹)
    (C := (4 * k)⁻¹) (fun z h1 h2 => ?_) (fun z h1 h2 => ?_) (fun s => ?_) (fun s => ?_) ht ht'
  · obtain ⟨hs, hz⟩ := hden z h1 h2
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 4 * w * sinh (w / L)) z).inv
      (mul_ne_zero (mul_ne_zero (by norm_num) (norm_pos_iff.1 (zero_lt_one.trans_le hz)))
        (norm_pos_iff.1 (hk.trans_le hs)))
  · obtain ⟨hs, hz⟩ := hden z h1 h2
    rw [norm_inv, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact inv_anti₀ (by positivity)
      (mul_le_mul (le_mul_of_one_le_right (by norm_num) hz) hs hk.le (by positivity))
  · simp only [levelWeight, mul_inv, div_eq_mul_inv]
    ring
  · have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    rw [levelWeight,
      show contour s / ((L / c : ℝ) : ℂ) = c * contour s / L by push_cast; field_simp]
    simp only [mul_inv, div_eq_mul_inv]
    field_simp

/-- The distribution relation of the classical dilogarithm. -/
theorem sum_dilog_progression (hc : 0 < c) (ht : 0 < t.re) (ht' : t.re < 1) :
    ∑ g ∈ range c, dilog ((g + t) / c) = dilog t / c := by
  have hz : ∀ z : ℂ, π / 2 ≤ z.im → 1 ≤ ‖z‖ := fun z h1 =>
    le_trans (by linarith [Real.pi_gt_three])
      ((h1.trans (le_abs_self _)).trans (abs_im_le_norm z))
  rw [show dilog t / c = sechIntegral (fun s => dilogWeight s / c) t by
    simp [dilog, sechIntegral, ← integral_div, mul_div_assoc]]
  refine sum_sechIntegral_progression hc (φ := fun z => (4 * z ^ 2)⁻¹) (C := 1) (fun z h1 _ => ?_)
    (fun z h1 _ => ?_) (fun s => ?_) (fun s => ?_) ht ht'
  · exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 4 * w ^ 2) z).inv
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_pos_iff.1 (zero_lt_one.trans_le (hz z h1)))))
  · rw [norm_inv, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact inv_le_one_of_one_le₀ (by nlinarith [hz z h1])
  · simp only [dilogWeight, mul_inv, div_eq_mul_inv]
  · have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    simp only [dilogWeight, mul_inv, mul_pow, div_eq_mul_inv]
    field_simp

end VolumeConjecture.ModularityAux

end
