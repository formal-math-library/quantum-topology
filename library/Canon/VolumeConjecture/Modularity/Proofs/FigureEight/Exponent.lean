/-
The exponent of a summand of the figure-eight knot at a cusp.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Expansion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Potential
import Canon.VolumeConjecture.Modularity.Proofs.ProgressionExpansion

/-!
# The exponent of the figure-eight knot at a cusp

A summand of the figure-eight knot is the square of the modulus of one q-Pochhammer product.  At a
cusp, reciprocity makes it the summand at the moved argument times `exp G` for an exponent `G`
with an expansion in `c / M`, whose leading coefficient has a strict maximum at `5/6`.

## Main results

* `norm_qPochhammer_sq_eq`: the splitting of a summand.
* `exists_abs_exponent_sub_le`: the expansion of the exponent.
* `exists_phase_le`: the quadratic bound of the leading coefficient.
-/

noncomputable section

open Complex Finset
open scoped Real Nat

namespace VolumeConjecture.ModularityAux.FigureEight

open Expansion FigureEightExpansion
open Canon (qPochhammer)
open Canon.QuantumDilog (dilog)

variable {a b e : ℤ} {c : ℕ} {x M : ℝ}

/-- The real exponent of a summand, less that of the moved argument. -/
def exponent (c : ℕ) (e : ℤ) (M : ℝ) (σ : ℤ) (lam : ℝ) : ℝ :=
  2 * (progressionDilog c e M 0 0).re - 2 * (progressionDilog c e M σ lam).re

/-- The leading coefficient of the exponent. -/
def phase (lam : ℝ) : ℝ := 2 * tower 0 lam

/-- The coefficients of the exponent in the powers of `c / M`. -/
def amplitude (c : ℕ) (e σ : ℤ) (i : ℕ) (z : ℂ) : ℂ :=
  (2 * endpointCoeff c e i - 2 * progressionCoeff c e σ i z) / (c : ℂ) ^ i

/-- The real derivatives of the coefficients. -/
def amplitudeTower (c : ℕ) (e σ : ℤ) (i j : ℕ) (lam : ℝ) : ℝ :=
  (iteratedDeriv j (amplitude c e σ i) lam).re

/-- A summand at the cusp is the summand at the moved argument times `exp G`. -/
theorem norm_qPochhammer_sq_eq (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e)
    (hM : 1 ≤ M) {r : ℕ} (hr : ∀ j ∈ Icc 1 r, cuspRoot a c M ^ j ≠ 1) :
    ‖qPochhammer (cuspRoot a c M) r‖ ^ 2 =
      ‖qPochhammer (exp (-(2 * π * I * x))) ⌊(r : ℝ) / M⌋₊‖ ^ 2 *
        Real.exp (exponent c e M (r - e * ⌊(r : ℝ) / M⌋₊) ((r : ℝ) / M - ⌊(r : ℝ) / M⌋₊)) := by
  have h := congrArg norm (qPochhammer_mul_exp_progressionDilog hc hdet hMx hM hr)
  rw [norm_mul, norm_mul, norm_exp, norm_exp, ← eq_div_iff (Real.exp_pos _).ne',
    mul_div_assoc, ← Real.exp_sub] at h
  rw [h, mul_pow, ← Real.exp_nat_mul]
  congr 2
  rw [exponent]
  push_cast
  ring

/-- The leading coefficient is a Lobachevsky function. -/
theorem phase_eq (lam : ℝ) : phase lam = -2 * Hyperbolic.lobachevsky (π * lam) / π := by
  have h : Set.EqOn (fun t : ℝ => logSin t) (fun t => Real.log |2 * Real.sin (π * t)|)
      (Set.uIcc (1 / 2) lam) := fun t _ => (Real.log_abs _).symm
  show 2 * (∫ t in (1 / 2 : ℝ)..lam, logSin t) = _
  rw [intervalIntegral.integral_congr h,
    intervalIntegral.integral_comp_mul_left (fun t => Real.log |2 * Real.sin t|) Real.pi_ne_zero,
    show π * (1 / 2) = π / 2 by ring, Hyperbolic.integral_log_abs_two_mul_sin_eq_sub,
    Hyperbolic.lobachevsky_pi_div_two, smul_eq_mul]
  ring

/-- The real part of the dilogarithm is half of minus the leading coefficient. -/
theorem re_dilog_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    -2 * (dilog lam).re = phase lam := by
  have h := Canon.FiveTwo.re_dilog_real h0 h1
  rw [dilog_half] at h
  simp only [div_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im] at h
  norm_num at h
  rw [phase_eq, h, show Canon.lobachevsky (π * lam) = Hyperbolic.lobachevsky (π * lam) from rfl]
  ring

/-- The leading coefficient has a strict maximum at `5/6`, of second order. -/
theorem exists_phase_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → phase x ≤ rate - κ * (x - 5 / 6) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tower_bound 3
  set u : ℝ := min (1 / 12) (gauss / (4 * (C + 1))) with hu
  have hg := gauss_pos
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos hg (by linarith))
  have hu1 : u ≤ 1 / 12 := min_le_left _ _
  have hu2 : 4 * (C + 1) * u ≤ gauss := by
    rw [mul_comm, ← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  have hc1 : tower 1 (5 / 6) = 0 := by
    show iteratedDeriv 0 logSin _ = 0
    rw [iteratedDeriv_zero, logSin_five_sixths]
  have hnear : ∀ v : ℝ, |v| ≤ u → phase (5 / 6 + v) ≤ rate - gauss / 2 * v ^ 2 := by
    intro v hv
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    have h := EulerMaclaurin.abs_sub_taylor_le hasDerivAt_tower_of_mem (x := 5 / 6)
      ⟨by norm_num, by norm_num⟩ 3 0 C (fun y hy => hC y hy) v ⟨by linarith, by linarith⟩
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, one_mul, hc1, mul_zero, add_zero, tower_two_five_sixths] at h
    have h3 : 2 * C * |v| ^ 3 ≤ gauss / 2 * v ^ 2 := by
      rw [show |v| ^ 3 = |v| * v ^ 2 by rw [pow_succ', sq_abs]]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hv hC0]) (sq_nonneg v)
    rw [phase, rate]
    rw [gauss] at h3 ⊢
    linarith [(abs_le.1 h).2]
  set ε : ℝ := min rate (gauss / 2 * u ^ 2) with hε
  have hε0 : 0 < ε := lt_min rate_pos (by positivity)
  refine ⟨ε, hε0, fun x h0 h1 => ?_⟩
  have hsq : (x - 5 / 6) ^ 2 ≤ 1 := by nlinarith
  suffices h : phase x ≤ rate - ε ∨ phase x ≤ rate - ε * (x - 5 / 6) ^ 2 by
    rcases h with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hsq hε0.le]
    · exact h
  have hεu : ε ≤ gauss / 2 * u ^ 2 := min_le_right _ _
  rcases le_or_gt |x - 5 / 6| u with hw | hw
  · refine Or.inr ?_
    have h := hnear _ hw
    rw [add_sub_cancel] at h
    have h2 : ε ≤ gauss / 2 := hεu.trans (mul_le_of_le_one_right (by linarith) (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (x - 5 / 6))]
  refine Or.inl ?_
  have hπ := Real.pi_pos
  have hneg : ∀ y : ℝ, phase y = 2 * Hyperbolic.lobachevsky (π * (1 - y)) / π := fun y => by
    rw [phase_eq, show π * (1 - y) = -(π * y) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg]
    ring
  rcases le_or_gt x (1 / 2) with hx | hx
  · have := Hyperbolic.lobachevsky_nonneg (x := π * x) (by positivity) (by nlinarith)
    rw [phase_eq]
    have h2 : -2 * Hyperbolic.lobachevsky (π * x) / π ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hπ.le
    linarith [min_le_left rate (gauss / 2 * u ^ 2)]
  rcases lt_abs.1 hw with hr | hl
  · have h := hnear u (abs_of_pos hu0).le
    rw [hneg] at h ⊢
    have hmono := Hyperbolic.monotoneOn_lobachevsky (a := π * (1 - x)) (b := π * (1 - (5 / 6 + u)))
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono two_pos.le) hπ.le
    linarith
  · have h := hnear (-u) (by rw [abs_neg, abs_of_pos hu0])
    rw [hneg] at h ⊢
    rw [neg_sq] at h
    have hanti := Hyperbolic.antitoneOn_lobachevsky (a := π * (1 - (5 / 6 + -u))) (b := π * (1 - x))
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hanti two_pos.le) hπ.le
    linarith

/-- The coefficients are holomorphic on the strip. -/
theorem differentiableOn_amplitude (c : ℕ) (e σ : ℤ) (i : ℕ) :
    DifferentiableOn ℂ (amplitude c e σ i) {t : ℂ | 0 < t.re ∧ t.re < 1} :=
  ((differentiableOn_const _).sub ((differentiableOn_progressionCoeff c e σ i).const_mul 2))
    |>.div_const _

/-- The tower of a coefficient is a tower of derivatives. -/
theorem hasDerivAt_amplitudeTower (c : ℕ) (e σ : ℤ) (i j : ℕ) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    HasDerivAt (amplitudeTower c e σ i j) (amplitudeTower c e σ i (j + 1) lam) lam := by
  have hU : IsOpen {t : ℂ | 0 < t.re ∧ t.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have ha := ((differentiableOn_amplitude c e σ i).analyticOnNhd hU).iterated_deriv j (lam : ℂ)
    ⟨by simpa, by simpa⟩
  rw [← iteratedDeriv_eq_iterate] at ha
  have h := ha.differentiableAt.hasDerivAt.real_of_complex
  rwa [← iteratedDeriv_succ] at h

/-- The value of the tower of a coefficient. -/
theorem amplitudeTower_zero (c : ℕ) (e σ : ℤ) (i : ℕ) (lam : ℝ) :
    amplitudeTower c e σ i 0 lam = (amplitude c e σ i lam).re := by
  rw [amplitudeTower, iteratedDeriv_zero]

/-- The coefficients depend on the residue of `σ` alone. -/
theorem amplitude_emod (c : ℕ) (e σ : ℤ) (i : ℕ) :
    amplitude c e (σ % c) i = amplitude c e σ i := by
  funext z
  simp only [amplitude, progressionCoeff, endpointShift_emod]

/-- **Expansion of the exponent.** -/
theorem exists_abs_exponent_sub_le (hc : 0 < c) (e : ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ (σ : ℤ) (lam : ℝ), δ ≤ lam → lam ≤ 1 - δ →
      |exponent c e M σ lam - (Real.log M + M / c * phase lam +
        ∑ i ∈ range (m + 1), ((c : ℝ) / M) ^ i * amplitudeTower c e σ i 0 lam)| ≤
        C / M ^ (m + 1) := by
  set Z : Set ℂ := ofReal '' Set.Icc δ (1 - δ) with hZ
  have hZs : Z ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1} := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simp; linarith, by simp; linarith⟩
  obtain ⟨C₁, M₁, h₁⟩ := exists_norm_progressionDilog_sub_sum_le hc e
    (isCompact_Icc.image continuous_ofReal) hZs m
  obtain ⟨C₂, M₂, h₂⟩ := exists_norm_progressionDilog_zero_sub_sum_le hc e m
  refine ⟨2 * C₁ + 2 * C₂, max 1 (max M₁ M₂), le_max_left _ _, fun M hM σ lam h0 h1 => ?_⟩
  have hMpos : 0 < M := one_pos.trans_le ((le_max_left _ _).trans hM)
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hMpos.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have e1 := (abs_re_le_norm _).trans (h₁ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    σ _ (Set.mem_image_of_mem _ ⟨h0, h1⟩))
  have e2 := (abs_re_le_norm _).trans (h₂ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  have hterm : ∀ i, ((c : ℝ) / M) ^ i * amplitudeTower c e σ i 0 lam =
      2 * (endpointCoeff c e i / (M : ℂ) ^ i).re -
        2 * (progressionCoeff c e σ i lam / (M : ℂ) ^ i).re := fun i => by
    rw [amplitudeTower_zero, ← Complex.re_ofReal_mul]
    rw [show (((c : ℝ) / M) ^ i : ℝ) * amplitude c e σ i lam =
      ((2 : ℝ) : ℂ) * (endpointCoeff c e i / (M : ℂ) ^ i) -
        ((2 : ℝ) : ℂ) * (progressionCoeff c e σ i lam / (M : ℂ) ^ i) by
      rw [amplitude]; push_cast; rw [div_pow]; field_simp,
      sub_re, re_ofReal_mul, re_ofReal_mul]
  have hlog : (((Real.log M / 2 : ℝ) : ℂ) - π * I * M / (12 * c)).re = Real.log M / 2 := by
    rw [show (π : ℂ) * I * M / (12 * c) = ((π * M / (12 * c) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    ring
  have hph : ((((M / c : ℝ)) : ℂ) * dilog (lam : ℂ)).re = M / c * (-phase lam / 2) := by
    rw [re_ofReal_mul, ← re_dilog_eq (by linarith) (by linarith)]
    ring
  rw [sub_re, sub_re, re_sum, hph] at e1
  rw [sub_re, sub_re, re_sum, hlog] at e2
  rw [sum_congr rfl fun i _ => hterm i, sum_sub_distrib, ← mul_sum, ← mul_sum, exponent, add_div,
    mul_div_assoc, mul_div_assoc]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end VolumeConjecture.ModularityAux.FigureEight

end
