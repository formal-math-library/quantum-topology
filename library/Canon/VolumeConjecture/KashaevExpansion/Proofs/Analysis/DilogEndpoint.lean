import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LevelDilog

/-!
# Reflection of the quantum dilogarithm and its value at the first lattice point

The integrands of `qdilog N t` and `qdilog N (1 - t)` are exchanged by the reflection of the
contour variable, so the sum of the two is `-2πi` times the residue at the origin, a quadratic in
`t`.  At `t = 1/(2L)` the difference of the two has derivative `1/L` in the real level `L`, so it
is `log L`; this gives the exact constant of every interpolation of a `q`-factorial.

## Main results

* `VolumeConjecture.Expansion.levelDilog_add_one_sub`: the reflection formula.
* `VolumeConjecture.Expansion.dilog_add_dilog_one_sub`: its classical limit, and
  `VolumeConjecture.Expansion.dilog_half` its value at `1/2`.
* `VolumeConjecture.Expansion.levelDilog_endpoint`: the exact value at `1/(2L)`.
* `VolumeConjecture.Expansion.qdilog_endpoint`: the exact value at `1/(2N)`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Asymptotics Set Canon.QuantumDilog
open scoped Real

namespace VolumeConjecture.Expansion

/-- The strip on which `w / sinh w` is holomorphic. -/
def sinhStrip : Set ℂ := {w | |w.im| < π}

theorem isOpen_sinhStrip : IsOpen sinhStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem div_ofReal_mem_sinhStrip {L : ℝ} (hL : 1 ≤ L) {w : ℂ} (hw : w ∈ sinhStrip) :
    w / L ∈ sinhStrip := by
  simp only [sinhStrip, mem_ofPred_eq, Complex.div_ofReal_im, abs_div,
    abs_of_pos (zero_lt_one.trans_le hL)] at hw ⊢
  exact (div_le_self (abs_nonneg _) hL).trans_lt hw

/-- A holomorphic function is its linear Taylor polynomial plus a holomorphic multiple of the
square, whose value at the origin is the quadratic coefficient. -/
theorem exists_eq_add_sq_mul {f : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 0) (hf : DifferentiableOn ℂ f U)
    {c₀ c₁ c₂ : ℂ}
    (h : (fun w => f w - (c₀ + c₁ * w + c₂ * w ^ 2)) =O[𝓝 0] fun w => w ^ 3) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ U ∧ ψ 0 = c₂ ∧
      ∀ w, f w = c₀ + c₁ * w + w ^ 2 * ψ w := by
  obtain ⟨C, hC⟩ := h.bound
  have h0 : f 0 = c₀ := by simpa [sub_eq_zero] using hC.self_of_nhds
  have hg : DifferentiableOn ℂ (dslope f 0) U := (differentiableOn_dslope hU).2 hf
  have hψ : DifferentiableOn ℂ (dslope (dslope f 0) 0) U := (differentiableOn_dslope hU).2 hg
  have hg0 : dslope f 0 0 = c₁ := by
    rw [dslope_same]
    refine HasDerivAt.deriv (hasDerivAt_iff_isLittleO_nhds_zero.2 ?_)
    refine ((h.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 3))).add
      ((isLittleO_pow_id one_lt_two).const_mul_left c₂)).congr_left fun w => ?_
    simp [h0]
    ring
  have hval : ∀ w, f w = c₀ + c₁ * w + w ^ 2 * dslope (dslope f 0) 0 w := fun w => by
    have h1 := sub_smul_dslope f 0 w
    have h2 := sub_smul_dslope (dslope f 0) 0 w
    simp only [sub_zero, smul_eq_mul, h0, hg0] at h1 h2
    linear_combination -h1 - w * h2
  refine ⟨_, hψ, tendsto_nhds_unique
    ((hψ.continuousOn.continuousAt hU).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)) ?_, hval⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun w => C * ‖w‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with w hw hne
    rw [hval w, show c₀ + c₁ * w + w ^ 2 * dslope (dslope f 0) 0 w - (c₀ + c₁ * w + c₂ * w ^ 2) =
      w ^ 2 * (dslope (dslope f 0) 0 w - c₂) by ring, norm_mul, norm_pow, norm_pow,
      show C * ‖w‖ ^ 3 = ‖w‖ ^ 2 * (C * ‖w‖) by ring] at hw
    exact le_of_mul_le_mul_left hw (pow_pos (norm_pos_iff.2 hne) 2)
  · have hc : Continuous fun w : ℂ => C * ‖w‖ := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- The exponential to second order. -/
theorem exists_exp_mul_eq (a : ℂ) :
    ∃ ε : ℂ → ℂ, Differentiable ℂ ε ∧ ε 0 = a ^ 2 / 2 ∧
      ∀ w, exp (a * w) = 1 + a * w + w ^ 2 * ε w := by
  have hO : (fun w => exp (a * w) - (1 + a * w + a ^ 2 / 2 * w ^ 2)) =O[𝓝 (0 : ℂ)]
      fun w => w ^ 3 := by
    refine IsBigO.of_bound (‖a‖ ^ 3) ?_
    have hc : Continuous fun w : ℂ => ‖a * w‖ := by fun_prop
    filter_upwards [(hc.tendsto' 0 0 (by simp)).eventually_le_const one_pos] with w hw
    have h := Complex.exp_bound hw (show 0 < 3 by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    rw [norm_pow, ← mul_pow]
    refine le_trans (le_of_eq (by ring_nf)) (h.trans ?_)
    norm_num
    nlinarith [pow_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg w)) 3]
  obtain ⟨ε, hd, h0, h⟩ := exists_eq_add_sq_mul (U := univ) univ_mem
    (by fun_prop : Differentiable ℂ fun w => exp (a * w)).differentiableOn hO
  exact ⟨ε, differentiableOn_univ.1 hd, h0, h⟩

/-- On the open strip the divided hyperbolic sine has no zero. -/
theorem dslope_sinh_ne_zero {w : ℂ} (hw : w ∈ sinhStrip) : dslope sinh 0 w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  rw [dslope_of_ne _ h0, slope_def_field, sinh_zero, sub_zero, sub_zero]
  refine div_ne_zero (fun hs => ?_) h0
  have h1 := abs_sin_im_le_norm_sinh w
  rw [hs, norm_zero, abs_nonpos_iff, Real.sin_eq_zero_iff_of_lt_of_lt (neg_lt_of_abs_lt hw)
    (lt_of_abs_lt hw)] at h1
  have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [h1])
  rw [e, ← ofReal_sinh, ofReal_eq_zero, Real.sinh_eq_zero] at hs
  exact h0 (e.trans (by simp [hs]))

/-- The hyperbolic sine to third order. -/
theorem sinh_sub_isBigO :
    (fun w => dslope sinh 0 w - (1 + 0 * w + (1 / 6 : ℂ) * w ^ 2)) =O[𝓝 0] fun w => w ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [(continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually_le_const one_pos]
    with w hw
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  have h1 := Complex.exp_bound hw (show 0 < 4 by norm_num)
  have h2 := Complex.exp_bound (x := -w) (by rwa [norm_neg]) (show 0 < 4 by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [one_mul, norm_pow, dslope_of_ne _ h0, slope_def_field, sinh_zero, sub_zero, sub_zero,
    ← mul_le_mul_iff_right₀ (norm_pos_iff.2 h0), ← norm_mul]
  have e : w * (sinh w / w - (1 + 0 * w + 1 / 6 * w ^ 2)) =
      ((exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
        (exp (-w) - (1 + -w + (-w) ^ 2 / 2 + (-w) ^ 3 / 6))) / 2 := by
    rw [sinh]
    field_simp
    ring
  rw [e, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  rw [neg_sq]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  norm_num
  nlinarith [pow_nonneg (norm_nonneg w) 4]

/-- The function `w / sinh w` to second order on the strip. -/
theorem exists_sinhFactor_eq :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ sinhStrip ∧ σ 0 = -(1 / 6) ∧
      ∀ w ∈ sinhStrip, sinhFactor w = 1 + w ^ 2 * σ w := by
  have hd : DifferentiableOn ℂ (dslope sinh 0) univ :=
    (differentiableOn_dslope univ_mem).2 differentiable_sinh.differentiableOn
  obtain ⟨s, hs, hs0, h⟩ := exists_eq_add_sq_mul univ_mem hd sinh_sub_isBigO
  refine ⟨fun w => -s w / dslope sinh 0 w,
    (hs.mono (subset_univ _)).neg.div (hd.mono (subset_univ _)) fun w => dslope_sinh_ne_zero,
    by simp [hs0], fun w hw => ?_⟩
  have hne := dslope_sinh_ne_zero hw
  rw [sinhFactor]
  field_simp
  linear_combination -(h w)

/-- Away from the imaginary axis the hyperbolic sine grows exponentially. -/
theorem exp_abs_re_le_norm_sinh {w : ℂ} (hw : 1 ≤ |w.re|) :
    Real.exp |w.re| / 4 ≤ ‖sinh w‖ := by
  have h : Real.sinh |w.re| ≤ ‖sinh w‖ := by
    rw [sinh, norm_div, Complex.norm_two, Real.sinh_eq]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rcases le_total 0 w.re with h | h
    · rw [abs_of_nonneg h]; simpa [norm_exp] using norm_sub_norm_le (exp w) (exp (-w))
    · rw [abs_of_nonpos h, neg_neg, norm_sub_rev]
      simpa [norm_exp] using norm_sub_norm_le (exp (-w)) (exp w)
  refine le_trans ?_ h
  rw [Real.sinh_eq]
  have h2 : Real.exp (-|w.re|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  linarith [Real.add_one_le_exp |w.re|]

/-- The factor `(w / sinh w) / w³` decays exponentially along the strip. -/
theorem norm_sinhFactor_div_cube_le {w : ℂ} (hw : 1 ≤ |w.re|) :
    ‖sinhFactor w / w ^ 3‖ ≤ 4 * Real.exp (-|w.re|) := by
  have h1 : 1 ≤ ‖w‖ := hw.trans (Complex.abs_re_le_norm w)
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  rw [sinhFactor_of_ne h0, div_div, norm_div, norm_mul, norm_pow,
    show ‖w‖ / (‖sinh w‖ * ‖w‖ ^ 3) = (‖w‖ ^ 2 * ‖sinh w‖)⁻¹ by field_simp,
    show 4 * Real.exp (-|w.re|) = (Real.exp |w.re| / 4)⁻¹ by rw [Real.exp_neg]; field_simp]
  exact inv_anti₀ (by positivity) ((exp_abs_re_le_norm_sinh hw).trans
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)))

/-- The function `w / sinh w` is bounded by `π / 2` on `|Im w| ≤ π / 2`. -/
theorem norm_sinhFactor_le {w : ℂ} (hw : |w.im| ≤ π / 2) : ‖sinhFactor w‖ ≤ π / 2 := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [sinhFactor_zero, norm_one]
    linarith [Real.two_le_pi]
  rw [sinhFactor_of_ne h0, norm_div, div_le_iff₀
    ((mul_pos (by positivity) (norm_pos_iff.2 h0)).trans_le (le_norm_sinh hw))]
  calc ‖w‖ = π / 2 * (2 / π * ‖w‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_norm_sinh hw) (by positivity)

/-- Boundary integrals of functions that agree on the boundary are equal. -/
theorem rectIntegral_congr {f g : ℂ → ℂ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ z : ℂ, |z.re| = T ∧ a ≤ z.im ∧ z.im ≤ b ∨ |z.re| ≤ T ∧ (z.im = a ∨ z.im = b) →
      f z = g z) :
    rectIntegral f a b T = rectIntegral g a b T := by
  have hx : ∀ c : ℝ, c = a ∨ c = b →
      ∫ x : ℝ in -T..T, f (x + c * I) = ∫ x : ℝ in -T..T, g (x + c * I) := fun c hc =>
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact h _ (Or.inr ⟨by simpa using abs_le.2 hx, by simpa using hc⟩)
  have hy : ∀ c : ℂ, c.im = 0 → |c.re| = T →
      ∫ y : ℝ in a..b, f (c + y * I) = ∫ y : ℝ in a..b, g (c + y * I) := fun c h1 h2 =>
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le hab] at hy
      exact h _ (Or.inl ⟨by simpa using h2, by simpa [h1] using hy.1, by simpa [h1] using hy.2⟩)
  simp only [rectIntegral]
  rw [hx a (Or.inl rfl), hx b (Or.inr rfl), hy T (by simp) (by simp [abs_of_nonneg hT]),
    hy (-T) (by simp) (by simp [abs_of_nonneg hT])]

/-- The boundary integral of a derivative vanishes. -/
theorem rectIntegral_eq_zero_of_hasDerivAt {G P : ℂ → ℂ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ z : ℂ, |z.re| = T ∧ a ≤ z.im ∧ z.im ≤ b ∨ |z.re| ≤ T ∧ (z.im = a ∨ z.im = b) →
      HasDerivAt G (P z) z ∧ ContinuousAt P z) :
    rectIntegral P a b T = 0 := by
  have hx : ∀ c : ℝ, c = a ∨ c = b →
      ∫ x : ℝ in -T..T, P (x + c * I) = G (T + c * I) - G ((-T : ℝ) + c * I) := fun c hc => by
    have he : ∀ x ∈ uIcc (-T) T, HasDerivAt G (P ((x : ℂ) + c * I)) ((x : ℂ) + c * I) ∧
        ContinuousAt P ((x : ℂ) + c * I) := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact h _ (Or.inr ⟨by simpa using abs_le.2 hx, by simpa using hc⟩)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G (x + c * I))
      (fun x hx => ?_) ?_
    · exact (HasDerivAt.comp_add_const (x : ℂ) ((c : ℂ) * I) (he x hx).1).comp_ofReal
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      exact ((he x hx).2.comp (f := fun x : ℝ => (x : ℂ) + c * I)
        (by fun_prop)).continuousWithinAt
  have hy : ∀ c : ℂ, c.im = 0 → |c.re| = T →
      I * ∫ y : ℝ in a..b, P (c + y * I) = G (c + b * I) - G (c + a * I) := fun c h1 h2 => by
    have he : ∀ y ∈ uIcc a b, HasDerivAt G (P (c + y * I)) (c + y * I) ∧
        ContinuousAt P (c + y * I) := fun y hy => by
      rw [uIcc_of_le hab] at hy
      exact h _ (Or.inl ⟨by simpa using h2, by simpa [h1] using hy.1, by simpa [h1] using hy.2⟩)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G (c + y * I))
      (fun y hy => ?_) ?_
    · have hl : HasDerivAt (fun z : ℂ => c + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add c
      exact (((he y hy).1.comp (y : ℂ) hl).comp_ofReal).congr_deriv (mul_comm _ _)
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul fun y hy => ?_)
      exact ((he y hy).2.comp (f := fun y : ℝ => c + (y : ℂ) * I)
        (by fun_prop)).continuousWithinAt
  simp only [rectIntegral]
  rw [hx a (Or.inl rfl), hx b (Or.inr rfl), hy T (by simp) (by simp [abs_of_nonneg hT]),
    hy (-T) (by simp) (by simp [abs_of_nonneg hT])]
  push_cast
  ring

/-- The residue formula for a weight with a triple pole at the origin: the sum of the integrals at
`t` and `1 - t` is a quadratic in `t`. -/
theorem sechIntegral_add_one_sub {ρ σ : ℂ → ℂ} {h : ℝ → ℂ} {C K : ℝ}
    (hσ : DifferentiableOn ℂ σ sinhStrip) (hρ : ∀ w ∈ sinhStrip, ρ w = 1 + w ^ 2 * σ w)
    (heven : ∀ w, ρ (-w) = ρ w) (hh : ∀ s, h s = ρ (contour s) / contour s ^ 3)
    (hc : Continuous h) (hC : ∀ s, ‖h s‖ ≤ C / Real.cosh s)
    (hK : ∀ w : ℂ, |w.im| ≤ π / 2 → 1 ≤ |w.re| → ‖ρ w / w ^ 3‖ ≤ K * Real.exp (-|w.re|))
    {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    sechIntegral h t + sechIntegral h (1 - t) = -(2 * π * I * ((2 * t - 1) ^ 2 / 2 + σ 0)) := by
  set a := 2 * t - 1 with ha
  obtain ⟨ε, hεd, hε0, hε⟩ := exists_exp_mul_eq a
  set ψ : ℂ → ℂ := fun w => ε w + exp (a * w) * σ w
  set f : ℂ → ℂ := fun w => exp (a * w) * (ρ w / w ^ 3)
  set P : ℂ → ℂ := fun w => (w ^ 3)⁻¹ + a * (w ^ 2)⁻¹
  have hπ := Real.pi_pos
  have hψ : DifferentiableOn ℂ ψ sinhStrip :=
    hεd.differentiableOn.add
      ((by fun_prop : Differentiable ℂ fun w => exp (a * w)).differentiableOn.mul hσ)
  have hmem : ∀ z : ℂ, -(π / 2) ≤ z.im → z.im ≤ π / 2 → z ∈ sinhStrip := fun z h1 h2 =>
    show |z.im| < π from abs_lt.2 ⟨by linarith, by linarith⟩
  have hrect : ∀ T : ℝ, 0 < T → rectIntegral f (-(π / 2)) (π / 2) T = 2 * π * I * ψ 0 := by
    intro T hT
    have hab : -(π / 2) ≤ π / 2 := by linarith
    have hedge : ∀ z : ℂ, |z.re| = T ∧ -(π / 2) ≤ z.im ∧ z.im ≤ π / 2 ∨
        |z.re| ≤ T ∧ (z.im = -(π / 2) ∨ z.im = π / 2) → z ≠ 0 ∧ z ∈ sinhStrip := by
      intro z hz
      rcases hz with ⟨h1, h2, h3⟩ | ⟨-, h2⟩
      · exact ⟨fun h0 => by simp [h0] at h1; linarith, hmem z h2 h3⟩
      · refine ⟨fun h0 => ?_, hmem z ?_ ?_⟩
        · rcases h2 with h2 | h2 <;> rw [h0, Complex.zero_im] at h2 <;> linarith
        · rcases h2 with h2 | h2 <;> linarith
        · rcases h2 with h2 | h2 <;> linarith
    have e1 : rectIntegral f (-(π / 2)) (π / 2) T =
        rectIntegral (fun z => ψ z / z - ∑ _i : Unit, (-1 : ℂ) * P z) (-(π / 2)) (π / 2) T := by
      refine rectIntegral_congr hab hT.le fun z hz => ?_
      obtain ⟨h0, hzU⟩ := hedge z hz
      simp only [f, ψ, P, hρ z hzU, Finset.univ_unique, Finset.sum_singleton]
      rw [mul_div_assoc', mul_add (exp (a * z)), mul_one]
      conv_lhs => enter [1, 1]; rw [hε z]
      field_simp
      ring
    rw [e1, rectIntegral_sub_sum Finset.univ (fun _ => (-1 : ℂ)) (fun _ => P) hab hT.le
      (E := {z | z ≠ 0 ∧ z ∈ sinhStrip}) ?_ ?_ ?_,
      rectIntegral_div_eq_sum_of_differentiableOn (S := {0}) (D := fun z => z) isOpen_sinhStrip
        (fun z _ => hmem z) hψ differentiable_fun_id hab hT.le (by simp [hT, hπ])
        (fun z _ _ _ hz => by simpa using hz) (by simp)]
    · rw [rectIntegral_eq_zero_of_hasDerivAt (G := fun w => -(1 / 2) * (w ^ 2)⁻¹ - a * w⁻¹)
        hab hT.le fun z hz => ?_, Finset.sum_singleton,
        rectIntegral_inv_sub (by simp [hπ]) (by simp [hπ]) (by simp [hT])]
      · simp
        ring
      · obtain ⟨h0, -⟩ := hedge z hz
        refine ⟨?_, ((continuousAt_id.pow 3).inv₀ (pow_ne_zero 3 h0)).add
          (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 h0)))⟩
        refine ((((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 h0)).const_mul (-(1 / 2) : ℂ)).sub
          ((hasDerivAt_inv h0).const_mul a)).congr_deriv ?_
        simp only [P]
        field_simp
        push_cast
        ring
    · intro z h1 h2 h3 h4
      refine hedge z ?_
      rcases h4 with h4 | h4
      exacts [Or.inl ⟨h4, h2, h3⟩, Or.inr ⟨h1, h4⟩]
    · exact fun z hz => (hψ.differentiableAt (isOpen_sinhStrip.mem_nhds hz.2)).continuousAt.div
        continuousAt_id hz.1
    · exact fun _ _ z hz => ((continuousAt_id.pow 3).inv₀ (pow_ne_zero 3 hz.1)).add
          (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hz.1)))
  have hup : ∀ x : ℝ, f (x + (π / 2 : ℝ) * I) = exp ((2 * t - 1) * contour x) * h x := fun x => by
    simp [f, hh, contour, ha]
  have hlow : ∀ x : ℝ, f (x + (-(π / 2) : ℝ) * I) =
      -(exp ((2 * (1 - t) - 1) * contour (-x)) * h (-x)) := fun x => by
    have e : (x : ℂ) + (-(π / 2) : ℝ) * I = -contour (-x) := by simp [contour]; ring
    simp only [f, e, heven, hh, Odd.neg_pow (by decide : Odd 3), div_neg, ha]
    rw [mul_neg, show (2 * t - 1) * -contour (-x) = (2 * (1 - t) - 1) * contour (-x) by ring]
  have hiu := integrable_integrand hc hC ht ht'
  have hid := integrable_integrand hc hC (t := 1 - t) (by simpa using ht') (by simpa using ht)
  have haRe : |a.re| < 1 := by simp [ha, abs_lt]; constructor <;> linarith
  have hlim := tendsto_rectIntegral (f := f) (a := -(π / 2)) (b := π / 2)
    (by simpa only [hlow, Pi.neg_def] using hid.comp_neg.neg) (by simpa only [hup] using hiu)
    (B := fun x => Real.exp (|a.im| * (π / 2)) * K * Real.exp (-((1 - |a.re|) * x))) ?_ ?_
  · have h1 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun T hT => (hrect T hT).symm))
    simp only [hup, hlow, integral_neg] at h1
    rw [integral_neg_eq_self (fun x : ℝ => exp ((2 * (1 - t) - 1) * contour x) * h x)] at h1
    simp only [ψ, hε0, mul_zero, exp_zero, one_mul] at h1
    rw [sechIntegral, sechIntegral, ← neg_eq_iff_eq_neg, ← h1]
    ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx y hy
    rw [uIoc_of_le (by linarith), mem_Ioc] at hy
    have hb : ∀ z : ℂ, |z.re| = x → z.im = y →
        ‖f z‖ ≤ Real.exp (|a.im| * (π / 2)) * K * Real.exp (-((1 - |a.re|) * x)) := by
      intro z hzr hzi
      have h1 : ‖exp (a * z)‖ ≤ Real.exp (|a.re| * x + |a.im| * (π / 2)) := by
        rw [norm_exp, Real.exp_le_exp, mul_re]
        have h2 : a.re * z.re ≤ |a.re| * x := by
          rw [← hzr, ← abs_mul]; exact le_abs_self _
        have h3 : -(a.im * z.im) ≤ |a.im| * (π / 2) := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by rw [hzi]; exact abs_le.2 ⟨hy.1.le, hy.2⟩)
            (abs_nonneg _)
        linarith
      have h4 := hK z (by rw [hzi]; exact abs_le.2 ⟨hy.1.le, hy.2⟩) (hzr ▸ hx)
      rw [hzr] at h4
      simp only [f, norm_mul]
      refine (mul_le_mul h1 h4 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [show -((1 - |a.re|) * x) = |a.re| * x + -x by ring, Real.exp_add, Real.exp_add]
      ring
    exact ⟨hb _ (by simp; linarith) (by simp), hb _ (by simp; linarith) (by simp)⟩
  · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 haRe)))).const_mul
        (Real.exp (|a.im| * (π / 2)) * K))

/-- The classical reflection formula. -/
theorem dilog_add_dilog_one_sub {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    dilog t + dilog (1 - t) = -(π * I / 2 * ((2 * t - 1) ^ 2 / 2 - 1 / 6)) := by
  obtain ⟨σ, hσ, hσ0, hSF⟩ := exists_sinhFactor_eq
  have hh : ∀ s, 4 * dilogWeight s = sinhFactor (contour s) / contour s ^ 3 := fun s => by
    rw [sinhFactor_of_ne (contour_ne_zero s), dilogWeight]
    have h1 := contour_ne_zero s
    have h2 : sinh (contour s) ≠ 0 := by
      rw [sinh_contour]; simp [cosh_ofReal_ne_zero]
    field_simp
  have h := sechIntegral_add_one_sub hσ hSF sinhFactor_neg hh
    (continuous_const.mul dilogWeight_props.1)
    (C := 4) (fun s => by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (dilogWeight_props.2 s) (by norm_num))
    (fun w _ hw => norm_sinhFactor_div_cube_le hw) ht ht'
  simp only [sechIntegral, mul_left_comm _ (4 : ℂ), integral_const_mul, hσ0] at h
  simp only [dilog, sechIntegral]
  linear_combination (1 / 4 : ℂ) * h

/-- The classical limit at `1/2`. -/
theorem dilog_half : dilog (1 / 2) = π * I / 24 := by
  have h := dilog_add_dilog_one_sub (t := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The reflection formula of Faddeev's quantum dilogarithm of a real level. -/
theorem levelDilog_add_one_sub {L : ℝ} (hL : 1 ≤ L) {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    levelDilog L t + levelDilog L (1 - t) =
      -(π * I * L / 2 * ((2 * t - 1) ^ 2 / 2 - 1 / 6)) + π * I / (12 * L) := by
  obtain ⟨σ, hσ, hσ0, hSF⟩ := exists_sinhFactor_eq
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  have hh : ∀ s, 4 / (L : ℂ) * levelWeight L s =
      (fun w => sinhFactor w * sinhFactor (w / L)) (contour s) / contour s ^ 3 := fun s => by
    have h1 := contour_ne_zero s
    have h2 : sinh (contour s) ≠ 0 := by
      rw [sinh_contour]; simp [cosh_ofReal_ne_zero]
    have h3 := sinh_contour_div_ne_zero hL s
    simp only [sinhFactor_of_ne h1, sinhFactor_of_ne (div_ne_zero h1 hLC), levelWeight]
    field_simp
  have hmaps : ∀ w ∈ sinhStrip, w / (L : ℂ) ∈ sinhStrip := fun w => div_ofReal_mem_sinhStrip hL
  have hσL : DifferentiableOn ℂ (fun w => σ (w / L)) sinhStrip := hσ.comp (by fun_prop) hmaps
  obtain ⟨hw, hb⟩ := levelWeight_props hL
  have h := sechIntegral_add_one_sub
    (ρ := fun w => sinhFactor w * sinhFactor (w / L))
    (σ := fun w => σ w + σ (w / L) * ((L : ℂ) ^ 2)⁻¹ + w ^ 2 * σ w * σ (w / L) * ((L : ℂ) ^ 2)⁻¹)
    ((hσ.add (hσL.mul_const _)).add
      (((((differentiable_id.pow 2).differentiableOn).mul hσ).mul hσL).mul_const _))
    (fun w hw => by rw [hSF w hw, hSF _ (hmaps w hw), div_pow]; field_simp; ring)
    (fun w => by simp only [neg_div, sinhFactor_neg]) hh (continuous_const.mul hw)
    (C := 4) (fun s => by
      rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_real, Real.norm_eq_abs,
        abs_of_pos hL0]
      refine (mul_le_mul_of_nonneg_left (hb s) (by positivity)).trans (le_of_eq ?_)
      field_simp)
    (K := π / 2 * 4) (fun w hwi hwr => by
      rw [mul_div_right_comm, norm_mul, mul_comm ‖_‖, mul_assoc]
      refine mul_le_mul (norm_sinhFactor_le ?_) (norm_sinhFactor_div_cube_le hwr)
        (norm_nonneg _) (by positivity)
      rw [Complex.div_ofReal_im, abs_div, abs_of_pos hL0]
      exact (div_le_self (abs_nonneg _) hL).trans hwi) ht ht'
  simp only [sechIntegral, mul_left_comm _ (4 / (L : ℂ)), integral_const_mul, zero_div, hσ0] at h
  simp only [levelDilog, sechIntegral]
  refine mul_left_cancel₀ (div_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hLC) ?_
  rw [mul_add (4 / (L : ℂ)), h]
  field_simp
  ring

/-- On a closed strip inside `0 < Im w < π` the hyperbolic sine grows exponentially. -/
theorem exists_mul_exp_le_norm_sinh {a b : ℝ} (ha : 0 < a) (hb : b < π) :
    ∃ k > 0, ∀ w : ℂ, a ≤ w.im → w.im ≤ b → k * Real.exp |w.re| ≤ ‖sinh w‖ := by
  obtain ⟨m, hm, hsin⟩ := (isCompact_Icc (a := a) (b := b)).exists_forall_le'
    Real.continuous_sin.continuousOn (a := 0)
    fun y hy => Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hy.1) (hy.2.trans_lt hb)
  refine ⟨min (1 / 4) (m * Real.exp (-1)), by positivity, fun w h1 h2 => ?_⟩
  rcases le_total 1 |w.re| with h | h
  · refine le_trans ?_ (exp_abs_re_le_norm_sinh h)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans_eq (by ring)
  · refine le_trans ?_ ((hsin _ ⟨h1, h2⟩).trans
      ((le_abs_self _).trans (abs_sin_im_le_norm_sinh w)))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.2 (by linarith))

/-- The difference of the integrands at `1/(2L)` and `1 - 1/(2L)`. -/
def endpointWeight (L s : ℝ) : ℂ :=
  (cosh (contour s) / sinh (contour s) - cosh (contour s / L) / sinh (contour s / L)) /
    (2 * contour s)

/-- The derivative of `endpointWeight` in the level. -/
def endpointWeightDeriv (L s : ℝ) : ℂ := -(2 * (L : ℂ) ^ 2 * sinh (contour s / L) ^ 2)⁻¹

/-- The integrands at the two endpoints differ by `endpointWeight`. -/
theorem integrand_sub_eq_endpointWeight {L : ℝ} (hL : 1 ≤ L) (s : ℝ) :
    exp ((2 * (1 / (2 * (L : ℂ))) - 1) * contour s) * levelWeight L s -
        exp ((2 * (1 - 1 / (2 * (L : ℂ))) - 1) * contour s) * levelWeight L s =
      endpointWeight L s := by
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans_le hL).ne'
  have h1 := contour_ne_zero s
  have h2 : sinh (contour s) ≠ 0 := by
    rw [sinh_contour]; simp [cosh_ofReal_ne_zero]
  have h3 := sinh_contour_div_ne_zero hL s
  have e : ∀ z : ℂ, exp z - exp (-z) = 2 * sinh z := fun z => by rw [sinh]; ring
  rw [← sub_mul, show (2 * (1 - 1 / (2 * (L : ℂ))) - 1) * contour s =
      -((2 * (1 / (2 * (L : ℂ))) - 1) * contour s) by ring, e,
    show (2 * (1 / (2 * (L : ℂ))) - 1) * contour s = contour s / L - contour s by field_simp,
    sinh_sub, levelWeight, endpointWeight]
  field_simp
  ring

/-- The derivative in the level of the difference of the integrands. -/
theorem hasDerivAt_endpointWeight {L : ℝ} (hL : 0 < L) (s : ℝ)
    (hs : sinh (contour s / L) ≠ 0) :
    HasDerivAt (fun l => endpointWeight l s) (endpointWeightDeriv L s) L := by
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have h1 := contour_ne_zero s
  have hd : HasDerivAt (fun z : ℂ => contour s / z) (-contour s / (L : ℂ) ^ 2) (L : ℂ) :=
    ((hasDerivAt_const (L : ℂ) (contour s)).div (hasDerivAt_id' (L : ℂ)) hLC).congr_deriv
      (by ring)
  refine ((((hd.ccosh.div hd.csinh hs).const_sub
    (cosh (contour s) / sinh (contour s))).div_const (2 * contour s)).comp_ofReal).congr_deriv ?_
  have := cosh_sq_sub_sinh_sq (contour s / L)
  rw [endpointWeightDeriv]
  field_simp
  linear_combination -this

/-- The integral of the derivative is `1 / L`. -/
theorem integral_endpointWeightDeriv {L : ℝ} (hL : 1 ≤ L) :
    ∫ s, endpointWeightDeriv L s = ((L⁻¹ : ℝ) : ℂ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  have hre : ∀ s, (contour s / L).re = s / L := fun s => by simp [contour, Complex.div_ofReal_re]
  set F : ℝ → ℂ := fun s => cosh (contour s / L) / sinh (contour s / L) / (2 * (L : ℂ))
  have hF : ∀ s, HasDerivAt F (endpointWeightDeriv L s) s := fun s => by
    have hne := sinh_contour_div_ne_zero hL s
    have hd : HasDerivAt (fun z : ℂ => (z + π / 2 * I) / L) (1 / (L : ℂ)) (s : ℂ) :=
      ((hasDerivAt_id' (s : ℂ)).add_const _).div_const _
    refine (((hd.ccosh.div hd.csinh hne).div_const (2 * (L : ℂ))).comp_ofReal).congr_deriv ?_
    have := cosh_sq_sub_sinh_sq (contour s / L)
    rw [endpointWeightDeriv, ← contour]
    field_simp
    linear_combination -this
  have hint : Integrable (endpointWeightDeriv L) := by
    obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / L) (b := π / 2)
      (by positivity) (by linarith [Real.pi_pos])
    refine ((integrable_exp_neg_mul_abs (c := 2 / L) (by positivity)).const_mul
      (2 * L ^ 2 * k ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact (Continuous.inv₀ (by unfold contour; fun_prop) fun s => mul_ne_zero
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hLC))
          (pow_ne_zero 2 (sinh_contour_div_ne_zero hL s))).neg.aestronglyMeasurable
    · have him : (contour s / L).im = π / 2 / L := by simp [contour, Complex.div_ofReal_im]
      have h := hsinh (contour s / L) him.ge
        (him.le.trans (div_le_self (by positivity) hL))
      rw [hre, abs_div, abs_of_pos hL0] at h
      rw [endpointWeightDeriv, norm_neg, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_two, norm_real, Real.norm_eq_abs, abs_of_pos hL0, Real.exp_neg,
        ← mul_inv]
      refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)))
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (|s| / L) = 2 / L * |s| by
        push_cast; ring]
      ring
  have hlim : ∀ {l : Filter ℝ} {δ : ℝ}, (δ = 1 ∨ δ = -1) →
      Tendsto (fun s => δ * (s / L)) l atTop → Tendsto F l (𝓝 ((δ : ℂ) / (2 * L))) := by
    intro l δ hδ hl
    have hw : Tendsto (fun s => exp (-(2 * δ) * (contour s / L))) l (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have e : ∀ s, ‖exp (-(2 * (δ : ℂ)) * (contour s / L))‖ = Real.exp (-(2 * (δ * (s / L)))) :=
        fun s => by
          rw [norm_exp, mul_re, hre]
          simp
          ring
      simp only [e]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop two_pos))
    have h1 := (((hw.const_add 1).div (hw.const_sub 1) (by simp)).const_mul (δ : ℂ)).div_const
      (2 * (L : ℂ))
    simp only [add_zero, sub_zero, div_one, mul_one] at h1
    refine h1.congr fun s => ?_
    have hne := sinh_contour_div_ne_zero hL s
    simp only [F, sinh, cosh] at hne ⊢
    have h2 := exp_ne_zero (contour s / L)
    rw [exp_neg] at hne ⊢
    rcases hδ with rfl | rfl
    · simp only [Pi.div_apply, ofReal_one, mul_one, one_mul, neg_mul, two_mul, neg_add,
        exp_add, exp_neg]
      field_simp at hne ⊢
    · simp only [Pi.div_apply, ofReal_neg, ofReal_one, mul_one, mul_neg, neg_neg, neg_mul, one_mul,
        two_mul, exp_add]
      field_simp at hne ⊢
      have h3 := sub_ne_zero.2 (sub_ne_zero.1 (div_ne_zero_iff.1 hne).1).symm
      field_simp [(div_ne_zero_iff.1 hne).1]
      ring
  rw [integral_of_hasDerivAt_of_tendsto hF hint
    (hlim (δ := -1) (Or.inr rfl) (by simpa using tendsto_id.atBot_div_const hL0))
    (hlim (δ := 1) (Or.inl rfl) (by simpa using tendsto_id.atTop_div_const hL0))]
  push_cast
  field_simp
  ring

/-- The value at `1/(2L)` exceeds that at `1 - 1/(2L)` by exactly `log L`. -/
theorem integral_endpointWeight {L : ℝ} (hL : 1 ≤ L) :
    ∫ s, endpointWeight L s = (Real.log L : ℂ) := by
  have hint : ∀ l : ℝ, 1 ≤ l → Integrable (endpointWeight l) := fun l hl => by
    have hx : 0 < (1 / (2 * (l : ℂ))).re ∧ (1 / (2 * (l : ℂ))).re < 1 := by
      rw [show 1 / (2 * (l : ℂ)) = ((1 / (2 * l) : ℝ) : ℂ) by push_cast; rfl, ofReal_re,
        div_lt_one (by linarith)]
      exact ⟨by positivity, by linarith⟩
    obtain ⟨hw, hb⟩ := levelWeight_props hl
    exact ((integrable_integrand hw hb hx.1 hx.2).sub (integrable_integrand hw hb
      (t := 1 - 1 / (2 * (l : ℂ))) (by rw [sub_re, one_re]; linarith [hx.2])
      (by rw [sub_re, one_re]; linarith [hx.1]))).congr
      (Eventually.of_forall fun s => integrand_sub_eq_endpointWeight hl s)
  have hderiv : ∀ l : ℝ, 1 ≤ l →
      HasDerivAt (fun l => ∫ s, endpointWeight l s) ((l⁻¹ : ℝ) : ℂ) l := fun l hl => by
    rw [← integral_endpointWeightDeriv hl]
    have hl0 : 0 < l := zero_lt_one.trans_le hl
    obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / (l + 1 / 4)) (b := 2 * π / 3)
      (by positivity) (by linarith [Real.pi_pos])
    have him : ∀ (y : ℝ), y ∈ Metric.ball l (1 / 4) → ∀ s,
        3 / 4 < y ∧ k * Real.exp (|s| / y) ≤ ‖sinh (contour s / y)‖ := fun y hy s => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy0 : 3 / 4 < y := by linarith
      have e : (contour s / y).im = π / 2 / y := by simp [contour, Complex.div_ofReal_im]
      have e' : (contour s / y).re = s / y := by simp [contour, Complex.div_ofReal_re]
      have h := hsinh (contour s / y)
        (e ▸ div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) (by
          rw [e, div_le_iff₀ (by linarith)]
          nlinarith [Real.pi_pos])
      rw [e', abs_div, abs_of_pos (show 0 < y by linarith)] at h
      exact ⟨hy0, h⟩
    have hne : ∀ y ∈ Metric.ball l (1 / 4), ∀ s, sinh (contour s / (y : ℂ)) ≠ 0 := fun y hy s =>
      norm_pos_iff.1 ((mul_pos hk (Real.exp_pos _)).trans_le (him y hy s).2)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun s => (k ^ 2)⁻¹ * Real.exp (-(2 / (l + 1 / 4) * |s|)))
      (Metric.ball_mem_nhds l (by norm_num : (0 : ℝ) < 1 / 4)) ?_ (hint l hl) ?_ ?_
      ((integrable_exp_neg_mul_abs (by positivity)).const_mul _)
      (Eventually.of_forall fun s y hy =>
        hasDerivAt_endpointWeight (by linarith [(him y hy s).1]) s (hne y hy s))).2
    · filter_upwards [Metric.ball_mem_nhds l (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      refine (Continuous.div (Continuous.sub ?_ ?_) (by unfold contour; fun_prop)
        fun s => mul_ne_zero two_ne_zero (contour_ne_zero s)).aestronglyMeasurable
      · exact Continuous.div (by unfold contour; fun_prop) (by unfold contour; fun_prop)
          fun s => by rw [sinh_contour]; simp [cosh_ofReal_ne_zero]
      · exact Continuous.div (by unfold contour; fun_prop) (by unfold contour; fun_prop) (hne y hy)
    · exact (Continuous.inv₀ (by unfold contour; fun_prop) fun s => mul_ne_zero
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hl0.ne')))
          (pow_ne_zero 2 (sinh_contour_div_ne_zero hl s))).neg.aestronglyMeasurable
    · refine Eventually.of_forall fun s y hy => ?_
      obtain ⟨hy0, h⟩ := him y hy s
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rw [endpointWeightDeriv, norm_neg, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_two, norm_real, Real.norm_eq_abs, sq_abs, Real.exp_neg, ← mul_inv]
      refine inv_anti₀ (by positivity) (le_trans ?_
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)))
      rw [mul_pow, ← Real.exp_nat_mul]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by nlinarith))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)) zero_le_two
  have hd0 : ∀ l : ℝ, 1 ≤ l →
      HasDerivAt (fun l => (∫ s, endpointWeight l s) - (Real.log l : ℂ)) 0 l := fun l hl =>
    ((hderiv l hl).sub (Real.hasDerivAt_log (zero_lt_one.trans_le hl).ne').ofReal_comp).congr_deriv
      (sub_self _)
  have h1 : ∫ s, endpointWeight 1 s = 0 := by simp [endpointWeight]
  have h := constant_of_has_deriv_right_zero
    (fun l hl => (hd0 l hl.1).continuousAt.continuousWithinAt)
    (fun l hl => (hd0 l hl.1).hasDerivWithinAt) L (right_mem_Icc.2 hL)
  simpa [h1, sub_eq_zero] using h

/-- The exact value of the quantum dilogarithm of real level `L` at `1/(2L)`. -/
theorem levelDilog_endpoint {L : ℝ} (hL : 1 ≤ L) :
    levelDilog L (1 / (2 * L)) =
      (Real.log L / 2 : ℝ) - π * I * L / 12 + π * I / 4 - π * I / (12 * L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  set x : ℝ := 1 / (2 * L) with hx
  have hxc : (x : ℂ) = 1 / (2 * L) := by simp [hx]
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    linarith
  have hsum := levelDilog_add_one_sub hL (t := (x : ℂ)) (by simpa) (by simpa)
  have hdiff : levelDilog L x - levelDilog L (1 - x) = (Real.log L : ℂ) := by
    obtain ⟨hw, hb⟩ := levelWeight_props hL
    rw [← integral_endpointWeight hL, hxc, levelDilog, levelDilog, sechIntegral, sechIntegral,
      ← integral_sub (integrable_integrand hw hb (by rw [← hxc]; simpa) (by rw [← hxc]; simpa))
        (integrable_integrand hw hb (by rw [← hxc]; simpa) (by rw [← hxc]; simpa))]
    exact integral_congr_ae (Eventually.of_forall (integrand_sub_eq_endpointWeight hL))
  rw [← hxc]
  have key : 2 * levelDilog L x = (Real.log L : ℂ) +
      (-(π * I * L / 2 * ((2 * (x : ℂ) - 1) ^ 2 / 2 - 1 / 6)) + π * I / (12 * L)) := by
    linear_combination hsum + hdiff
  rw [hxc] at key ⊢
  push_cast
  linear_combination (norm := (field_simp; ring)) (1 / 2 : ℂ) * key

/-- The exact value at the first lattice point. -/
theorem qdilog_endpoint {N : ℕ} (hN : 0 < N) :
    qdilog N (1 / (2 * N)) =
      (Real.log N / 2 : ℝ) - π * I * N / 12 + π * I / 4 - π * I / (12 * N) := by
  simpa [levelDilog_natCast] using levelDilog_endpoint (L := (N : ℝ)) (Nat.one_le_cast.2 hN)

end VolumeConjecture.Expansion

end
