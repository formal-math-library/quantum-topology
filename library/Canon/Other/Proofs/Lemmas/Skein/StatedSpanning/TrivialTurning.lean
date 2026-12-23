import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlaneArcTurning

/-!
# The turning of an arc above its ends

The velocity of a smooth embedded plane arc that lies above the line of its two ends, which it
leaves upwards and reaches downwards, has a smooth logarithm that starts with angle in `(0,π)` and
ends with angle in `(-π,0)` if the arc runs to the right and in `(π,2π)` if it runs to the left.
-/

noncomputable section

open Set Real Complex
open scoped ContDiff

namespace Canon

/-- A smooth logarithm of the velocity of an embedded arc above the line of its ends, with the
angles at both ends. -/
theorem exists_log_velocity_of_arc_above {ζ : ℝ → ℂ} (hζ : ContDiffOn ℝ ∞ ζ (Icc 0 1))
    (hinj : InjOn ζ (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ (Icc 0 1) t ≠ 0)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ t).im) (h0 : (ζ 0).im = 0) (h1 : (ζ 1).im = 0)
    (d0 : 0 < (derivWithin ζ (Icc 0 1) 0).im) (d1 : (derivWithin ζ (Icc 0 1) 1).im < 0) :
    ∃ L : ℝ → ℂ, ContDiffOn ℝ ∞ L (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = derivWithin ζ (Icc 0 1) t) ∧
      (L 0).im ∈ Ioo 0 π ∧ ((ζ 0).re < (ζ 1).re → (L 1).im ∈ Ioo (-π) 0) ∧
      ((ζ 1).re < (ζ 0).re → (L 1).im ∈ Ioo π (2 * π)) := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd' : ContDiffOn ℝ ∞ (derivWithin ζ (Icc 0 1)) (Icc 0 1) :=
    hζ.derivWithin hU (by simp)
  let cl : ℝ → ℝ := fun d => max 0 (min 1 d)
  have hcl : ∀ d, cl d ∈ Icc (0 : ℝ) 1 :=
    fun d => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclid : ∀ d ∈ Icc (0 : ℝ) 1, cl d = d := fun d hd => by simp [cl, hd.1, hd.2]
  -- the arc continued along its tangents
  let c' : ℝ → ℂ := fun d => derivWithin ζ (Icc 0 1) (cl d)
  have hc' : Continuous c' := hd'.continuousOn.comp_continuous (by fun_prop) hcl
  let c : ℝ → ℂ := fun t => ζ 0 + ∫ r in (0 : ℝ)..t, c' r
  have hd : ∀ t, HasDerivAt c (c' t) t := fun t =>
    ((hc'.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hcζ : ∀ t ∈ Icc (0 : ℝ) 1, c t = ζ t := fun t ht => by
    have e : ∫ r in (0 : ℝ)..t, c' r = ζ t - ζ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hζ.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun r hr => ?_)
        (hc'.intervalIntegrable _ _)
      have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le ht.2⟩
      have := (hζ.differentiableOn (by simp) r (Ioo_subset_Icc_self hr')).hasDerivWithinAt
      simp only [c', hclid r (Ioo_subset_Icc_self hr')]
      exact this.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    simp [c, e]
  -- the secant on the triangle, spread to the whole plane
  let F : ℝ × ℝ → ℂ := fun q => meanSlope c' (min (cl q.1) (cl q.2)) (max (cl q.1) (cl q.2))
  have hFc : Continuous F := (continuous_meanSlope hc').comp
    (f := fun q : ℝ × ℝ => (min (cl q.1) (cl q.2), max (cl q.1) (cl q.2))) (by fun_prop)
  have hF : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      F (s, t) = meanSlope c' s t := fun s t hs hst ht => by
    simp [F, hclid s ⟨hs, hst.trans ht⟩, hclid t ⟨hs.trans hst, ht⟩, hst]
  have hslope : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ((t - s : ℝ) : ℂ) * F (s, t) = ζ t - ζ s := by
    intro s t hs hst ht
    rw [hF s t hs hst ht, ← hcζ s ⟨hs, hst.trans ht⟩, ← hcζ t ⟨hs.trans hst, ht⟩]
    simpa using sub_mul_meanSlope hd hc' s t
  have hdiag : ∀ t ∈ Icc (0 : ℝ) 1, F (t, t) = derivWithin ζ (Icc 0 1) t := fun t ht => by
    simp [hF t t ht.1 le_rfl ht.2, meanSlope_self, c', hclid t ht]
  have hF0 : ∀ q, F q ≠ 0 := fun q hq => by
    set s := min (cl q.1) (cl q.2)
    set t := max (cl q.1) (cl q.2)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (hcl _).1 (hcl _).1, (min_le_left _ _).trans (hcl _).2⟩
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hcl _).1.trans (le_max_left _ _), max_le (hcl _).2 (hcl _).2⟩
    have hq' : meanSlope c' s t = 0 := hq
    rcases (min_le_max : s ≤ t).eq_or_lt with e | e
    · rw [show t = s from e.symm, meanSlope_self] at hq'
      exact hne _ hs (by simpa [c', hclid s hs] using hq')
    · have := hslope s t hs.1 e.le ht.2
      rw [hF s t hs.1 e.le ht.2, hq', mul_zero, eq_comm, sub_eq_zero] at this
      exact e.ne (hinj hs ht this.symm)
  obtain ⟨M, hM, hMF⟩ := exists_continuous_log hFc hF0
  -- the logarithm that starts with the principal value
  let Λ : ℝ × ℝ → ℂ := fun q => M q + (log (F (0, 0)) - M (0, 0))
  have hΛ : Continuous Λ := by fun_prop
  have hΛF : ∀ q, exp (Λ q) = F q := fun q => by
    simp only [Λ, Complex.exp_add, Complex.exp_sub, Complex.exp_log (hF0 _), hMF]
    rw [div_self (hF0 _), mul_one]
  have hsin : ∀ q, (F q).im = Real.exp (Λ q).re * Real.sin (Λ q).im := fun q => by
    rw [← hΛF q, Complex.exp_im]
  have hcos : ∀ q, (F q).re = Real.exp (Λ q).re * Real.cos (Λ q).im := fun q => by
    rw [← hΛF q, Complex.exp_re]
  have hπ := pi_pos
  have hstart : (Λ (0, 0)).im ∈ Ioo 0 π := by
    have e : F (0, 0) = _ := hdiag 0 (left_mem_Icc.2 zero_le_one)
    rw [show Λ (0, 0) = log (F (0, 0)) by simp [Λ], log_im, e]
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 d0.le) fun h => d0.ne' (arg_eq_zero_iff.1 h.symm).2,
      lt_of_le_of_ne (arg_le_pi _) fun h => d0.ne' (arg_eq_pi_iff.1 h).2⟩
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Λ (0, t)).im := fun t ht => by
    refine nonneg_of_mul_nonneg_right (?_ : (0 : ℝ) ≤ _ * _) (Real.exp_pos (Λ (0, t)).re)
    rw [← hsin]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hdiag 0 ht]; exact d0.le
    · have := congrArg Complex.im (hslope 0 t le_rfl ht.1 ht.2)
      simp only [sub_zero, Complex.im_ofReal_mul, Complex.sub_im, h0] at this
      exact nonneg_of_mul_nonneg_right (this ▸ him t ht) ht0
  have htop : ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (Λ (s, 1)).im ≤ 0 := fun s hs => by
    refine nonpos_of_mul_nonpos_right (?_ : _ * _ ≤ (0 : ℝ)) (Real.exp_pos (Λ (s, 1)).re)
    rw [← hsin]
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [hdiag 1 hs]; exact d1.le
    · have := congrArg Complex.im (hslope s 1 hs.1 hs.2 le_rfl)
      simp only [Complex.im_ofReal_mul, Complex.sub_im, h1] at this
      exact nonpos_of_mul_nonpos_right (by linarith [him s hs]) (sub_pos.2 hs1)
  have hlong := hslope 0 1 le_rfl zero_le_one le_rfl
  simp only [sub_zero, Complex.ofReal_one, one_mul] at hlong
  have hmid : (Λ (0, 1)).im ∈ Icc 0 π := mem_Icc_of_sin_nonneg
    (f := fun t => (Λ (0, t)).im) (by fun_prop) hbot ⟨hstart.1.le, hstart.2.le⟩
  have hmid0 : Real.sin (Λ (0, 1)).im = 0 := by
    have := hsin (0, 1)
    rw [hlong, Complex.sub_im, h1, h0, sub_self, zero_eq_mul] at this
    exact this.resolve_left (Real.exp_ne_zero _)
  have hmid' : (Λ (0, 1)).im = 0 ∨ (Λ (0, 1)).im = π := by
    rcases hmid.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases hmid.2.eq_or_lt with h' | h'
    · exact .inr h'
    · exact absurd hmid0 (Real.sin_pos_of_pos_of_lt_pi h h').ne'
  have hend : Real.sin (Λ (1, 1)).im ≠ 0 := fun h => by
    have := hsin (1, 1)
    rw [hdiag 1 (right_mem_Icc.2 zero_le_one), h, mul_zero] at this
    exact d1.ne this
  have hre := hcos (0, 1)
  rw [hlong, Complex.sub_re] at hre
  refine ⟨fun t => Λ (t, t), contDiffOn_of_exp_eq (Continuous.continuousOn (by fun_prop)) hd'
    fun t ht => by rw [hΛF, hdiag t ht], fun t ht => by rw [hΛF, hdiag t ht], hstart,
    fun hlt => ?_, fun hlt => ?_⟩
  · have e : (Λ (0, 1)).im = 0 := hmid'.resolve_right fun e => by
      rw [e, Real.cos_pi, mul_neg_one] at hre
      linarith [Real.exp_pos (Λ (0, 1)).re]
    have h := mem_Icc_of_sin_nonneg (f := fun s => -(Λ (s, 1)).im) (by fun_prop)
      (fun s hs => by simpa using htop s hs) (by simp [e, hπ.le])
    refine ⟨lt_of_le_of_ne (by linarith [h.2]) fun e' => hend ?_,
      lt_of_le_of_ne (by linarith [h.1]) fun e' => hend ?_⟩
    · rw [← e', Real.sin_neg, Real.sin_pi, neg_zero]
    · rw [e', Real.sin_zero]
  · have e : (Λ (0, 1)).im = π := hmid'.resolve_left fun e => by
      rw [e, Real.cos_zero, mul_one] at hre
      linarith [Real.exp_pos (Λ (0, 1)).re]
    have h := mem_Icc_of_sin_nonneg (f := fun s => (Λ (s, 1)).im - π) (by fun_prop)
      (fun s hs => by simpa using htop s hs) (by simp [e, hπ.le])
    refine ⟨lt_of_le_of_ne (by linarith [h.1]) fun e' => hend ?_,
      lt_of_le_of_ne (by linarith [h.2]) fun e' => hend ?_⟩
    · rw [← e', Real.sin_pi]
    · rw [e', Real.sin_two_pi]

end Canon

end
