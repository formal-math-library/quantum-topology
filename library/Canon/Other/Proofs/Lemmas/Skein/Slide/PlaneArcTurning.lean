import Canon.Other.Proofs.Lemmas.Topology.TangentTurning

/-!
# The turning of an embedded top arc

An embedded plane arc that leaves downwards, never rises above its two ends and comes back
upwards to the left of where it started turns by `-π`: the secant map on the triangle
`0 ≤ s ≤ t ≤ 1` carries the velocity to the path of secants from the first end and to the last.

## Main results

* `Canon.exists_angle_of_arc`
* `Canon.Skein.Slide.exists_angle_of_topArc`
-/

noncomputable section

open Real Set Complex

namespace Canon

/-- An angle with nonnegative sine that starts between `0` and `π` stays there. -/
theorem mem_Icc_of_sin_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ d ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (f d)) (h0 : f 0 ∈ Icc 0 π) : f 1 ∈ Icc 0 π := by
  have hπ := pi_pos
  have key : ∀ x, x ∈ uIcc (f 0) (f 1) → 0 ≤ Real.sin x := fun x hx => by
    obtain ⟨d, hd, rfl⟩ := intermediate_value_uIcc hf.continuousOn hx
    rw [uIcc_of_le zero_le_one] at hd
    exact h d hd
  refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
  · have hx := key (max (f 1) (-(π / 2)))
      (mem_uIcc.2 (.inr ⟨le_max_left _ _, max_le (by linarith [h0.1]) (by linarith [h0.1])⟩))
    exact hx.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (max_lt hlt (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
  · have hx := key (min (f 1) (π + π / 2))
      (mem_uIcc.2 (.inl ⟨le_min (by linarith [h0.2]) (by linarith [h0.2]), min_le_left _ _⟩))
    rw [show min (f 1) (π + π / 2) = (min (f 1) (π + π / 2) - π) + π by ring,
      Real.sin_add_pi, neg_nonneg] at hx
    exact hx.not_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (lt_min hlt (by linarith)))
      (by linarith [min_le_right (f 1) (π + π / 2)]))

/-- An embedded plane arc that leaves downwards, never rises above its ends, and comes back
upwards to the left of its start has a continuous angle of velocity that goes from `-π/2` to
`-3π/2`. -/
theorem exists_angle_of_arc {c c' : ℝ → ℂ} (hd : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c')
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, c' t ≠ 0) (hinj : InjOn c (Icc 0 1))
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, (c t).im ≤ (c 0).im) (h1 : (c 1).im = (c 0).im)
    (hlt : (c 1).re < (c 0).re) (h0re : (c' 0).re = 0) (h0im : (c' 0).im < 0)
    (h1re : (c' 1).re = 0) (h1im : 0 < (c' 1).im) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = -(π / 2) ∧ θ 1 = -(3 * π / 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c' t = (‖c' t‖ : ℂ) * Complex.exp (θ t * I) := by
  let cl : ℝ → ℝ := fun d => max 0 (min 1 d)
  have hcl : ∀ d, cl d ∈ Icc (0 : ℝ) 1 :=
    fun d => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclid : ∀ d ∈ Icc (0 : ℝ) 1, cl d = d := fun d hd => by simp [cl, hd.1, hd.2]
  -- the secant on the triangle, spread to the whole plane
  let F : ℝ × ℝ → ℂ := fun q => meanSlope c' (min (cl q.1) (cl q.2)) (max (cl q.1) (cl q.2))
  have hFc : Continuous F := (continuous_meanSlope hc').comp
    (f := fun q : ℝ × ℝ => (min (cl q.1) (cl q.2), max (cl q.1) (cl q.2))) (by fun_prop)
  have hF : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → F (s, t) = meanSlope c' s t := fun s t hs hst ht =>
      by
    simp [F, hclid s ⟨hs, hst.trans ht⟩, hclid t ⟨hs.trans hst, ht⟩, hst]
  have hF0 : ∀ q, F q ≠ 0 := fun q hq => by
    have hs : min (cl q.1) (cl q.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (hcl _).1 (hcl _).1, (min_le_left _ _).trans (hcl _).2⟩
    have ht : max (cl q.1) (cl q.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hcl _).1.trans (le_max_left _ _), max_le (hcl _).2 (hcl _).2⟩
    obtain e | e := (min_le_max : min (cl q.1) (cl q.2) ≤ max (cl q.1) (cl q.2)).eq_or_lt
    · rw [show F q = c' (min (cl q.1) (cl q.2)) by simp only [F, ← e, meanSlope_self]] at hq
      exact hne _ hs hq
    · have := sub_mul_meanSlope hd hc' (min (cl q.1) (cl q.2)) (max (cl q.1) (cl q.2))
      rw [show meanSlope c' _ _ = 0 from hq, mul_zero, eq_comm, sub_eq_zero] at this
      exact e.ne (hinj hs ht this.symm)
  obtain ⟨L, hL, hLF⟩ := exists_continuous_log hFc hF0
  have hre : ∀ q, (F q).re = Real.exp (L q).re * Real.cos (L q).im := fun q => by
    rw [← hLF q, Complex.exp_re]
  have him : ∀ q, (F q).im = Real.exp (L q).re * Real.sin (L q).im := fun q => by
    rw [← hLF q, Complex.exp_im]
  -- shift the angle so that it starts at `-π/2`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (L (0, 0)).im + π / 2 = n * (2 * π) := by
    have hr := hre (0, 0)
    have hi := him (0, 0)
    rw [hF 0 0 le_rfl le_rfl zero_le_one, meanSlope_self] at hr hi
    rw [h0re, zero_eq_mul] at hr
    have hc := hr.resolve_left (Real.exp_ne_zero _)
    have hs : Real.sin (L (0, 0)).im < 0 := by
      have := hi ▸ h0im
      exact neg_of_mul_neg_right this (Real.exp_pos _).le
    have h := Real.sin_sq_add_cos_sq (L (0, 0)).im
    rw [hc] at h
    have : Real.cos ((L (0, 0)).im + π / 2) = 1 := by
      rw [Real.cos_add_pi_div_two]
      nlinarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 this
    exact ⟨n, hn.symm⟩
  let Θ : ℝ × ℝ → ℝ := fun q => (L q).im - n * (2 * π)
  have hΘc : Continuous Θ := by fun_prop
  have hsin : ∀ q, Real.sin (L q).im = Real.sin (Θ q) := fun q =>
    (Real.sin_sub_int_mul_two_pi _ n).symm
  have hcos : ∀ q, Real.cos (L q).im = Real.cos (Θ q) := fun q =>
    (Real.cos_sub_int_mul_two_pi _ n).symm
  have hπ := pi_pos
  have hstart : Θ (0, 0) = -(π / 2) := by simp only [Θ]; linarith
  -- along the secants from the first end the sine is not positive
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1, Real.sin (Θ (0, t)) ≤ 0 := fun t ht => by
    rw [← hsin]
    refine nonpos_of_mul_nonpos_right (?_ : _ * _ ≤ (0 : ℝ)) (Real.exp_pos (L (0, t)).re)
    rw [← him, hF 0 t le_rfl ht.1 ht.2]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [meanSlope_self]; exact h0im.le
    · have := congrArg Complex.im (sub_mul_meanSlope hd hc' 0 t)
      simp only [sub_zero, Complex.im_ofReal_mul, Complex.sub_im] at this
      exact nonpos_of_mul_nonpos_right (by linarith [hle t ht]) ht0
  have htop : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Θ (s, 1)) := fun s hs => by
    rw [← hsin]
    refine nonneg_of_mul_nonneg_right (?_ : (0 : ℝ) ≤ _ * _) (Real.exp_pos (L (s, 1)).re)
    rw [← him, hF s 1 hs.1 hs.2 le_rfl]
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [meanSlope_self]; exact h1im.le
    · have := congrArg Complex.im (sub_mul_meanSlope hd hc' s 1)
      simp only [Complex.im_ofReal_mul, Complex.sub_im] at this
      exact nonneg_of_mul_nonneg_right (by linarith [hle s hs]) (sub_pos.2 hs1)
  -- the long secant points left
  have hmid : Θ (0, 1) = -π := by
    have h := mem_Icc_of_sin_nonneg (f := fun t => Θ (0, t) + π) (by fun_prop)
      (fun t ht => by simpa [Real.sin_add_pi] using hbot t ht)
      ⟨by simp only [hstart]; linarith, by simp only [hstart]; linarith⟩
    have e := sub_mul_meanSlope hd hc' 0 1
    simp only [sub_zero, Complex.ofReal_one, one_mul] at e
    have hr := hre (0, 1)
    have hi := him (0, 1)
    rw [hF 0 1 le_rfl zero_le_one le_rfl, e, hcos, Complex.sub_re] at hr
    rw [hF 0 1 le_rfl zero_le_one le_rfl, e, hsin, Complex.sub_im, h1, sub_self, zero_eq_mul] at hi
    have hs := hi.resolve_left (Real.exp_ne_zero _)
    have hc : Real.cos (Θ (0, 1)) < 0 :=
      neg_of_mul_neg_right (by linarith : Real.exp (L (0, 1)).re * Real.cos (Θ (0, 1)) < 0)
        (Real.exp_pos _).le
    rcases h.1.eq_or_lt with h' | h'
    · linarith
    rcases h.2.eq_or_lt with h'' | h''
    · have : Θ (0, 1) = 0 := by linarith
      simp [this] at hc
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi h' h''
      rw [Real.sin_add_pi] at this
      linarith
  have hend : Θ (1, 1) = -(3 * π / 2) := by
    have h := mem_Icc_of_sin_nonneg (f := fun s => Θ (s, 1) + 2 * π) (by fun_prop)
      (fun s hs => by simpa [Real.sin_add_two_pi] using htop s hs)
      ⟨by simp only [hmid]; linarith, by simp only [hmid]; linarith⟩
    have hr := hre (1, 1)
    rw [hF 1 1 zero_le_one le_rfl le_rfl, meanSlope_self, h1re, hcos, zero_eq_mul] at hr
    have hc : Real.cos (Θ (1, 1) + 2 * π) = 0 := by
      rw [Real.cos_add_two_pi]; exact hr.resolve_left (Real.exp_ne_zero _)
    have := Real.injOn_cos h (⟨by linarith, by linarith⟩ : π / 2 ∈ Icc 0 π)
      (by rw [hc, Real.cos_pi_div_two])
    linarith
  refine ⟨fun t => Θ (t, t), by fun_prop, hstart, hend, fun t ht => ?_⟩
  have e := hLF (t, t)
  rw [hF t t ht.1 le_rfl ht.2, meanSlope_self] at e
  have hn' : (L (t, t)).im = Θ (t, t) + n * (2 * π) := by simp only [Θ]; ring
  rw [← e, Complex.norm_exp]
  conv_lhs => rw [← Complex.re_add_im (L (t, t)), Complex.exp_add, hn']
  push_cast
  rw [add_mul, Complex.exp_add,
    show (n : ℂ) * (2 * π) * I = n * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

namespace Skein.Slide

/-- An embedded arc of the plane from `p 0` down and back up to `p 1`, left of it at the same
height and never above, has a continuous angle of velocity from `-π/2` to `-3π/2`. -/
theorem exists_angle_of_topArc {p : ℝ → ℝ × ℝ} (hp : ContDiff ℝ 1 p)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv p t ≠ 0) (hinj : InjOn p (Icc 0 1))
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, (p t).2 ≤ (p 0).2) (h1 : (p 1).2 = (p 0).2)
    (hlt : (p 1).1 < (p 0).1) (h0x : (deriv p 0).1 = 0) (h0y : (deriv p 0).2 < 0)
    (h1x : (deriv p 1).1 = 0) (h1y : 0 < (deriv p 1).2) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = -(π / 2) ∧ θ 1 = -(3 * π / 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        deriv p t = (r * Real.cos (θ t), r * Real.sin (θ t)) := by
  let e : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hre : ∀ v, (e v).re = v.1 := fun v => by simp [e, Complex.equivRealProdCLM_symm_apply]
  have him : ∀ v, (e v).im = v.2 := fun v => by simp [e, Complex.equivRealProdCLM_symm_apply]
  have he : Function.Injective e := Complex.equivRealProdCLM.symm.injective
  obtain ⟨θ, hθ, hθ0, hθ1, hv⟩ := exists_angle_of_arc (c := e ∘ p) (c' := e ∘ deriv p)
    (fun t => e.hasFDerivAt.comp_hasDerivAt t (hp.differentiable one_ne_zero t).hasDerivAt)
    (e.continuous.comp (hp.continuous_deriv le_rfl))
    (fun t ht h => hne t ht (he (h.trans (map_zero e).symm)))
    (fun s hs t ht h => hinj hs ht (he h)) (by simpa [him] using hle) (by simpa [him] using h1)
    (by simpa [hre] using hlt) (by simpa [hre] using h0x) (by simpa [him] using h0y)
    (by simpa [hre] using h1x) (by simpa [him] using h1y)
  refine ⟨θ, hθ, hθ0, hθ1, fun t ht => ⟨‖e (deriv p t)‖,
    norm_pos_iff.2 fun h => hne t ht (he (h.trans (map_zero e).symm)), ?_⟩⟩
  have h := hv t ht
  refine Prod.ext ?_ ?_
  · rw [← hre]
    conv_lhs => rw [show e (deriv p t) = _ from h]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [← him]
    conv_lhs => rw [show e (deriv p t) = _ from h]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

end Skein.Slide

end Canon

end
