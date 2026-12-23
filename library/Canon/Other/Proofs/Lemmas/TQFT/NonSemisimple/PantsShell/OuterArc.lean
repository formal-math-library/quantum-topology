import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Lanes

/-!
# The outer arc of the net in the shell

The arc from the right to the large sphere falls in distance from the axis, keeps to the far side
of the diagonal lane and lies in the part of the shell that goes into the slice. It leaves the
right sphere along its lane and meets the large one along a circle through `±1`.

## Main results

* `Canon.PantsShell.rightOuter_mem_slice`, `Canon.PantsShell.outer_bounds`
* `Canon.PantsShell.hasDerivAt_rightOuter_zero`, `Canon.PantsShell.hasDerivAt_rightOuter_one`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

theorem outerHeight_zero : outerHeight 0 = 3 * √3 * (2 + √3) / 14 := by simp [outerHeight]

theorem outerHeight_one : outerHeight 1 = 24 * √3 / (95 - 32 * √3) := by
  simp [outerHeight, mul_div_assoc]

theorem outerHeight_one_mem : outerHeight 1 ∈ Ioo (105 / 100 : ℝ) (1051 / 1000) := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  rw [outerHeight_one]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem outerHeight_zero_mem : outerHeight 0 ∈ Ioo (1384 / 1000 : ℝ) (1386 / 1000) := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  rw [outerHeight_zero]
  constructor <;> nlinarith [sqrt_three_sq]

theorem outerHeight_eq (t : ℝ) :
    outerHeight t =
      outerHeight 0 + (outerHeight 1 - outerHeight 0) * (2 * Real.sin (Real.pi * t / 6)) := by
  rw [outerHeight_zero, outerHeight_one, outerHeight]

theorem outerHeight_bounds (t : ℝ) : outerHeight t ∈ Ioo (7 / 10 : ℝ) (206 / 100) := by
  obtain ⟨a, b⟩ := outerHeight_zero_mem
  obtain ⟨c, d⟩ := outerHeight_one_mem
  have h1 := Real.sin_le_one (Real.pi * t / 6)
  have h2 := Real.neg_one_le_sin (Real.pi * t / 6)
  rw [outerHeight_eq]
  constructor <;> nlinarith

theorem im_rightOuter (t : ℝ) : (rightOuter t).im = outerHeight t := by
  simp [rightOuter]

theorem im_rightOuter_pos (t : ℝ) : 0 < (rightOuter t).im := by
  rw [im_rightOuter]
  linarith [(outerHeight_bounds t).1]

theorem contDiff_outerHeight : ContDiff ℝ ∞ outerHeight := by
  unfold outerHeight
  fun_prop

theorem contDiff_bend_shell : ContDiff ℝ ∞ bend :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem radicand_pos (t : ℝ) : 0 < 25 / 9 - (outerHeight t - 4 / 3) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := outerHeight_bounds t
  nlinarith

theorem contDiff_rightOuter : ContDiff ℝ ∞ rightOuter := by
  have hH := contDiff_outerHeight
  have hb := contDiff_bend_shell
  have hr : ContDiff ℝ ∞ fun t ↦ √(25 / 9 - (outerHeight t - 4 / 3) ^ 2) :=
    (contDiff_const.sub ((hH.sub contDiff_const).pow 2)).sqrt fun t ↦ (radicand_pos t).ne'
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x ↦ (f x : ℂ) := fun hf ↦
    Complex.ofRealCLM.contDiff.comp hf
  exact (hc (((contDiff_const.sub hb).mul (contDiff_const.mul hH)).add (hb.mul hr.neg))).add
    ((hc hH).mul contDiff_const)

/-- The height falls from the right sphere to the large one. -/
theorem strictAntiOn_outerHeight : StrictAntiOn outerHeight (Icc 0 1) := fun x hx y hy hxy ↦ by
  have hp := Real.pi_pos
  have h := Real.strictMonoOn_sin (a := Real.pi * x / 6) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    (b := Real.pi * y / 6) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ (by nlinarith)
  rw [outerHeight_eq x, outerHeight_eq y]
  nlinarith [outerHeight_zero_mem.1, outerHeight_one_mem.2]

theorem outerHeight_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outerHeight t ∈ Icc (outerHeight 1) (outerHeight 0) :=
  ⟨strictAntiOn_outerHeight.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2,
    strictAntiOn_outerHeight.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1⟩

/-- The abscissa lies between the circle and the lane. -/
theorem re_rightOuter_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -(rightOuter t).re ∈ Icc (√(25 / 9 - (outerHeight t - 4 / 3) ^ 2))
      (13 * √3 / 9 * outerHeight t) ∧
    8 / 5 ≤ √(25 / 9 - (outerHeight t - 4 / 3) ^ 2) := by
  obtain ⟨a, b⟩ := outerHeight_mem ht
  have := outerHeight_zero_mem.2
  have := outerHeight_one_mem.1
  have h3 := sqrt_three_mem.1
  set R := √(25 / 9 - (outerHeight t - 4 / 3) ^ 2) with hR
  have hR2 : R ^ 2 = 25 / 9 - (outerHeight t - 4 / 3) ^ 2 := Real.sq_sqrt (radicand_pos t).le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : 8 / 5 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
  have hRL : R ≤ 13 * √3 / 9 * outerHeight t := by nlinarith
  have hb : bend t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have e : -(rightOuter t).re = (1 - bend t) * (13 * √3 / 9 * outerHeight t) + bend t * R := by
    simp [rightOuter, ← hR]
    ring
  rw [e]
  refine ⟨⟨?_, ?_⟩, hR1⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 hRL),
      mul_nonneg hb.1 (sub_nonneg.2 hRL)]

/-- The outer arc lies beyond the diagonal lane and outside the middle sphere. -/
theorem outer_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rightOuter t).im < -(rightOuter t).re ∧ 1 < normSq (rightOuter t) := by
  obtain ⟨⟨h1, -⟩, h2⟩ := re_rightOuter_mem ht
  have h3 := (outerHeight_mem ht).2
  have := outerHeight_zero_mem.2
  have := (outerHeight_bounds t).1
  refine ⟨by rw [im_rightOuter]; linarith, ?_⟩
  rw [normSq_apply, im_rightOuter]
  nlinarith

/-- The arc lies in the slice apart from its ends. -/
theorem rightOuter_mem_slice {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ofShellSlice (rightOuter t) ∈ RoundPants.slice := by
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := re_rightOuter_mem htI
  obtain ⟨-, hn⟩ := outer_bounds htI
  have hlo : outerHeight 1 < outerHeight t :=
    strictAntiOn_outerHeight htI (right_mem_Icc.2 zero_le_one) ht.2
  have hhi : outerHeight t < outerHeight 0 :=
    strictAntiOn_outerHeight (left_mem_Icc.2 zero_le_one) htI ht.1
  have hs := sqrt_three_sq
  obtain ⟨s1, s2⟩ := sqrt_three_mem
  obtain ⟨a1, a2⟩ := outerHeight_one_mem
  have hA := outerHeight_one
  have hc := outerHeight_zero
  set H := outerHeight t
  set A := outerHeight 1
  set R := √(25 / 9 - (H - 4 / 3) ^ 2) with hR
  have hR2 : R ^ 2 = 25 / 9 - (H - 4 / 3) ^ 2 := Real.sq_sqrt (radicand_pos t).le
  set X := -(rightOuter t).re with hX
  have hre : (rightOuter t).re = -X := by rw [hX, neg_neg]
  refine ofShellSlice_mem_slice (im_rightOuter_pos t) ⟨?_, ?_⟩ ?_
  · linarith [sqrt_three_mem.1]
  · rw [normSq_apply, im_rightOuter, hre]
    have hL : -X * -X ≤ (13 * √3 / 9 * H) * (13 * √3 / 9 * H) := by nlinarith
    have hk : (13 * √3 / 9 * H) * (13 * √3 / 9 * H) + H * H = 196 / 27 * H ^ 2 := by
      linear_combination (169 / 81 * H ^ 2) * hs
    have hk' : 196 / 27 * outerHeight 0 ^ 2 = 7 + 4 * √3 := by
      rw [hc]
      linear_combination (√3 ^ 2 + 4 * √3 + 7) / 3 * hs
    nlinarith
  · -- on the circle the condition is positive above the end, and it grows beyond the circle
    have hq : A ^ 2 * (23812 / 9) - 2048 * A - 768 = 0 := by
      have hd : (95 - 32 * √3 : ℝ) ≠ 0 := by linarith
      have hAD : A * (95 - 32 * √3) = 24 * √3 := by rw [hA, div_mul_cancel₀ _ hd]
      refine (mul_eq_zero.1 (?_ : _ * (95 - 32 * √3 : ℝ) ^ 2 = 0)).resolve_right
        (pow_ne_zero 2 hd)
      linear_combination (23812 / 9 * (A * (95 - 32 * √3) + 24 * √3) -
        2048 * (95 - 32 * √3)) * hAD + 2310400 * hs
    have hR3 : R < (26 + 104 / 3 * H) / 38 := by
      refine (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by nlinarith) two_ne_zero).1 ?_
      rw [hR2]
      nlinarith [mul_pos (sub_pos.2 hlo)
        (show 0 < 23812 / 9 * (H + A) - 2048 by nlinarith), hq]
    rw [normSq_apply, im_rightOuter, hre]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 13 * (X + R) - 38 by linarith)]

theorem hasDerivAt_bend_of_flat {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : HasDerivAt bend 0 t := by
  have h0 : deriv Real.smoothTransition (2 * t - 1 / 2) = 0 :=
    deriv_smoothTransition_eq_zero (h.imp (fun h ↦ by linarith) fun h ↦ by linarith)
  have := (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero
    (2 * t - 1 / 2)).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul 2).sub_const (1 / 2))
  rw [h0] at this
  exact this.congr_deriv (zero_mul _)

theorem bend_of_le {t : ℝ} (h : t ≤ 1 / 4) : bend t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bend_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : bend t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rightOuter_zero :
    rightOuter 0 = (-(13 * √3 / 9) + I) * (outerHeight 0 : ℂ) := by
  apply Complex.ext <;> simp [rightOuter, bend_of_le]

theorem sqrt_radicand_one :
    √(25 / 9 - (outerHeight 1 - 4 / 3) ^ 2) = 65 / (95 - 32 * √3) := by
  have := sqrt_three_mem.2
  have hd : (0 : ℝ) < 95 - 32 * √3 := by linarith
  rw [Real.sqrt_eq_iff_eq_sq (radicand_pos 1).le (div_nonneg (by norm_num) hd.le),
    outerHeight_one, div_sub' hd.ne', div_pow, div_pow, sub_eq_iff_eq_add, ← add_div,
    eq_div_iff (pow_ne_zero 2 hd.ne')]
  linear_combination -1600 * sqrt_three_sq

theorem rightOuter_one :
    rightOuter 1 = (-65 + 24 * √3 * I) / (95 - 32 * √3 : ℝ) := by
  rw [rightOuter, bend_of_ge (by norm_num), sqrt_radicand_one, outerHeight_one]
  push_cast
  ring

theorem exists_hasDerivAt_outerHeight {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ h < 0, HasDerivAt outerHeight h t := by
  have hp := Real.pi_pos
  have hcos : 0 < Real.cos (Real.pi * t / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨_, ?_, ((((((hasDerivAt_id' t).const_mul Real.pi).div_const 6).sin.const_mul 2).const_mul
    (outerHeight 1 - outerHeight 0)).const_add (outerHeight 0)).congr_of_eventuallyEq
    (.of_forall fun s ↦ outerHeight_eq s)⟩
  refine mul_neg_of_neg_of_pos ?_ (by positivity)
  linarith [outerHeight_one_mem.2, outerHeight_zero_mem.1]

theorem deriv_rightOuter_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv rightOuter t ≠ 0 := by
  obtain ⟨h, hneg, hd⟩ := exists_hasDerivAt_outerHeight ht
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (contDiff_rightOuter.differentiable (by simp) t).hasDerivAt
  intro e
  rw [e, show Complex.imCLM ∘ rightOuter = outerHeight from funext im_rightOuter] at this
  exact hneg.ne (hd.unique (by simpa using this))

/-- The arc leaves the right sphere along its lane, that is along the radius. -/
theorem hasDerivAt_rightOuter_zero :
    ∃ s : ℝ, s < 0 ∧ HasDerivAt rightOuter ((s : ℂ) * rightOuter 0) 0 := by
  obtain ⟨h, hneg, hd⟩ := exists_hasDerivAt_outerHeight (left_mem_Icc.2 (zero_le_one' ℝ))
  have hH := outerHeight_zero_mem.1
  refine ⟨h / outerHeight 0, div_neg_of_neg_of_pos hneg (by linarith), ?_⟩
  have hb := hasDerivAt_bend_of_flat (t := 0) (.inl (by norm_num))
  have hr := ((((hd.sub_const (4 / 3)).pow 2).const_sub (25 / 9)).sqrt (radicand_pos 0).ne').neg
  refine ((((hb.const_sub 1).mul (hd.const_mul (-(13 * √3 / 9)))).add (hb.mul hr)).ofReal_comp.add
    (hd.ofReal_comp.mul_const I)).congr_deriv ?_
  rw [rightOuter_zero, bend_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have : (outerHeight 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  push_cast
  field_simp
  ring

/-- The arc meets the large sphere along the circle. -/
theorem hasDerivAt_rightOuter_one :
    ∃ h : ℝ, h < 0 ∧ HasDerivAt rightOuter ((h : ℂ) * ((40 * √3 - 76) / 39 + I)) 1 := by
  obtain ⟨h, hneg, hd⟩ := exists_hasDerivAt_outerHeight (right_mem_Icc.2 (zero_le_one' ℝ))
  refine ⟨h, hneg, ?_⟩
  have hb := hasDerivAt_bend_of_flat (t := 1) (.inr (by norm_num))
  have hr := ((((hd.sub_const (4 / 3)).pow 2).const_sub (25 / 9)).sqrt (radicand_pos 1).ne').neg
  refine ((((hb.const_sub 1).mul (hd.const_mul (-(13 * √3 / 9)))).add (hb.mul hr)).ofReal_comp.add
    (hd.ofReal_comp.mul_const I)).congr_deriv ?_
  have := sqrt_three_mem.2
  simp only [Pi.pow_apply, Pi.neg_apply]
  have key : outerHeight 1 - 4 / 3 =
      (40 * √3 - 76) / 39 * √(25 / 9 - (outerHeight 1 - 4 / 3) ^ 2) := by
    have hd'' : (95 - 32 * √3 : ℝ) ≠ 0 := by linarith
    rw [sqrt_radicand_one, outerHeight_one, mul_div_assoc', eq_div_iff hd'', sub_mul,
      div_mul_cancel₀ _ hd'']
    ring
  have hR : (√(25 / 9 - (outerHeight 1 - 4 / 3) ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (radicand_pos 1)).ne'
  set R := √(25 / 9 - (outerHeight 1 - 4 / 3) ^ 2)
  rw [bend_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1), key]
  push_cast
  field_simp
  ring

end Canon.PantsShell

end
