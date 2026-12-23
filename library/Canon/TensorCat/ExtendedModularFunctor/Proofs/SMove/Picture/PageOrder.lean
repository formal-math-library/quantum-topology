/-
The order of the slopes of the directions in the page.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ExactZone
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabPlane

/-!
# The order of the slopes

The slope of a direction in the page grows with every turn away from the pole `Y = Z > 0` which
does not pass it.  Near the centre this orders the directions of the plane of the axes below the
axis by their coordinates, and on the axes it puts them in fixed windows.

## Main results

* `BordismPresentation.ModularFunctor.pageSlope_lt_pageSlope`.
* `BordismPresentation.ModularFunctor.pageSlope_lt_of_below`, `pageSlope_lt_of_behind`,
  `pageSlope_lt_of_above`.
* `BordismPresentation.ModularFunctor.pageSlope_radius`, `pageSlope_axis_below`,
  `pageSlope_axis_above`.
-/

open Set RibbonGraphB
open scoped Real

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- **Turning away from the pole raises the slope.** -/
theorem pageSlope_lt_pageSlope {Y₁ Z₁ Y₂ Z₂ : ℝ} (hc : 0 < Y₂ * Z₁ - Z₂ * Y₁)
    (h : Z₁ ≤ 0 ∧ (Z₂ ≤ 0 ∨ Y₂ ≤ 0) ∨ Y₁ < Z₁ ∧ Y₂ < Z₂) :
    pageSlope Y₁ Z₁ < pageSlope Y₂ Z₂ := by
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, Y₁ + s * (Y₂ - Y₁) < 0 ∨ Z₁ + s * (Z₂ - Z₁) < 0 ∨
      Y₁ + s * (Y₂ - Y₁) ≠ Z₁ + s * (Z₂ - Z₁) := by
    intro s hs
    by_contra hn
    push Not at hn
    obtain ⟨hp, hp', he⟩ := hn
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [zero_mul, add_zero] at hp hp' he
      rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [le_antisymm h1 hp', he, le_antisymm h1 hp'] at hc
        linarith
      · linarith
    have key : s * (Y₂ * Z₁ - Z₂ * Y₁) = (Y₁ + s * (Y₂ - Y₁)) * (Z₁ - Y₁) := by
      linear_combination Y₁ * he
    have hpos : 0 < (Y₁ + s * (Y₂ - Y₁)) * (Z₁ - Y₁) := key ▸ mul_pos hs0 hc
    have hY : 0 < Y₁ + s * (Y₂ - Y₁) :=
      hp.lt_of_ne fun e => by rw [← e, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hZY : Y₁ < Z₁ := sub_pos.1 (pos_of_mul_pos_right hpos hY.le)
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · nlinarith [hs.2]
    · nlinarith [hs.2]
    · have := mul_pos hs0 (sub_pos.2 h2)
      nlinarith [hs.2]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), HasDerivAt
      (fun r => pageSlope (Y₁ + r * (Y₂ - Y₁)) (Z₁ + r * (Z₂ - Z₁)))
      (k * (Y₂ * Z₁ - Z₂ * Y₁)) s := by
    intro s hs
    have hY : HasDerivAt (fun r => Y₁ + r * (Y₂ - Y₁)) (Y₂ - Y₁) s := by
      simpa using ((hasDerivAt_id s).mul_const (Y₂ - Y₁)).const_add Y₁
    have hZ : HasDerivAt (fun r => Z₁ + r * (Z₂ - Z₁)) (Z₂ - Z₁) s := by
      simpa using ((hasDerivAt_id s).mul_const (Z₂ - Z₁)).const_add Z₁
    obtain ⟨k, hk, hk'⟩ := hasDerivAt_pageSlope hY hZ (hoff s hs)
    exact ⟨k, hk, hk'.congr_deriv (by ring)⟩
  have hm : StrictMonoOn (fun r => pageSlope (Y₁ + r * (Y₂ - Y₁)) (Z₁ + r * (Z₂ - Z₁)))
      (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨k, -, hk⟩ := hd s hs
      exact hk.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      obtain ⟨k, hk, hk'⟩ := hd s (Ioo_subset_Icc_self hs)
      rw [hk'.deriv]
      exact mul_pos hk hc
  simpa using hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

theorem strictMono_axisFactor : StrictMono axisFactor :=
  strictMono_of_deriv_pos fun a => by
    have h : HasDerivAt axisFactor (axisFactor a * (1 / √(1 + a ^ 2))) a :=
      hasDerivAt_axisFactor (hasDerivAt_id a)
    rw [h.deriv]
    have := axisFactor_pos a
    positivity

theorem axisFactor_zero : axisFactor 0 = 1 := by
  simp [axisFactor]

theorem axisAngle_zero : axisAngle 0 = 0 := by
  simp [axisAngle, bandHeight]

theorem sin_axisAngle_neg {e : ℝ} (he : e < 0) (hπ : -π < axisAngle e) :
    Real.sin (axisAngle e) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (axisAngle_zero ▸ strictMono_axisAngle he) hπ

theorem axisZ_neg_of_neg {a e : ℝ} (he : e < 0) (hπ : -π < axisAngle e) : axisZ (a, e) < 0 :=
  mul_neg_of_pos_of_neg (axisFactor_pos a) (sin_axisAngle_neg he hπ)

theorem axisZ_pos_of_pos {a e : ℝ} (he : 0 < e) (hπ : axisAngle e < π) : 0 < axisZ (a, e) :=
  mul_pos (axisFactor_pos a)
    (Real.sin_pos_of_pos_of_lt_pi (axisAngle_zero ▸ strictMono_axisAngle he) hπ)

/-- **Below the axis in front the slope grows away from the equator.** -/
theorem pageSlope_lt_of_below {a₁ e₁ a₂ e₂ : ℝ} (h2 : 0 ≤ a₂) (ha : a₂ < a₁) (he : e₂ < e₁)
    (h1 : e₁ ≤ 0) (hθ : -(π / 2) < axisAngle e₂) :
    pageSlope (axisY (a₁, e₁)) (axisZ (a₁, e₁)) <
      pageSlope (axisY (a₂, e₂)) (axisZ (a₂, e₂)) := by
  have hθ12 := strictMono_axisAngle he
  have hθ1 : axisAngle e₁ ≤ 0 := axisAngle_zero ▸ strictMono_axisAngle.monotone h1
  have hs2 : Real.sin (axisAngle e₂) < 0 :=
    sin_axisAngle_neg (lt_of_lt_of_le he h1) (by linarith [Real.pi_pos])
  have hq : axisFactor a₂ < axisFactor a₁ := strictMono_axisFactor ha
  have hq2 : 1 ≤ axisFactor a₂ := axisFactor_zero ▸ strictMono_axisFactor.monotone h2
  have hs1 : Real.sin (axisAngle e₁) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ1 (by linarith [Real.pi_pos])
  set q₁ := axisFactor a₁
  set q₂ := axisFactor a₂
  set θ₁ := axisAngle e₁
  set θ₂ := axisAngle e₂
  refine lt_trans (pageSlope_lt_pageSlope (Y₂ := axisY (a₁, e₂)) (Z₂ := axisZ (a₁, e₂)) ?_
    (Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos (axisFactor_pos _).le hs1,
      Or.inl (mul_nonpos_of_nonneg_of_nonpos (axisFactor_pos _).le hs2.le)⟩))
    (pageSlope_lt_pageSlope ?_
      (Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos (axisFactor_pos _).le hs2.le,
        Or.inl (mul_nonpos_of_nonneg_of_nonpos (axisFactor_pos _).le hs2.le)⟩))
  · have e : axisY (a₁, e₂) * axisZ (a₁, e₁) - axisZ (a₁, e₂) * axisY (a₁, e₁) =
        q₁ * (q₁ * Real.sin (θ₁ - θ₂) - (Real.sin θ₁ - Real.sin θ₂)) := by
      simp only [axisY, axisZ, q₁, θ₁, θ₂, Real.sin_sub]
      ring
    rw [e]
    refine mul_pos (axisFactor_pos _) ?_
    have hsum : Real.sin θ₁ - Real.sin θ₂ =
        2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ + θ₂) / 2) := Real.sin_sub_sin _ _
    rw [hsum, show Real.sin (θ₁ - θ₂) = 2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) by
      rw [← Real.sin_two_mul]; ring_nf]
    have hd : 0 < Real.sin ((θ₁ - θ₂) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hcd : 0 < Real.cos ((θ₁ - θ₂) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcm : Real.cos ((θ₁ + θ₂) / 2) ≤ Real.cos ((θ₁ - θ₂) / 2) := by
      rw [← Real.cos_neg ((θ₁ + θ₂) / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    nlinarith [mul_pos hd hcd, mul_le_mul_of_nonneg_left hcm hd.le]
  · simp only [axisY, axisZ]
    nlinarith [mul_pos (sub_pos.2 hq) (neg_pos.2 hs2)]

/-- Below the axis and in front the slope is negative. -/
theorem pageSlope_neg {Y Z : ℝ} (h : Z < Y) (hZ : Z < 0) : pageSlope Y Z < 0 :=
  div_neg_of_neg_of_pos (by linarith) (pageSlope_den_pos (Or.inr (Or.inl hZ)))

/-- **Above the axis the slope is larger than below it.** -/
theorem pageSlope_lt_of_above {Y₁ Z₁ Y₂ Z₂ : ℝ} (hZ₁ : Z₁ < 0) (hZ₂ : 0 < Z₂) (h : Y₂ < Z₂) :
    pageSlope Y₁ Z₁ < pageSlope Y₂ Z₂ :=
  lt_trans (pageSlope_lt_pageSlope (Y₂ := -1) (Z₂ := 0) (by linarith)
      (Or.inl ⟨hZ₁.le, Or.inl le_rfl⟩))
    (pageSlope_lt_pageSlope (by linarith) (Or.inr ⟨by norm_num, h⟩))

/-- **Near the centre the slope grows towards the back.** -/
theorem pageSlope_lt_of_behind {a e a' e' : ℝ} (h : a ^ 2 + e ^ 2 ≤ (33 / 256) ^ 2) (ha : 0 ≤ a)
    (he : e < 0) (ha' : a' < 0) (ha1 : -(9 / 64) ≤ a') (he' : e' ≤ 0)
    (hr : |e'| ≤ 7 / 4 * |a'|) :
    pageSlope (axisY (a, e)) (axisZ (a, e)) <
      pageSlope (axisY (a', e')) (axisZ (a', e')) := by
  have hL : ∀ x, |axisAngle x| ≤ 253 / 100 * |x| := fun x => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h := sq_solidAngle_le (0, 0, x)
    simp only [solidAngle] at h
    rw [mul_pow, sq_abs, axisAngle]
    nlinarith [sq_nonneg x]
  have heb : |e| ≤ 33 / 256 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by norm_num)
  have hθ : axisAngle e < 0 := axisAngle_zero ▸ strictMono_axisAngle he
  have hθ1 : -(33 / 100) ≤ axisAngle e := by
    have := hL e
    linarith [neg_abs_le (axisAngle e)]
  have hq : 1 ≤ axisFactor a := axisFactor_zero ▸ strictMono_axisFactor.monotone ha
  set θ := axisAngle e
  have hsin : Real.sin θ ≤ θ * (98 / 100) := by
    have h1 := Real.sin_ge_sub_cube (x := -θ) (by linarith)
    have h2 : (-θ) ^ 2 ≤ (33 / 100) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Real.sin_neg] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ -θ by linarith)]
  have hY : axisY (a, e) ≥ -(17 / 100) * (-axisZ (a, e)) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hsq : θ ^ 2 ≤ 33 / 100 * -θ := by nlinarith
    simp only [axisY, axisZ]
    nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ axisFactor a by linarith),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ axisFactor a by linarith),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ axisFactor a by linarith),
      mul_nonneg (show 0 ≤ axisFactor a by linarith) (neg_nonneg.2 hθ.le)]
  have hZ : axisZ (a, e) < 0 := axisZ_neg_of_neg he (by linarith [Real.pi_gt_three])
  have hθ' : axisAngle e' ≤ 0 := axisAngle_zero ▸ strictMono_axisAngle.monotone he'
  have hθ'1 : -axisAngle e' ≤ 443 / 100 * (-a') := by
    have := hL e'
    rw [abs_of_nonpos hθ'] at this
    rw [abs_of_neg ha'] at hr
    linarith
  have hq' : axisFactor a' ≤ 1 := axisFactor_zero ▸ strictMono_axisFactor.monotone ha'.le
  have hq'0 := axisFactor_pos a'
  have hY' : axisY (a', e') ≤ 92 / 100 * a' := by
    have h1 : axisFactor a' - 1 ≤ 92 / 100 * a' := by
      have hs : √(1 + a' ^ 2) ≤ 1 + a' ^ 2 / 2 :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a' * a')]⟩
      rw [axisFactor]
      nlinarith
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one (axisAngle e')) hq'0.le
    simp only [axisY]
    linarith
  have hZ'0 : axisZ (a', e') ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq'0.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ' (by linarith [Real.pi_gt_three]))
  have hZ' : -axisZ (a', e') ≤ 443 / 100 * (-a') := by
    have h1 : -Real.sin (axisAngle e') ≤ -axisAngle e' := by
      have := Real.sin_le (x := -axisAngle e') (by linarith)
      rwa [Real.sin_neg] at this
    have h2 : 0 ≤ -Real.sin (axisAngle e') := by
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ' (by linarith [Real.pi_gt_three])]
    simp only [axisZ]
    nlinarith
  refine pageSlope_lt_pageSlope ?_ (Or.inl ⟨hZ.le, Or.inl hZ'0⟩)
  set Y := axisY (a, e)
  set Z := axisZ (a, e)
  set Y' := axisY (a', e')
  set Z' := axisZ (a', e')
  nlinarith [mul_le_mul_of_nonpos_right hY' hZ.le, mul_le_mul_of_nonneg_left hY
    (neg_nonneg.2 hZ'0), mul_le_mul_of_nonneg_right hZ' (neg_nonneg.2 hZ.le),
    mul_pos (neg_pos.2 ha') (neg_pos.2 hZ)]

/-- On the equator's radius the slope is `-(√2 + 1)`. -/
theorem pageSlope_radius {a : ℝ} (ha : 0 < a) :
    pageSlope (axisY (a, 0)) (axisZ (a, 0)) < -1 := by
  have hq : 1 < axisFactor a := axisFactor_zero ▸ strictMono_axisFactor ha
  have hY : axisY (a, 0) = axisFactor a - 1 := by simp [axisY, axisAngle_zero]
  have hZ : axisZ (a, 0) = 0 := by simp [axisZ, axisAngle_zero]
  rw [hY, hZ, pageSlope]
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have h1 := Real.one_lt_sqrt_two
  rw [show (axisFactor a - 1) ^ 2 + (0 : ℝ) ^ 2 = (axisFactor a - 1) ^ 2 by ring,
    Real.sqrt_sq (by linarith), div_lt_iff₀ (by nlinarith)]
  nlinarith

theorem axisY_zero_fst (e : ℝ) : axisY (0, e) = Real.cos (axisAngle e) - 1 := by
  simp [axisY, axisFactor_zero]

theorem axisZ_zero_fst (e : ℝ) : axisZ (0, e) = Real.sin (axisAngle e) := by
  simp [axisZ, axisFactor_zero]

/-- On the axis below, up to a quarter turn, the slope is in `(-1, 0)`. -/
theorem pageSlope_axis_below {e : ℝ} (he : e < 0) (hθ : -(π / 2) < axisAngle e) :
    pageSlope (axisY (0, e)) (axisZ (0, e)) ∈ Ioo (-1 : ℝ) 0 := by
  rw [axisY_zero_fst, axisZ_zero_fst]
  have hs := sin_axisAngle_neg he (by linarith [Real.pi_pos])
  have hθ0 : axisAngle e < 0 := axisAngle_zero ▸ strictMono_axisAngle he
  have hc := Real.cos_pos_of_mem_Ioo (x := axisAngle e) ⟨hθ, by linarith [Real.pi_pos]⟩
  set c := Real.cos (axisAngle e)
  set s := Real.sin (axisAngle e)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc1 : c < 1 := by nlinarith
  refine ⟨?_, pageSlope_neg (by nlinarith) hs⟩
  have hD := pageSlope_den_pos (Y := c - 1) (Z := s) (Or.inr (Or.inl hs))
  have hn := Real.sqrt_nonneg ((c - 1) ^ 2 + s ^ 2)
  rw [pageSlope, lt_div_iff₀ hD]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) hn]

/-- On the axis above, up to a quarter turn, the slope is above `1`. -/
theorem pageSlope_axis_above {e : ℝ} (he : 0 < e) (hθ : axisAngle e < π / 2) :
    1 < pageSlope (axisY (0, e)) (axisZ (0, e)) := by
  rw [axisY_zero_fst, axisZ_zero_fst]
  have hθ0 : 0 < axisAngle e := axisAngle_zero ▸ strictMono_axisAngle he
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := axisAngle e) ⟨by linarith [Real.pi_pos], hθ⟩
  set c := Real.cos (axisAngle e)
  set s := Real.sin (axisAngle e)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc1 : c < 1 := by nlinarith
  have hD := pageSlope_den_pos (Y := c - 1) (Z := s) (Or.inl (by linarith))
  rw [pageSlope, lt_div_iff₀ hD, one_mul]
  have : √2 * √((c - 1) ^ 2 + s ^ 2) < 2 * s := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

end BordismPresentation.ModularFunctor

end
