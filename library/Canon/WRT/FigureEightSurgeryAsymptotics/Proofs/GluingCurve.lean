import Canon.Lemmas.StateIntegral.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SurgeryShapes
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The closed form of the Chern–Simons integral on the gluing curve

On the gluing curve of the two tetrahedra of the figure-eight knot complement, with parameter `v`
and logarithm `u` of the holonomy of the meridian, `R (z) + R (w) + π²/6 - πi u / 2` is the
primitive of `U dW - W dU`, where `U = u / 2` and `W = πi - v` are the half logarithms of the
holonomies of the meridian and the longitude.  It is `i` times the volume at the complete
structure, and `i` times the potential at a point of the filling equation `p u + 2 v = 2πi`.

## Main definitions

* `WRT.FigureEightAsymptotics.gluingValue`: the primitive.

## Main results

* `WRT.FigureEightAsymptotics.hasDerivAt_gluingValue`: its derivative.
* `WRT.FigureEightAsymptotics.sub_sub_mem_of_local`: the integral of the form along a path, for a
  function known up to periods near each parameter.
* `WRT.FigureEightAsymptotics.gluingValue_zero`: the complete structure.
* `WRT.FigureEightAsymptotics.I_mul_potential`: the filling.
-/

noncomputable section

open Complex RogersSheets
open VolumeConjecture.Expansion (dilog_one_sub_inv hasDerivAt_principal conj_principal)
open Canon.UpperHalfSpace3.FigureEight.Surgery
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The primitive on the gluing curve. -/
def gluingValue (v : ℂ) : ℂ :=
  principal (shape v) + principal (shape (-v)) + (π : ℂ) ^ 2 / 6 - π * I / 2 * meridian v

variable {v : ℂ}

/-- The shape lies off both cuts. -/
theorem shape_mem_slitPlane (hv : v ∈ strip) :
    shape v ∈ slitPlane ∧ 1 - shape v ∈ slitPlane :=
  ⟨mem_slitPlane_iff.2 (.inr (shape_im_pos hv).ne'),
    mem_slitPlane_iff.2 (.inr (by simpa using (shape_im_pos hv).ne'))⟩

/-- The principal logarithms of a shape and of its complement add up to the parameter. -/
theorem log_shape_add_log (hv : v ∈ strip) : log (shape v) + log (1 - shape v) = v := by
  obtain ⟨h1, h2⟩ := shape_mem_slitPlane hv
  have he : exp (log (shape v) + log (1 - shape v)) = exp v := by
    rw [exp_add, exp_log (slitPlane_ne_zero h1), exp_log (slitPlane_ne_zero h2)]
    linear_combination -shape_mul_sub_one v
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have him := congrArg im hn
  simp [log_im] at him
  have hp : 0 < (shape v).arg := lt_of_le_of_ne (arg_nonneg_iff.2 (shape_im_pos hv).le)
    fun h => (shape_im_pos hv).ne' (arg_eq_zero_iff.1 h.symm).2
  have hq : (1 - shape v).arg < 0 := arg_neg_iff.2 (by simpa using shape_im_pos hv)
  have hv1 := abs_lt.1 hv.1
  have ha := arg_le_pi (shape v)
  have hb := neg_pi_lt_arg (1 - shape v)
  have hlo : -1 < n := by
    by_contra h
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (not_lt.1 h)
    nlinarith [Real.pi_pos]
  have hhi : n < 1 := by
    by_contra h
    have : (1 : ℝ) ≤ n := by exact_mod_cast (not_lt.1 h)
    nlinarith [Real.pi_pos]
  rw [show n = 0 by omega] at hn
  simpa using hn

/-- The derivative of the primitive. -/
theorem hasDerivAt_gluingValue (hv : v ∈ strip) :
    HasDerivAt gluingValue (((v - π * I) * deriv meridian v - meridian v) / 2) v := by
  have hv' := neg_mem_strip hv
  obtain ⟨hz, hz'⟩ := shape_mem_slitPlane hv
  obtain ⟨hw, hw'⟩ := shape_mem_slitPlane hv'
  have ez := (differentiableAt_shape hv).hasDerivAt
  have ew : HasDerivAt (fun s => shape (-s)) (deriv shape (-v) * -1) v :=
    (differentiableAt_shape hv').hasDerivAt.comp v (hasDerivAt_neg v)
  -- the defining equation of a shape, differentiated
  have key : ∀ {s : ℂ}, s ∈ strip → deriv shape s * (1 - 2 * shape s) = exp s := fun {s} hs => by
    have d := (differentiableAt_shape hs).hasDerivAt
    have h := (d.mul (d.sub_const 1)).unique
      (((hasDerivAt_exp s).neg).congr_of_eventuallyEq
        (.of_forall fun x => shape_mul_sub_one x))
    linear_combination -h
  have em : HasDerivAt meridian
      (-deriv shape (-v) / shape (-v) + -deriv shape v / (1 - shape v)) v := by
    have hm : ∀ᶠ s in nhds v, meridian s = log (shape (-s)) + log (1 - shape s) :=
      (isOpen_strip.mem_nhds hv |> Filter.eventually_of_mem) fun s hs => meridian_eq hs
    refine (((ew.clog hw).add ((ez.const_sub 1).clog hz')).congr_of_eventuallyEq hm).congr_deriv ?_
    ring
  have h := (((hasDerivAt_principal hz hz').comp v ez).add
    ((hasDerivAt_principal hw hw').comp v ew)).add_const ((π : ℂ) ^ 2 / 6) |>.sub
    (em.const_mul (π * I / 2))
  refine h.congr_deriv ?_
  rw [em.deriv, meridian_eq hv]
  have l1 : log (1 - shape v) = v - log (shape v) := by linear_combination log_shape_add_log hv
  have l2 : log (1 - shape (-v)) = -v - log (shape (-v)) := by
    linear_combination log_shape_add_log hv'
  have k1 := key hv
  have k2 := key hv'
  have p1 := shape_mul_sub_one v
  have p2 := shape_mul_sub_one (-v)
  have n1 := slitPlane_ne_zero hz
  have n2 := slitPlane_ne_zero hz'
  have n3 := slitPlane_ne_zero hw
  have n4 := slitPlane_ne_zero hw'
  rw [l1, l2]
  have r1 : deriv shape v / shape v = 1 + deriv shape v / (1 - shape v) := by
    field_simp
    linear_combination k1 + p1
  have r2 : deriv shape (-v) / (1 - shape (-v)) = deriv shape (-v) / shape (-v) - 1 := by
    field_simp
    linear_combination -k2 - p2
  linear_combination (-(v - log (shape v)) / 2) * r1 + (log (shape (-v)) / 2) * r2

/-- Along a path in the strip, a function that near each parameter differs by periods from one
whose derivative is `U dW - W dU` grows by the increment of the primitive, up to periods. -/
theorem sub_sub_mem_of_local {Λ : AddSubgroup ℂ} {γ γ' I₀ : ℝ → ℂ}
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ strip)
    (hγ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hJ : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∃ J : ℝ → ℂ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |s - s₀| < δ → I₀ s - J s ∈ Λ ∧ HasDerivAt J (meridian (γ s) / 2 * -γ' s -
        (π * I - γ s) * (deriv meridian (γ s) * γ' s / 2)) s) :
    I₀ 1 - I₀ 0 - (gluingValue (γ 1) - gluingValue (γ 0)) ∈ Λ := by
  set f : ℝ → ℂ ⧸ Λ := fun s => ((I₀ s - gluingValue (γ s) : ℂ) : ℂ ⧸ Λ)
  have hloc : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s in nhdsWithin s₀ (Set.Icc 0 1), f s = f s₀ := by
    intro s₀ hs₀
    obtain ⟨δ, hδ, J, hJ⟩ := hJ s₀ hs₀
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ)] with s hs hd
    rw [Real.ball_eq_Ioo, Set.mem_Ioo] at hd
    set S := Set.Icc (min s s₀) (max s s₀)
    have hS : S ⊆ Set.Icc (0 : ℝ) 1 ∩ {x | |x - s₀| < δ} := fun x hx => by
      refine ⟨⟨le_trans (le_min hs.1 hs₀.1) hx.1, hx.2.trans (max_le hs.2 hs₀.2)⟩,
        show |x - s₀| < δ from abs_lt.2 ?_⟩
      constructor
      · linarith [hx.1, lt_min (show s₀ - δ < s by linarith) (show s₀ - δ < s₀ by linarith)]
      · linarith [hx.2, max_lt (show s < s₀ + δ by linarith) (show s₀ < s₀ + δ by linarith)]
    have hd0 : ∀ x ∈ S, HasDerivWithinAt (fun y => J y - gluingValue (γ y)) 0 S x := fun x hx =>
      (((hJ x (hS hx).1 (hS hx).2).2.sub ((hasDerivAt_gluingValue (hγ x (hS hx).1)).comp x
        (hγ' x (hS hx).1))).congr_deriv (by ring)).hasDerivWithinAt
    have he : J s - gluingValue (γ s) = J s₀ - gluingValue (γ s₀) := by
      have h := (convex_Icc (min s s₀) (max s s₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 0) hd0 (fun x _ => le_of_eq norm_zero)
        (Set.mem_Icc.2 ⟨min_le_right s s₀, le_max_right s s₀⟩)
        (Set.mem_Icc.2 ⟨min_le_left s s₀, le_max_left s s₀⟩)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
    convert Λ.sub_mem (hJ s hs (abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩)).1
      (hJ s₀ hs₀ (by simpa using hδ)).1 using 1
    linear_combination he
  have hc : f 1 = f 0 := by
    refine isPreconnected_Icc.induction₂ (fun a b => f b = f a) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h h' => h'.trans h) (fun _ _ _ _ h => h.symm)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    exact hloc x hx
  have := QuotientAddGroup.eq_iff_sub_mem.1 hc
  convert this using 1
  ring

/-- At the complete structure the primitive is `i` times the volume of the complement. -/
theorem gluingValue_zero : gluingValue 0 = (Hyperbolic.figureEightVolume 0 : ℝ) * I := by
  have hz : shape 0 = exp (π * I / 3) := by
    have h := shape_mul_sub_one 0
    have hi := shape_im_pos zero_mem_strip
    rw [exp_zero] at h
    have e1 := congrArg re h
    have e2 := congrArg im h
    simp [mul_re, mul_im] at e1 e2
    have hre : (shape 0).re = 1 / 2 := by nlinarith
    have him : (shape 0).im = Real.sqrt 3 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_pi_div_three, hre]
    · rw [exp_ofReal_mul_I_im, Real.sin_pi_div_three, him]
  obtain ⟨h1, h2⟩ := shape_mem_slitPlane zero_mem_strip
  have hc : starRingEnd ℂ (shape 0) = 1 - shape 0 := by
    rw [hz, one_sub_exp_pi_div_three_mul_I, ← exp_conj]
    simp [map_ofNat, neg_div, neg_mul]
  have hr := congrArg re (principal_add_principal_one_sub h1 h2)
  rw [← hc, ← conj_principal h1 h2] at hr
  have hlog : log (shape 0) * log (1 - shape 0) = ((π ^ 2 / 9 : ℝ) : ℂ) := by
    rw [hz, one_sub_exp_pi_div_three_mul_I, log_exp (by simp; linarith [Real.pi_pos])
      (by simp; linarith [Real.pi_pos]), log_exp (by simp; linarith [Real.pi_pos])
      (by simp; linarith [Real.pi_pos])]
    push_cast
    linear_combination (-(π : ℂ) ^ 2 / 9) * I_sq
  rw [gluingValue, neg_zero, meridian_zero, ← two_mul_im_dilog_eq_figureEightVolume, ← hz]
  have hi : (principal (shape 0)).im = (dilog (shape 0)).im := by
    rw [principal, hlog]
    simp [sq]
  apply Complex.ext
  · simp [sq] at hr ⊢
    linarith
  · simp [sq, hi]
    ring

/-- At a point of the filling equation the primitive is `i` times the potential. -/
theorem I_mul_potential {p : ℤ} {α β : ℂ} (hv : v ∈ strip)
    (hp : (p : ℂ) * meridian v + 2 * v = 2 * π * I)
    (hα : α.re ∈ Set.Ioo 0 (π / 2)) (hα' : exp (2 * I * α) = 1 - (shape v)⁻¹)
    (hβ : β.re ∈ Set.Ioo 0 (π / 2)) (hβ' : exp (2 * I * β) = 1 - (shape (-v))⁻¹) :
    I * potential p α β = gluingValue v := by
  have hv' := neg_mem_strip hv
  -- one tetrahedron
  have key : ∀ {a s : ℂ}, s ∈ strip → a.re ∈ Set.Ioo 0 (π / 2) →
      exp (2 * I * a) = 1 - (shape s)⁻¹ →
      2 * I * a = log (1 - shape s) + π * I - log (shape s) ∧
        I * lob a = principal (shape s) + (π : ℂ) ^ 2 / 12 +
          s * (log (1 - shape s) - log (shape s)) / 4 := fun {a s} hs ha ha' => by
    obtain ⟨h1, h2⟩ := shape_mem_slitPlane hs
    have hlog : 2 * I * a = log (1 - shape s) + π * I - log (shape s) := by
      have he : exp (2 * I * a) = exp (log (1 - shape s) + π * I - log (shape s)) := by
        rw [ha', exp_sub, exp_add, exp_log (slitPlane_ne_zero h1),
          exp_log (slitPlane_ne_zero h2), exp_pi_mul_I]
        field_simp [slitPlane_ne_zero h1]
        ring
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
      have him := congrArg im hn
      simp [log_im] at him
      have hp1 : 0 < (shape s).arg := lt_of_le_of_ne (arg_nonneg_iff.2 (shape_im_pos hs).le)
        fun h => (shape_im_pos hs).ne' (arg_eq_zero_iff.1 h.symm).2
      have hq1 : (1 - shape s).arg < 0 := arg_neg_iff.2 (by simpa using shape_im_pos hs)
      have hp2 := arg_le_pi (shape s)
      have hq2 := neg_pi_lt_arg (1 - shape s)
      have hlo : -1 < n := by
        by_contra h
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (not_lt.1 h)
        nlinarith [ha.1, ha.2, Real.pi_pos]
      have hhi : n < 1 := by
        by_contra h
        have : (1 : ℝ) ≤ n := by exact_mod_cast (not_lt.1 h)
        nlinarith [ha.1, ha.2, Real.pi_pos]
      rw [show n = 0 by omega] at hn
      simpa using hn
    refine ⟨hlog, ?_⟩
    have d := VolumeConjecture.Expansion.two_pi_I_mul_dilog (t := a / π)
      (by simpa [div_ofReal_re] using div_pos ha.1 Real.pi_pos)
      (by rw [div_ofReal_re, div_lt_one Real.pi_pos]; linarith [ha.2, Real.pi_pos])
    rw [show 2 * (π : ℂ) * I * (a / π) = 2 * I * a by
        field_simp [ofReal_ne_zero.2 Real.pi_ne_zero],
      ha', dilog_one_sub_inv h1] at d
    have r := principal_add_principal_one_sub h1 h2
    rw [principal, principal, sub_sub_cancel] at r
    have hsum := log_shape_add_log hs
    rw [lob, VolumeConjecture.Expansion.dilog_half, principal]
    linear_combination d - r +
      ((1 / 4 : ℂ) * (2 * I * a - π * I + (log (1 - shape s) - log (shape s)))) * hlog +
      ((1 / 4 : ℂ) * (log (1 - shape s) - log (shape s))) * hsum +
      (-(π : ℂ) ^ 2 / 12) * I_sq
  obtain ⟨a1, a2⟩ := key hv hα hα'
  obtain ⟨b1, b2⟩ := key hv' hβ hβ'
  have hu := meridian_eq hv
  have hz := log_shape_add_log hv
  have hw := log_shape_add_log hv'
  have hd : β - α = I * meridian v := by
    linear_combination (-(I / 2)) * (b1 - a1 + hz + hw + 2 * hu) + (β - α) * I_sq
  rw [potential, hd, gluingValue]
  linear_combination a2 + b2 + (meridian v / 4) * hp - (v / 2) * hu - (v / 4) * (hz + hw) +
    (π * I * meridian v + (p : ℂ) * meridian v ^ 2 / 4 * (I ^ 2 - 1)) * I_sq

end WRT.FigureEightAsymptotics

end
