/-
The trajectories of the fields on the shell through the two zeros.
-/
import Canon.Sutured.Models.ShellField
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The ascending and descending discs of the zeros of the fields on the shell

Along a trajectory of `Sutured.Shell.field a b` the axial coordinate is `tanh`, the longitude is
constant and between the bands the inverse hyperbolic tangent of the level changes by
`a cos θ + b` times `Sutured.Shell.turn`.  So the trajectory through a point of the equator comes
from the south pole of the middle sphere exactly when the level of the point is
`tanh (a cos θ + b)`, and it tends to the north pole exactly when the level is the negative of
this.

## Main results

* `Sutured.Shell.exists_tendsto_southPole_iff`, `Sutured.Shell.exists_tendsto_northPole_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Shell

/-- A curve in the shell is an integral curve of a restricted field exactly when its image in
space moves with that field. -/
theorem isMIntegralCurveOn_iff {W : Space → Space} {c : ℝ → Shell} {s : Set ℝ} :
    IsMIntegralCurveOn c (vector W) s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun r => (c r).val) (W (c t).val) s t := by
  refine forall₂_congr fun t _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (((contMDiff_val (c t)).mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt
      t h
    have h2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    refine HasFDerivWithinAt.congr_fderiv h2 ?_
    refine ContinuousLinearMap.ext_ring ?_
    show _ = (1 : ℝ) • W (c t).val
    rw [one_smul]
    show mvfderiv (𝓡∂ 3) val (c t) ((1 : ℝ) • vector W (c t)) = _
    rw [one_smul, mvfderiv_vector]
  · have hcont : ContinuousWithinAt c s t :=
      Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt
    refine ⟨hcont, ?_⟩
    set K := (exists_chart (c t)).choose
    have hK : (c t).val ∈ K.toFlat.source := (exists_chart (c t)).choose_spec
    have hG : HasFDerivAt K.toFlat (fderiv ℝ K.toFlat (c t).val) (c t).val :=
      (((contMDiffOn_iff_contDiffOn.1 K.contMDiffOn).contDiffAt
        (K.toFlat.open_source.mem_nhds hK)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivWithinAt (fun r => K.toFlat (c r).val)
        (fderiv ℝ K.toFlat (c t).val (W (c t).val)) s t := hG.comp_hasDerivWithinAt t h
    have h2 : HasDerivWithinAt (fun r => extChartAt (𝓡∂ 3) (c t) (c r))
        (fderiv ℝ K.toFlat (c t).val (W (c t).val)) s t := by
      refine h1.congr_of_eventuallyEq ?_ (K.chart_apply (c t) hK)
      filter_upwards [(h.continuousWithinAt).eventually (K.toFlat.open_source.mem_nhds hK)] with r hr
      exact K.chart_apply (c t) hr
    have hv : @id Space (vector W (c t)) = fderiv ℝ K.toFlat (c t).val (W (c t).val) := by
      rw [coord_eq_fderiv, mvfderiv_vector]
    have h3 := h2.hasFDerivWithinAt
    simp only [writtenInExtChartAt, mfld_simps]
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    show (1 : ℝ) • _ = (1 : ℝ) • @id Space (vector W (c t))
    rw [hv]

theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h := ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne')
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun r => (Real.tanh_eq_sinh_div_cosh r))
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

theorem tanh_nonpos {t : ℝ} (ht : t ≤ 0) : Real.tanh t ≤ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 ht) (Real.cosh_pos t).le

theorem tanh_le_neg_edge {t : ℝ} (ht : t ≤ -2) : Real.tanh t ≤ -edge := by
  have h1 : Real.exp t * 3 ≤ 1 / Real.exp 0 := by
    have h2 : 3 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    rw [Real.exp_zero, div_one]
    calc Real.exp t * 3 ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.exp_zero, div_one] at h1
  have he : edge ≤ 3 / 4 := by nlinarith [edge_sq, edge_pos]
  have hp := Real.exp_pos t
  have hn : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.tanh_eq, div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-t)]

theorem tendsto_inv_cosh_atBot : Tendsto (fun t => (Real.cosh t)⁻¹) atBot (𝓝 0) := by
  refine squeeze_zero (fun t => (inv_pos.2 (Real.cosh_pos t)).le) (fun t => ?_)
    (g := fun t => 2 * Real.exp t) (by simpa using Real.tendsto_exp_atBot.const_mul 2)
  rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos t), Real.cosh_eq]
  have hn : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos t]

theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hc : Tendsto (fun x => (x - 1) / (x + 1) : ℝ → ℝ) (𝓝 0) (𝓝 (-1)) := by
    have : ContinuousAt (fun x => (x - 1) / (x + 1) : ℝ → ℝ) 0 :=
      (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (by simp)
    simpa using this.tendsto
  refine (hc.comp (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot (two_pos : (0 : ℝ) < 2)))).congr fun t => ?_
  simp only [Function.comp_apply, id]
  have hn : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [two_mul, Real.exp_add, Real.tanh_eq,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * Real.exp t) * hn

/-- The level on the trajectory out of the south pole whose twist is `A`. -/
def ascLevel (A : ℝ) (t : ℝ) : ℝ := Real.tanh (A * (1 + turn (Real.tanh t)))

theorem hasDerivAt_ascLevel (A t : ℝ) :
    HasDerivAt (ascLevel A)
      ((1 - ascLevel A t ^ 2) * (A * (deriv turn (Real.tanh t) * (1 - Real.tanh t ^ 2)))) t :=
  (hasDerivAt_tanh _).comp t ((((contDiff_turn.differentiable (by simp) _).hasDerivAt.comp t
    (hasDerivAt_tanh t)).const_add 1).const_mul A)

theorem ascLevel_zero (A : ℝ) : ascLevel A 0 = Real.tanh A := by
  simp [ascLevel, turn_zero]

theorem ascLevel_mul_push {A t : ℝ} (ht : t ≤ 0) : ascLevel A t * push (Real.tanh t) = 0 := by
  rcases le_or_gt (-edge) (Real.tanh t) with h | h
  · rw [push_of_abs_le (abs_le.2 ⟨h, (tanh_nonpos ht).trans edge_pos.le⟩), mul_zero]
  · rw [ascLevel, turn_of_le_neg_half (by linarith [half_lt_edge]), add_neg_cancel, mul_zero,
      Real.tanh_zero, zero_mul]

theorem ascLevel_of_le_neg_two {A t : ℝ} (ht : t ≤ -2) : ascLevel A t = 0 := by
  rw [ascLevel, turn_of_le_neg_half (by linarith [half_lt_edge, tanh_le_neg_edge ht]),
    add_neg_cancel, mul_zero, Real.tanh_zero]

theorem abs_ascLevel_lt_one (A t : ℝ) : |ascLevel A t| < 1 :=
  abs_lt.2 ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- The trajectory out of the south pole through the point of the equator in the direction `u`. -/
def ascPoint (a b : ℝ) (u : Circle) (t : ℝ) : Space :=
  Real.sqrt (2 + ascLevel (a * (u : ℂ).re + b) t) •
    !₂[(u : ℂ).re / Real.cosh t, (u : ℂ).im / Real.cosh t, Real.tanh t]

section Asc

variable (a b : ℝ) (u : Circle) (t : ℝ)

theorem two_add_ascLevel_pos (A : ℝ) : 0 < 2 + ascLevel A t := by
  linarith [(abs_lt.1 (abs_ascLevel_lt_one A t)).1]

theorem norm_ascPoint :
    ‖ascPoint a b u t‖ = Real.sqrt (2 + ascLevel (a * (u : ℂ).re + b) t) := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have h : ‖(!₂[(u : ℂ).re / Real.cosh t, (u : ℂ).im / Real.cosh t, Real.tanh t] : Space)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
    linear_combination hu + Real.cosh_sq_sub_sinh_sq t * (-1)
  rw [ascPoint, norm_smul, h, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem level_ascPoint : level (ascPoint a b u t) = ascLevel (a * (u : ℂ).re + b) t := by
  rw [level, norm_ascPoint, Real.sq_sqrt (two_add_ascLevel_pos t _).le]
  ring

theorem ascPoint_mem : ascPoint a b u t ∈ carrier := by
  show 0 ≤ gauge _
  rw [gauge, level_ascPoint]
  have := (sq_lt_one_iff_abs_lt_one _).2 (abs_ascLevel_lt_one (a * (u : ℂ).re + b) t)
  linarith

theorem dirCoord_ascPoint (i : Fin 3) : dirCoord i (ascPoint a b u t) =
    (!₂[(u : ℂ).re / Real.cosh t, (u : ℂ).im / Real.cosh t, Real.tanh t] : Space) i := by
  rw [dirCoord, norm_ascPoint, ascPoint, PiLp.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (two_add_ascLevel_pos t _)).ne']

theorem hasDerivAt_ascPoint {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt (ascPoint a b u) (ambientField a b (ascPoint a b u t)) t := by
  set A := a * (u : ℂ).re + b
  have hr : 0 < 2 + ascLevel A t := two_add_ascLevel_pos t A
  have hc := Real.cosh_pos t
  have hS : levelRate a b (ascPoint a b u t) =
      (1 - ascLevel A t ^ 2) * (A * (deriv turn (Real.tanh t) * (1 - Real.tanh t ^ 2))) := by
    have hz : axial (ascPoint a b u t) = Real.tanh t := by
      simp [axial, dirCoord_ascPoint]
    have hsech : Real.sqrt (1 - Real.tanh t ^ 2) = (Real.cosh t)⁻¹ := by
      rw [show 1 - Real.tanh t ^ 2 = ((Real.cosh t)⁻¹) ^ 2 by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
        linear_combination Real.cosh_sq_sub_sinh_sq t, Real.sqrt_sq (inv_pos.2 hc).le]
    have hsq : 1 - Real.tanh t ^ 2 = ((Real.cosh t)⁻¹) ^ 2 := by
      rw [← hsech, Real.sq_sqrt (by linarith [Real.tanh_sq_lt_one t])]
    rw [levelRate, level_ascPoint, hz, ascLevel_mul_push ht, zero_add, twistRate, hz, sideTwist,
      hsech, dirCoord_ascPoint, hsq]
    simp only [A, Matrix.cons_val_zero]
    ring
  have hs := ((hasDerivAt_ascLevel A t).const_add 2).sqrt hr.ne'
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun r i => ascPoint a b u r i) (hasDerivAt_pi.2 fun i => ?_)
  show HasDerivAt (fun r => ascPoint a b u r i) (ambientField a b (ascPoint a b u t) i) t
  have hsech : HasDerivAt (fun r => (Real.cosh r)⁻¹) (-(Real.tanh t * (Real.cosh t)⁻¹)) t := by
    refine ((Real.hasDerivAt_cosh t).inv hc.ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hsq := Real.sqrt_pos.2 hr
  rw [ambientField_apply, hS, norm_ascPoint, axial, dirCoord_ascPoint]
  simp only [ascPoint, PiLp.smul_apply, smul_eq_mul]
  change HasDerivAt _ _ t
  fin_cases i
  · refine (hs.mul (hsech.const_mul (u : ℂ).re)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [← show A = a * (u : ℂ).re + b from rfl, div_eq_mul_inv]
      generalize Real.sqrt (2 + ascLevel A t) = R at hsq ⊢
      field_simp
      ring
    · simp [A, div_eq_mul_inv]
  · refine (hs.mul (hsech.const_mul (u : ℂ).im)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [← show A = a * (u : ℂ).re + b from rfl, div_eq_mul_inv]
      generalize Real.sqrt (2 + ascLevel A t) = R at hsq ⊢
      field_simp
      ring
    · simp [A, div_eq_mul_inv]
  · refine (hs.mul (hasDerivAt_tanh t)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [← show A = a * (u : ℂ).re + b from rfl]
      generalize Real.sqrt (2 + ascLevel A t) = R at hsq ⊢
      field_simp
      ring
    · simp [A]

theorem tendsto_ascPoint :
    Tendsto (fun t => mk (ascPoint a b u t) (ascPoint_mem a b u t)) atBot (𝓝 southPole) := by
  refine isEmbedding_val.tendsto_nhds_iff.2 ?_
  have hA : Tendsto (fun t => Real.sqrt (2 + ascLevel (a * (u : ℂ).re + b) t)) atBot
      (𝓝 (Real.sqrt 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with r hr
    rw [ascLevel_of_le_neg_two hr, add_zero]
  have hV : Tendsto (fun t => (!₂[(u : ℂ).re / Real.cosh t, (u : ℂ).im / Real.cosh t,
      Real.tanh t] : Space)) atBot (𝓝 !₂[0, 0, -1]) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    · simpa [div_eq_mul_inv] using tendsto_inv_cosh_atBot.const_mul (u : ℂ).re
    · simpa [div_eq_mul_inv] using tendsto_inv_cosh_atBot.const_mul (u : ℂ).im
    · simpa using tendsto_tanh_atBot
  have h := hA.smul hV
  have he : southPole.val = Real.sqrt 2 • (!₂[0, 0, -1] : Space) := by
    ext i
    fin_cases i <;> simp [southPole, polePoint]
  rw [he]
  exact h

end Asc

/-- A function with derivative of constant sign on a left half-line compares with its end value. -/
theorem le_of_hasDerivWithinAt_Iic {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ∈ Iic t₀, HasDerivWithinAt f (f' t) (Iic t₀) t) (h : ∀ t < t₀, 0 ≤ f' t) {t : ℝ}
    (ht : t ≤ t₀) : f t ≤ f t₀ := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Iic t₀)
    (fun r hr => (hf r hr).continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_) ht self_mem_Iic ht
  · exact (hf r (interior_subset hr)).mono interior_subset
  · rw [interior_Iic] at hr
    exact h r hr

/-- The trajectory through a point of the equator that comes from the south pole has the level
of that point equal to `tanh (a cos θ + b)`. -/
theorem level_eq_tanh_of_tendsto (a b : ℝ) {c : ℝ → Shell}
    (hc : IsMIntegralCurveOn c (field a b) (Iic 0)) (hz : axial (c 0).val = 0)
    (hlim : Tendsto c atBot (𝓝 southPole)) :
    level (c 0).val = Real.tanh (a * dirCoord 0 (c 0).val + b) := by
  have hC := isMIntegralCurveOn_iff.1 hc
  have h0 : ∀ t, (c t).val ≠ 0 := fun t => norm_ne_zero_iff.1 (norm_val_pos _).ne'
  set z := fun t => axial (c t).val
  set s := fun t => level (c t).val
  set u := fun t => dirCoord 0 (c t).val
  have dz : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt z (1 - z t ^ 2) (Iic 0) t := fun t ht =>
    hasDerivWithinAt_axial (hC t ht) (h0 t)
  have ds : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt s (levelRate a b (c t).val) (Iic 0) t :=
    fun t ht => hasDerivWithinAt_level (hC t ht) (h0 t)
  have du : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt u (-(z t * u t)) (Iic 0) t := fun t ht =>
    (hasDerivWithinAt_dirCoord (hC t ht) (h0 t) 0).congr_deriv (by simp [z, u])
  -- the axial coordinate is `tanh`
  have hzt : ∀ t ≤ 0, z t = Real.tanh t := by
    intro t ht
    have hd : ∀ r ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun r => ((z r * Real.cosh r - Real.sinh r) * Real.exp r) ^ 2)
        (2 * (1 - z r) * ((z r * Real.cosh r - Real.sinh r) * Real.exp r) ^ 2) (Iic 0) r := by
      intro r hr
      refine (((((dz r hr).mul (Real.hasDerivAt_cosh r).hasDerivWithinAt).sub
        (Real.hasDerivAt_sinh r).hasDerivWithinAt).mul
        (Real.hasDerivAt_exp r).hasDerivWithinAt).pow 2).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have h1 := le_of_hasDerivWithinAt_Iic hd (fun r hr => mul_nonneg (mul_nonneg two_pos.le (by
      linarith [(abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (axial_sq_le_one (h0 r)))).2]))
        (sq_nonneg _)) ht
    simp only [hz, z, zero_mul, Real.sinh_zero, sub_zero, zero_pow two_ne_zero] at h1
    have h2 : z t * Real.cosh t - Real.sinh t = 0 := by
      have := sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _))
      exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff (Real.cosh_pos t).ne']
    linarith
  -- the longitude is constant
  have hut : ∀ t ≤ 0, u t * Real.cosh t = u 0 := by
    intro t ht
    have hd : ∀ r ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun r => u r * Real.cosh r) 0 (Iic 0) r := by
      intro r hr
      refine ((du r hr).mul (Real.hasDerivAt_cosh r).hasDerivWithinAt).congr_deriv ?_
      rw [hzt r hr, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos r).ne']
      ring
    have h1 := le_of_hasDerivWithinAt_Iic hd (fun _ _ => le_rfl) ht
    have h2 := le_of_hasDerivWithinAt_Iic (f := fun r => -(u r * Real.cosh r))
      (f' := fun _ => 0) (fun r hr => (hd r hr).neg.congr_deriv (by simp)) (fun _ _ => le_rfl) ht
    simp only [Real.cosh_zero, mul_one] at h1 h2
    linarith
  set A := a * u 0 + b
  set ρ := fun t => A * (deriv turn (Real.tanh t) * (1 - Real.tanh t ^ 2))
  have ds' : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt s
      (s t * push (Real.tanh t) + (1 - s t ^ 2) * ρ t) (Iic 0) t := by
    intro t ht
    refine (ds t ht).congr_deriv ?_
    rw [levelRate, show axial (c t).val = Real.tanh t from hzt t ht, twistRate,
      show axial (c t).val = Real.tanh t from hzt t ht, sideTwist]
    have hsech : Real.sqrt (1 - Real.tanh t ^ 2) = (Real.cosh t)⁻¹ := by
      rw [show 1 - Real.tanh t ^ 2 = ((Real.cosh t)⁻¹) ^ 2 by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos t).ne']
        linear_combination Real.cosh_sq_sub_sinh_sq t,
        Real.sqrt_sq (inv_pos.2 (Real.cosh_pos t)).le]
    have hsq : 1 - Real.tanh t ^ 2 = ((Real.cosh t)⁻¹) ^ 2 := by
      rw [← hsech, Real.sq_sqrt (by linarith [Real.tanh_sq_lt_one t])]
    have hu : u t = u 0 * (Real.cosh t)⁻¹ := by
      rw [← hut t ht, mul_assoc, mul_inv_cancel₀ (Real.cosh_pos t).ne', mul_one]
    simp only [hsech]
    simp only [ρ, A, hsq, show dirCoord 0 (c t).val = u t from rfl, hu]
    ring
  -- the level is zero before the band
  have hs2 : s (-2) = 0 := by
    have hd : ∀ r ∈ Iic (-2 : ℝ), HasDerivWithinAt (fun r => -(s r ^ 2))
        (-(2 * (s r ^ 2 * push (Real.tanh r)))) (Iic (-2)) r := by
      intro r hr
      have hr0 : r ∈ Iic (0 : ℝ) := mem_Iic.2 (by linarith [mem_Iic.1 hr])
      refine (((ds' r hr0).mono (Iic_subset_Iic.2 (by norm_num))).pow 2).neg.congr_deriv ?_
      have h : deriv turn (Real.tanh r) = 0 := deriv_turn_eq_zero (by
        rw [abs_of_nonpos (tanh_nonpos hr0)]
        linarith [tanh_le_neg_edge hr, half_lt_edge])
      simp [ρ, h]
      ring
    have hmono : ∀ r ≤ (-2 : ℝ), -(s r ^ 2) ≤ -(s (-2) ^ 2) := fun r hr =>
      le_of_hasDerivWithinAt_Iic hd (fun q hq => by
        have := push_nonpos (tanh_nonpos (t := q) (by linarith))
        nlinarith [sq_nonneg (s q)]) hr
    have hl : Tendsto (fun r => s r ^ 2) atBot (𝓝 0) := by
      have h := ((contDiff_level.continuous.comp continuous_val).tendsto southPole).comp hlim
      have hp : level southPole.val = 0 := level_polePoint (by norm_num)
      simpa [hp, s] using h.pow 2
    have : s (-2) ^ 2 ≤ 0 := ge_of_tendsto hl
      ((eventually_le_atBot (-2 : ℝ)).mono fun r hr => by linarith [hmono r hr])
    exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
  -- compare with the standard trajectory on the band
  set D := fun t => s t - ascLevel A t
  set L := fun t => push (Real.tanh t) - ρ t * (s t + ascLevel A t)
  have dD : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt D (L t * D t) (Iic 0) t := by
    intro t ht
    refine ((ds' t ht).sub (hasDerivAt_ascLevel A t).hasDerivWithinAt).congr_deriv ?_
    simp only [L, D]
    linear_combination ascLevel_mul_push (A := A) (mem_Iic.1 ht)
  have hLc : ContinuousOn L (Icc (-2) 0) := by
    have ht : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh t).continuousAt
    have hs : ContinuousOn s (Icc (-2) 0) :=
      fun t h => ((ds t h.2).continuousWithinAt).mono Icc_subset_Iic_self
    refine ((contDiff_push.continuous.comp ht).continuousOn).sub
      ((((continuous_const.mul ((contDiff_deriv_turn.continuous.comp ht).mul
        (continuous_const.sub (ht.pow 2)))))).continuousOn.mul (hs.add ?_))
    exact (continuous_iff_continuousAt.2 fun t => (hasDerivAt_ascLevel A t).continuousAt).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  have hmono : AntitoneOn (fun t => (D t * Real.exp (-(B * t))) ^ 2) (Icc (-2) 0) := by
    have hd : ∀ t ∈ Icc (-2 : ℝ) 0, HasDerivWithinAt (fun t => (D t * Real.exp (-(B * t))) ^ 2)
        (2 * (L t - B) * (D t * Real.exp (-(B * t))) ^ 2) (Icc (-2) 0) t := by
      intro t ht
      refine ((((dD t ht.2).mono Icc_subset_Iic_self).mul
        (((hasDerivAt_id t).const_mul B).neg.exp).hasDerivWithinAt).pow 2).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.neg_apply, id]
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have := (le_abs_self _).trans (hB t (interior_subset ht))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have h := hmono (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (by norm_num : (-2 : ℝ) ≤ 0)
  have hD2 : D (-2) = 0 := by simp [D, hs2, ascLevel_of_le_neg_two le_rfl]
  simp only [hD2, zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_pow two_ne_zero] at h
  have hD0 : D 0 = 0 := sq_eq_zero_iff.1 (le_antisymm h (sq_nonneg _))
  simp only [D, ascLevel_zero, sub_eq_zero] at hD0
  exact hD0

theorem dirCoord_zero_sq_add {p : Shell} (hz : axial p.val = 0) :
    dirCoord 0 p.val ^ 2 + dirCoord 1 p.val ^ 2 = 1 := by
  simpa [hz] using sum_dirCoord_sq (norm_ne_zero_iff.1 (norm_val_pos p).ne')

/-- The ascending disc of the south pole meets the equator at level `tanh (a cos θ + b)`. -/
theorem exists_tendsto_southPole_iff (a b : ℝ) (p : Shell) (hz : axial p.val = 0) :
    (∃ c : ℝ → Shell, IsMIntegralCurveOn c (field a b) (Iic 0) ∧ c 0 = p ∧
      Tendsto c atBot (𝓝 southPole)) ↔ level p.val = Real.tanh (a * dirCoord 0 p.val + b) := by
  constructor
  · rintro ⟨c, hc, rfl, hl⟩
    exact level_eq_tanh_of_tendsto a b hc hz hl
  · intro hp
    let w : ℂ := ⟨dirCoord 0 p.val, dirCoord 1 p.val⟩
    have hw : w ∈ Submonoid.unitSphere ℂ := by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm, w]
      rw [Complex.norm_eq_sqrt_sq_add_sq, dirCoord_zero_sq_add hz, Real.sqrt_one]
    refine ⟨fun t => mk (ascPoint a b ⟨w, hw⟩ t) (ascPoint_mem a b _ t),
      isMIntegralCurveOn_iff.2 fun t ht => ?_, ?_, tendsto_ascPoint a b _⟩
    · exact (hasDerivAt_ascPoint a b _ (mem_Iic.1 ht)).hasDerivWithinAt
    · have hn : Real.sqrt (2 + level p.val) = ‖p.val‖ := by
        rw [level, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
      have hc : ∀ j, p.val j = ‖p.val‖ * dirCoord j p.val := fun j => by
        rw [dirCoord, mul_div_cancel₀ _ (norm_val_pos p).ne']
      refine Shell.ext ?_
      ext j
      simp only [val_mk, ascPoint, ascLevel_zero, w, ← hp, hn, Real.cosh_zero, div_one,
        Real.tanh_zero, PiLp.smul_apply, smul_eq_mul]
      rw [hc j]
      fin_cases j <;> simp [← hz, axial]

/-- The reflection of space in the horizontal plane. -/
def flip : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

theorem flip_apply (x : Space) : flip x = !₂[x 0, x 1, -x 2] := rfl

theorem flip_flip (x : Space) : flip (flip x) = x := by
  ext i; fin_cases i <;> simp [flip_apply]

theorem norm_flip (x : Space) : ‖flip x‖ = ‖x‖ := by
  simp [flip_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem level_flip (x : Space) : level (flip x) = level x := by rw [level, norm_flip]; rfl

theorem axial_flip (x : Space) : axial (flip x) = -axial x := by
  rw [axial, dirCoord, norm_flip]
  simp [flip_apply, neg_div, axial, dirCoord]

theorem dirCoord_zero_flip (x : Space) : dirCoord 0 (flip x) = dirCoord 0 x := by
  rw [dirCoord, norm_flip]
  simp [flip_apply, dirCoord]

/-- The reflection carries a field to the reverse of the field of the opposite twist. -/
theorem ambientField_flip (a b : ℝ) (x : Space) :
    ambientField a b (flip x) = -flip (ambientField (-a) (-b) x) := by
  have hS : levelRate a b (flip x) = -levelRate (-a) (-b) x := by
    simp only [levelRate, twistRate, level_flip, axial_flip, dirCoord_zero_flip, push_neg,
      sideTwist_neg, deriv_turn_neg, neg_sq]
    ring
  ext i
  rw [ambientField_apply, hS, norm_flip, axial_flip, PiLp.neg_apply, flip_apply, flip_apply]
  fin_cases i <;> simp [ambientField_apply] <;> ring

theorem flip_mem {x : Space} (hx : x ∈ carrier) : flip x ∈ carrier := by
  simpa [carrier, gauge, level_flip] using hx

/-- Reversing and reflecting a forward trajectory gives a backward one of the opposite twist. -/
theorem isMIntegralCurveOn_flip {a b : ℝ} {c : ℝ → Shell} {s : Set ℝ}
    (hc : IsMIntegralCurveOn c (field a b) s) :
    IsMIntegralCurveOn (fun t => mk (flip (c (-t)).val) (flip_mem (val_mem _)))
      (field (-a) (-b)) (Neg.neg ⁻¹' s) := by
  refine isMIntegralCurveOn_iff.2 fun t ht => ?_
  have h1 := (isMIntegralCurveOn_iff.1 hc (-t) ht).scomp (x := t)
    ((hasDerivAt_neg t).hasDerivWithinAt (s := Neg.neg ⁻¹' s)) (mapsTo_preimage _ _)
  refine (flip.hasFDerivAt.comp_hasDerivWithinAt t h1).congr_deriv ?_
  rw [neg_one_smul, map_neg]
  show -flip (ambientField a b (c (-t)).val) = ambientField (-a) (-b) (flip (c (-t)).val)
  rw [ambientField_flip, neg_neg, neg_neg]

theorem flip_polePoint (σ : ℝ) : flip (polePoint σ) = polePoint (-σ) := by
  ext i; fin_cases i <;> simp [flip_apply, polePoint]

/-- The descending disc of the north pole meets the equator at level `tanh (-a cos θ - b)`. -/
theorem exists_tendsto_northPole_iff (a b : ℝ) (p : Shell) (hz : axial p.val = 0) :
    (∃ c : ℝ → Shell, IsMIntegralCurveOn c (field a b) (Ici 0) ∧ c 0 = p ∧
      Tendsto c atTop (𝓝 northPole)) ↔ level p.val = Real.tanh (-a * dirCoord 0 p.val + -b) := by
  rw [← exists_tendsto_southPole_iff (-a) (-b) p hz]
  have hp : mk (flip p.val) (flip_mem (val_mem p)) = p := by
    refine Shell.ext ?_
    ext i
    have h2 : p.val 2 = 0 := by
      rw [axial, dirCoord, div_eq_zero_iff] at hz
      exact hz.resolve_right (norm_val_pos p).ne'
    fin_cases i <;> simp [flip_apply, h2]
  have hcont : Continuous fun q : Shell => mk (flip q.val) (flip_mem (val_mem q)) :=
    Continuous.subtype_mk (flip.continuous.comp continuous_val) _
  constructor
  · rintro ⟨c, hc, h0, hl⟩
    refine ⟨fun t => mk (flip (c (-t)).val) (flip_mem (val_mem _)), ?_, ?_, ?_⟩
    · have h := isMIntegralCurveOn_flip hc
      rwa [neg_preimage, neg_Ici, neg_zero] at h
    · show mk (flip (c (-0)).val) _ = p
      simp only [neg_zero, h0, hp]
    · have h := (hcont.tendsto northPole).comp (hl.comp tendsto_neg_atBot_atTop)
      have hN : mk (flip northPole.val) (flip_mem (val_mem _)) = southPole :=
        Shell.ext (flip_polePoint 1)
      rw [hN] at h
      exact h
  · rintro ⟨c, hc, h0, hl⟩
    refine ⟨fun t => mk (flip (c (-t)).val) (flip_mem (val_mem _)), ?_, ?_, ?_⟩
    · have h := isMIntegralCurveOn_flip hc
      rw [neg_preimage, neg_Iic, neg_zero, neg_neg, neg_neg] at h
      exact h
    · show mk (flip (c (-0)).val) _ = p
      simp only [neg_zero, h0, hp]
    · have h := (hcont.tendsto southPole).comp (hl.comp tendsto_neg_atTop_atBot)
      have hS : mk (flip southPole.val) (flip_mem (val_mem _)) = northPole :=
        Shell.ext ((flip_polePoint (-1)).trans (by rw [neg_neg]; rfl))
      rw [hS] at h
      exact h

end Sutured.Shell
