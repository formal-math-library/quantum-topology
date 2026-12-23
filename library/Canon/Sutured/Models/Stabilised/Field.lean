/-
A field on the ball with a cancelling pair of zeros near the centre.
-/
import Canon.Sutured.Models.Stabilised.Profiles

/-!
# The field of the stabilised ball

The local model of a stabilisation is shrunk by the factor `Sutured.Stabilised.scale` and put at
the centre of the ball with one suture; outside a small ball nothing changes.  The height is
that of the ball with the vertical coordinate replaced by `Sutured.Stabilised.level`.

## Main definitions

* `Sutured.Stabilised.field`, `Sutured.Stabilised.level`, `Sutured.Stabilised.height`.

## Main results

* `Sutured.Stabilised.mfderiv_height_field_pos`: the height increases along the field away from
  the two edges of the band and the two zeros.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Real Manifold Module

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (ambientFlow radialWeight contDiff_coord)

/-- The factor by which the model is shrunk. -/
def scale : ℝ := (100 * ((1 + (9 + steepness)) * (1 + slopeBound)))⁻¹

theorem scale_pos : 0 < scale := by
  have h := thousand_le_steepness
  have := slopeBound_nonneg
  exact inv_pos.2 (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith)))

theorem scale_le : scale ≤ 1 / 100000 := by
  have h := thousand_le_steepness
  have := slopeBound_nonneg
  rw [scale, one_div]
  refine inv_anti₀ (by norm_num) ?_
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (9 + steepness)) this]

theorem scale_mul_le : scale * ((9 + steepness) * slopeBound) ≤ 1 / 100 := by
  have h := thousand_le_steepness
  have hK := slopeBound_nonneg
  have h1 : 0 < (1 + (9 + steepness)) * (1 + slopeBound) := mul_pos (by linarith) (by linarith)
  rw [scale, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem twenty_five_mul_sq_scale_lt : 25 * scale ^ 2 < 1 / 64 := by
  nlinarith [scale_le, scale_pos]

/-- A point in the coordinates of the model. -/
def coord (u : Space) : Space := scale⁻¹ • u

theorem coord_apply (u : Space) (i : Fin 3) : coord u i = u i / scale := by
  simp [coord, div_eq_inv_mul]

theorem norm_sq_eq_coords (u : Space) : ‖u‖ ^ 2 = axisSq u + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [axisSq, sq_abs]

theorem coord_radius (u : Space) :
    axisSq (coord u) + coord u 2 ^ 2 = ‖u‖ ^ 2 / scale ^ 2 := by
  rw [← norm_sq_eq_coords, coord, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos scale_pos]
  ring

/-- Away from the centre the model is vertical. -/
theorem twenty_five_le {u : Space} (h : 1 / 64 ≤ ‖u‖ ^ 2) :
    25 ≤ axisSq (coord u) + coord u 2 ^ 2 := by
  rw [coord_radius, le_div_iff₀ (pow_pos scale_pos 2)]
  linarith [twenty_five_mul_sq_scale_lt]

theorem contDiff_coord' : ContDiff ℝ ∞ coord := contDiff_id.const_smul scale⁻¹

/-- Where the model is put: one near the centre, zero outside a small ball. -/
def innerWeight (s : ℝ) : ℝ := smoothTransition ((1 / 8 - s) * 16)

/-- The speed: the scale near the centre, one outside a small ball. -/
def speed (s : ℝ) : ℝ := scale + (1 - scale) * smoothTransition ((s - 1 / 32) * 32)

/-- Where the field bends along the band: zero near the centre, one outside a small ball. -/
def outerWeight (s : ℝ) : ℝ := smoothTransition ((s - 1 / 8) * 8)

/-- The defect of the ball with its centre flattened: one near the centre, `1 - s` near the
boundary. -/
def plateau (s : ℝ) : ℝ := 1 - s * smoothTransition ((s - 1 / 4) * 4)

theorem innerWeight_of_le {s : ℝ} (h : s ≤ 1 / 16) : innerWeight s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem innerWeight_of_ge {s : ℝ} (h : 1 / 8 ≤ s) : innerWeight s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem innerWeight_mem (s : ℝ) : innerWeight s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem abs_deriv_innerWeight_le (s : ℝ) : |deriv innerWeight s| ≤ slopeBound * 16 := by
  have h : HasDerivAt innerWeight (deriv smoothTransition ((1 / 8 - s) * 16) * (-1 * 16)) s :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_sub (1 / 8)).mul_const 16)
  rw [h.deriv, abs_mul]
  norm_num
  linarith [abs_deriv_transition_le ((1 / 8 - s) * 16)]

theorem deriv_innerWeight_eq_zero {s : ℝ} (h : s ≤ 1 / 16 ∨ 1 / 8 ≤ s) :
    deriv innerWeight s = 0 := by
  rcases h with h | h
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [innerWeight_of_le h]; exact (innerWeight_mem y).2)
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [innerWeight_of_ge h]; exact (innerWeight_mem y).1)

theorem speed_of_le {s : ℝ} (h : s ≤ 1 / 32) : speed s = scale := by
  rw [speed, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem speed_of_ge {s : ℝ} (h : 1 / 16 ≤ s) : speed s = 1 := by
  rw [speed, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem speed_pos (s : ℝ) : 0 < speed s := by
  have h1 := scale_pos
  have h2 := smoothTransition.nonneg ((s - 1 / 32) * 32)
  have h3 : scale ≤ 1 := by linarith [scale_le]
  unfold speed
  nlinarith

theorem outerWeight_of_le {s : ℝ} (h : s ≤ 1 / 8) : outerWeight s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem outerWeight_of_ge {s : ℝ} (h : 1 / 4 ≤ s) : outerWeight s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem plateau_of_le {s : ℝ} (h : s ≤ 1 / 4) : plateau s = 1 := by
  rw [plateau, smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem plateau_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : plateau s = 1 - s := by
  rw [plateau, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem plateau_pos {s : ℝ} (h0 : 0 ≤ s) (h : s < 1) : 0 < plateau s := by
  have := smoothTransition.le_one ((s - 1 / 4) * 4)
  unfold plateau
  nlinarith

theorem plateau_nonneg {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1) : 0 ≤ plateau s := by
  have := smoothTransition.le_one ((s - 1 / 4) * 4)
  unfold plateau
  nlinarith

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  contDiff_const.sub (contDiff_id.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))

theorem deriv_plateau_nonpos {s : ℝ} (h : 0 ≤ s) : deriv plateau s ≤ 0 := by
  have hs : HasDerivAt plateau (-(smoothTransition ((s - 1 / 4) * 4) +
      s * (deriv smoothTransition ((s - 1 / 4) * 4) * (1 * 4)))) s := by
    refine (((hasDerivAt_id' s).mul (HasDerivAt.comp s
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      (((hasDerivAt_id' s).sub_const (1 / 4)).mul_const 4))).const_sub 1).congr_deriv ?_
    simp
  rw [hs.deriv, neg_nonpos]
  exact add_nonneg (smoothTransition.nonneg _)
    (mul_nonneg h (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)))

theorem deriv_plateau_eq_zero {s : ℝ} (h : s < 1 / 4) : deriv plateau s = 0 := by
  have he : plateau =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with y (hy : y < 1 / 4)
    exact plateau_of_le hy.le
  rw [he.deriv_eq, deriv_const]

theorem deriv_plateau_one : deriv plateau 1 = -1 := by
  have he : plateau =ᶠ[𝓝 (1 : ℝ)] fun y => 1 - y := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with y (hy : 1 / 2 < y)
    exact plateau_of_ge hy.le
  rw [he.deriv_eq]
  exact ((hasDerivAt_id' (1 : ℝ)).const_sub 1).deriv

/-- The field in space. -/
def ambientField (u : Space) : Space :=
  speed (‖u‖ ^ 2) • coreField (coord u) - (outerWeight (‖u‖ ^ 2) * radialWeight u * u 2) • u

theorem ambientField_of_le {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 8) :
    ambientField u = speed (‖u‖ ^ 2) • coreField (coord u) := by
  simp [ambientField, outerWeight_of_le h]

theorem ambientField_of_small {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 32) :
    ambientField u = scale • coreField (coord u) := by
  rw [ambientField_of_le (by linarith), speed_of_le h]

theorem ambientField_of_ge {u : Space} (h : 1 / 16 ≤ ‖u‖ ^ 2) :
    ambientField u = !₂[0, 0, 1] - (outerWeight (‖u‖ ^ 2) * radialWeight u * u 2) • u := by
  rw [ambientField, speed_of_ge h, one_smul, coreField_of_ge (twenty_five_le (by linarith))]

theorem ambientField_eq_ambientFlow {u : Space} (h : 1 / 4 ≤ ‖u‖ ^ 2) :
    ambientField u = ambientFlow u := by
  rw [ambientField_of_ge (by linarith), outerWeight_of_ge h, one_mul, ambientFlow]

theorem contDiff_ambientField : ContDiff ℝ ∞ ambientField := by
  have hs : ContDiff ℝ ∞ fun u : Space => ‖u‖ ^ 2 := contDiff_norm_sq ℝ
  have hw : ContDiff ℝ ∞ radialWeight := contDiff_const.sub (expNegInvGlue.contDiff.comp
    (((contDiff_coord 2).pow 2).sub contDiff_const))
  exact ((contDiff_const.add (contDiff_const.mul (contDiff_transition
      ((hs.sub contDiff_const).mul contDiff_const)))).smul
      (contDiff_coreField.comp contDiff_coord')).sub
    ((((contDiff_transition ((hs.sub contDiff_const).mul contDiff_const)).mul hw).mul
      (contDiff_coord 2)).smul contDiff_id)

/-- The vertical component of the field far from the centre. -/
theorem ambientField_two {u : Space} (h : 1 / 16 ≤ ‖u‖ ^ 2) :
    ambientField u 2 = 1 - outerWeight (‖u‖ ^ 2) * radialWeight u * u 2 ^ 2 := by
  rw [ambientField_of_ge h]
  simp
  ring_nf

theorem radialWeight_nonneg (u : Space) : 0 ≤ radialWeight u := by
  unfold radialWeight
  rcases le_or_gt (u 2 ^ 2 - 1 / 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, sub_zero]; norm_num
  · have : expNegInvGlue (u 2 ^ 2 - 1 / 2) ≤ 1 := by
      simp only [expNegInvGlue, not_le.2 h, if_false]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))
    linarith

theorem ambientField_two_pos {u : Space} (h : 1 / 16 ≤ ‖u‖ ^ 2) (h1 : ‖u‖ ≤ 1) :
    0 < ambientField u 2 := by
  rw [ambientField_two h]
  have h2 := Sutured.Test.radialWeight_mul_sq_lt_one h1
  have h3 : outerWeight (‖u‖ ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h3.2) (mul_nonneg (radialWeight_nonneg u) (sq_nonneg (u 2)))]

theorem inner_ambientField {u : Space} (h : 1 / 16 ≤ ‖u‖ ^ 2) :
    ⟪u, ambientField u⟫ = u 2 * (1 - outerWeight (‖u‖ ^ 2) * radialWeight u * ‖u‖ ^ 2) := by
  have h2 : ⟪u, (!₂[0, 0, 1] : Space)⟫ = u 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  rw [ambientField_of_ge h, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h2]
  ring

theorem ambientField_eq_zero_iff {u : Space} (h1 : ‖u‖ ≤ 1) :
    ambientField u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 ^ 2 = scale ^ 2 := by
  have hsc := scale_pos.ne'
  rcases le_or_gt (1 / 16) (‖u‖ ^ 2) with h | h
  · refine iff_of_false (fun h0 => ?_) fun ⟨h0, h0', h2⟩ => ?_
    · have := ambientField_two_pos h h1
      rw [h0] at this
      simp at this
    · rw [norm_sq_eq_coords, axisSq, h0, h0', h2] at h
      linarith [twenty_five_mul_sq_scale_lt, sq_nonneg scale]
  · rw [ambientField_of_le (by linarith), smul_eq_zero, or_iff_right (speed_pos _).ne',
      coreField_eq_zero_iff]
    simp only [coord_apply, div_eq_zero_iff, hsc, or_false, div_pow,
      div_eq_one_iff_eq (pow_ne_zero 2 hsc)]

/-- The function whose zero level is the surface. -/
def level (u : Space) : ℝ := u 2 + scale * (innerWeight (‖u‖ ^ 2) * bend (coord u))

theorem level_of_ge {u : Space} (h : 1 / 8 ≤ ‖u‖ ^ 2) : level u = u 2 := by
  simp [level, innerWeight_of_ge h]

theorem level_of_le {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 16) :
    level u = scale * (coord u 2 + bend (coord u)) := by
  rw [level, innerWeight_of_le h, one_mul, coord_apply, mul_add, mul_div_cancel₀ _ scale_pos.ne']

theorem contDiff_innerWeight : ContDiff ℝ ∞ innerWeight :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

theorem contDiff_level : ContDiff ℝ ∞ level :=
  (contDiff_coord 2).add (contDiff_const.mul
    ((contDiff_innerWeight.comp (contDiff_norm_sq ℝ)).mul (contDiff_bend.comp contDiff_coord')))

/-- The rate of change of `level` along the field. -/
def levelRate (u : Space) : ℝ :=
  ambientField u 2 + scale * (deriv innerWeight (‖u‖ ^ 2) * (2 * ⟪u, ambientField u⟫) *
      bend (coord u) +
    innerWeight (‖u‖ ^ 2) * (speed (‖u‖ ^ 2) / scale * bendRate (coord u)))

theorem hasDerivWithinAt_level {c : ℝ → Space} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c (ambientField (c t)) s t) :
    HasDerivWithinAt (fun r => level (c r)) (levelRate (c t)) s t := by
  have hz : HasDerivWithinAt (fun r => c r 2) (ambientField (c t) 2) s t :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc
  rcases le_or_gt (‖c t‖ ^ 2) (1 / 8) with h | h
  · have hY : HasDerivWithinAt (fun r => coord (c r)) (scale⁻¹ • ambientField (c t)) s t :=
      hc.const_smul scale⁻¹
    have hb := hasDerivWithinAt_bend hY (k := speed (‖c t‖ ^ 2) / scale)
      (by rw [ambientField_of_le h, smul_smul, inv_mul_eq_div])
    exact hz.add ((((contDiff_innerWeight.differentiable (by simp) _).hasDerivAt
      ).comp_hasDerivWithinAt t hc.norm_sq).mul hb |>.const_mul scale)
  · have hw : deriv innerWeight (‖c t‖ ^ 2) = 0 := deriv_innerWeight_eq_zero (Or.inr h.le)
    refine (hz.congr_deriv (by simp [levelRate, hw, innerWeight_of_ge h.le])).congr_of_eventuallyEq
      ?_ (level_of_ge h.le)
    filter_upwards [hc.continuousWithinAt.norm.pow 2 (Ioi_mem_nhds h)] with r hr
    exact level_of_ge (le_of_lt hr)

theorem levelRate_of_small {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 16) :
    levelRate u = speed (‖u‖ ^ 2) * (vertical (coord u) + bendRate (coord u)) := by
  rw [levelRate, deriv_innerWeight_eq_zero (Or.inl h), innerWeight_of_le h,
    ambientField_of_le (by linarith)]
  simp only [PiLp.smul_apply, smul_eq_mul, coreField, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  field_simp [scale_pos.ne']
  ring

theorem levelRate_pos {u : Space} (h1 : ‖u‖ ≤ 1) (h0 : ambientField u ≠ 0) : 0 < levelRate u := by
  rcases le_or_gt (‖u‖ ^ 2) (1 / 16) with h | h
  · rw [levelRate_of_small h]
    refine mul_pos (speed_pos _) (vertical_add_bendRate_pos fun hz => h0 ?_)
    rw [ambientField_of_le (by linarith), (coreField_eq_zero_iff _).2 hz, smul_zero]
  rcases le_or_gt (1 / 8) (‖u‖ ^ 2) with h' | h'
  · simp only [levelRate, deriv_innerWeight_eq_zero (Or.inr h'), innerWeight_of_ge h', zero_mul,
      add_zero, mul_zero]
    exact ambientField_two_pos h.le h1
  have hY := twenty_five_le (u := u) (by linarith)
  have hb : bendRate (coord u) = 0 := by
    have hv := vertical_of_ge hY
    have hv' := hv
    rw [vertical] at hv'
    rw [bendRate, coreWeight_of_ge hY, hv, mul_one,
      show nearWeight (axisSq (coord u)) * dip (coord u 2) = 0 by linarith]
    ring
  rw [levelRate, hb, inner_ambientField h.le, ambientField_two h.le, outerWeight_of_le h'.le]
  simp only [zero_mul, sub_zero, mul_one, mul_zero, add_zero]
  have hz : |u 2| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    nlinarith [Sutured.Test.sq_two_le_norm_sq u]
  have h3 : |deriv innerWeight (‖u‖ ^ 2) * (2 * u 2) * bend (coord u)| ≤
      slopeBound * 16 * 2 * (9 + steepness) := by
    have hK := slopeBound_nonneg
    have hs := thousand_le_steepness
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul (abs_deriv_innerWeight_le _) ?_ (by positivity) (by positivity))
      (abs_bend_le _) (abs_nonneg _) (by positivity)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 scale_pos.le
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 scale_pos.le
  nlinarith [scale_mul_le]

/-- The function vanishing on the upper cap. -/
def upperDefect (u : Space) : ℝ :=
  plateau (‖u‖ ^ 2) + expNegInvGlue ((Real.sqrt 2)⁻¹ - level u)

/-- The function vanishing on the lower cap. -/
def lowerDefect (u : Space) : ℝ :=
  plateau (‖u‖ ^ 2) + expNegInvGlue ((Real.sqrt 2)⁻¹ + level u)

/-- The height in space. -/
def ambientHeight (u : Space) : ℝ :=
  (lowerDefect u - upperDefect u) / (lowerDefect u + upperDefect u)

/-- The height. -/
def height (p : ClosedBall 3) : ℝ := ambientHeight p.val

/-- The field. -/
def field (p : ClosedBall 3) : TangentSpace (𝓡∂ 3) p :=
  (ClosedBall.derivEquiv p).symm (ambientField p.val)

theorem mvfderiv_val_field (p : ClosedBall 3) :
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Space) p (field p) = ambientField p.val :=
  (ClosedBall.derivEquiv p).apply_symm_apply _

theorem contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, field p⟩ : TangentBundle (𝓡∂ 3) (ClosedBall 3))) :=
  Manifold.contMDiff_totalSpaceMk_symm_mvfderiv ClosedBall.contMDiff_val ClosedBall.derivEquiv
    (fun _ _ => rfl) (contDiff_ambientField.comp_contMDiff ClosedBall.contMDiff_val)

theorem norm_sq_le_one {u : Space} (h : ‖u‖ ≤ 1) : ‖u‖ ^ 2 ≤ 1 := by
  nlinarith [norm_nonneg u]

theorem defects_nonneg {u : Space} (h : ‖u‖ ≤ 1) : 0 ≤ lowerDefect u ∧ 0 ≤ upperDefect u := by
  have := plateau_nonneg (sq_nonneg ‖u‖) (norm_sq_le_one h)
  constructor <;> exact add_nonneg this (expNegInvGlue.nonneg _)

theorem bumps_pos (x : ℝ) :
    0 < expNegInvGlue ((Real.sqrt 2)⁻¹ + x) + expNegInvGlue ((Real.sqrt 2)⁻¹ - x) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  rcases le_or_gt 0 x with h | h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

theorem defects_pos {u : Space} (h : ‖u‖ ≤ 1) : 0 < lowerDefect u + upperDefect u := by
  have := plateau_nonneg (sq_nonneg ‖u‖) (norm_sq_le_one h)
  have := bumps_pos (level u)
  unfold lowerDefect upperDefect
  linarith

theorem height_mem_Icc (p : ClosedBall 3) : height p ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := defects_nonneg p.norm_val_le
  have h := defects_pos p.norm_val_le
  rw [height, ambientHeight, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem contDiffAt_ambientHeight {u : Space} (h : ‖u‖ ≤ 1) : ContDiffAt ℝ ∞ ambientHeight u := by
  have hp : ContDiff ℝ ∞ fun u : Space => plateau (‖u‖ ^ 2) :=
    contDiff_plateau.comp (contDiff_norm_sq ℝ)
  have hl : ContDiff ℝ ∞ lowerDefect :=
    hp.add (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_level))
  have hu : ContDiff ℝ ∞ upperDefect :=
    hp.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_level))
  exact ContDiffAt.div (hl.sub hu).contDiffAt (hl.add hu).contDiffAt (defects_pos h).ne'

theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height := fun p =>
  (contDiffAt_ambientHeight p.norm_val_le).comp_contMDiffAt (ClosedBall.contMDiff_val p)

theorem bump_sub_sign {x : ℝ} :
    (0 < x → 0 < expNegInvGlue ((Real.sqrt 2)⁻¹ + x) - expNegInvGlue ((Real.sqrt 2)⁻¹ - x)) ∧
    (x < 0 → expNegInvGlue ((Real.sqrt 2)⁻¹ + x) - expNegInvGlue ((Real.sqrt 2)⁻¹ - x) < 0) := by
  refine ⟨fun h => sub_pos.2 (Sutured.Test.expNegInvGlue_sub_lt h), fun h => sub_neg.2 ?_⟩
  have := Sutured.Test.expNegInvGlue_sub_lt (neg_pos.2 h)
  rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this

theorem height_eq_zero_iff (p : ClosedBall 3) : height p = 0 ↔ level p.val = 0 := by
  rw [height, ambientHeight, div_eq_zero_iff, or_iff_left (defects_pos p.norm_val_le).ne',
    sub_eq_zero, lowerDefect, upperDefect, add_right_inj]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rcases lt_trichotomy (level p.val) 0 with h0 | h0 | h0
  · linarith [bump_sub_sign.2 h0]
  · exact h0
  · linarith [bump_sub_sign.1 h0]

/-- The numerator of the rate of change of the height. -/
def heightRate (u : Space) : ℝ :=
  2 * levelRate u * (deriv expNegInvGlue ((Real.sqrt 2)⁻¹ + level u) * upperDefect u +
      deriv expNegInvGlue ((Real.sqrt 2)⁻¹ - level u) * lowerDefect u) -
    4 * deriv plateau (‖u‖ ^ 2) * ⟪u, ambientField u⟫ *
      (expNegInvGlue ((Real.sqrt 2)⁻¹ + level u) - expNegInvGlue ((Real.sqrt 2)⁻¹ - level u))

theorem hasDerivAt_ambientHeight {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (ambientField (c t)) t) (h : ‖c t‖ ≤ 1) :
    HasDerivAt (fun r => ambientHeight (c r))
      (heightRate (c t) / (lowerDefect (c t) + upperDefect (c t)) ^ 2) t := by
  have hl := hasDerivWithinAt_univ.1 (hasDerivWithinAt_level hc.hasDerivWithinAt)
  have hP := (contDiff_plateau.differentiable (by simp) _).hasDerivAt.comp t hc.norm_sq
  have hE : ∀ w, HasDerivAt expNegInvGlue (deriv expNegInvGlue w) w := fun w =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) w).hasDerivAt
  have hA := hP.add ((hE _).comp t (hl.const_add (Real.sqrt 2)⁻¹))
  have hB := hP.add ((hE _).comp t (hl.const_sub (Real.sqrt 2)⁻¹))
  refine ((hA.sub hB).div (hA.add hB) (defects_pos h).ne').congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, heightRate, lowerDefect, upperDefect]
  ring

theorem heightRate_pos {u : Space} (h1 : ‖u‖ ≤ 1) (h0 : ambientField u ≠ 0)
    (hedge : ‖u‖ = 1 → u 2 ^ 2 ≠ 1 / 2) : 0 < heightRate u := by
  have hr := levelRate_pos h1 h0
  obtain ⟨hA, hB⟩ := defects_nonneg h1
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hk : ∀ x, 0 ≤ deriv expNegInvGlue x ∧ (0 < x → 0 < deriv expNegInvGlue x) := fun x => by
    obtain ⟨d, hd, hd0, hdp, -⟩ := Sutured.Test.exists_deriv_expNegInvGlue x
    exact ⟨hd.deriv ▸ hd0, fun hx => hd.deriv ▸ hdp hx⟩
  have hfirst : 0 ≤ deriv expNegInvGlue ((Real.sqrt 2)⁻¹ + level u) * upperDefect u +
      deriv expNegInvGlue ((Real.sqrt 2)⁻¹ - level u) * lowerDefect u :=
    add_nonneg (mul_nonneg (hk _).1 hB) (mul_nonneg (hk _).1 hA)
  have hsecond : 0 ≤ -(deriv plateau (‖u‖ ^ 2) * ⟪u, ambientField u⟫ *
      (expNegInvGlue ((Real.sqrt 2)⁻¹ + level u) - expNegInvGlue ((Real.sqrt 2)⁻¹ - level u))) := by
    rcases lt_or_ge (‖u‖ ^ 2) (1 / 4) with hs | hs
    · simp [deriv_plateau_eq_zero hs]
    · rw [inner_ambientField (by linarith), outerWeight_of_ge hs, one_mul, level_of_ge (by linarith)]
      have hP := deriv_plateau_nonpos (sq_nonneg ‖u‖)
      have hw : 0 ≤ 1 - radialWeight u * ‖u‖ ^ 2 := by
        nlinarith [Sutured.Test.radialWeight_le_one u, radialWeight_nonneg u, norm_sq_le_one h1]
      rcases lt_trichotomy (u 2) 0 with hz | hz | hz
      · have := bump_sub_sign.2 hz
        rw [← neg_mul, ← neg_mul]
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonpos_of_nonneg hz.le hw)) this.le
      · simp [hz]
      · have := bump_sub_sign.1 hz
        rw [← neg_mul, ← neg_mul]
        exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hz.le hw)) this.le
  by_cases hB0 : 0 < upperDefect u ∧ 0 < lowerDefect u
  · have : 0 < deriv expNegInvGlue ((Real.sqrt 2)⁻¹ + level u) * upperDefect u +
        deriv expNegInvGlue ((Real.sqrt 2)⁻¹ - level u) * lowerDefect u := by
      rcases le_or_gt 0 (level u) with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos ((hk _).2 (by linarith)) hB0.1)
          (mul_nonneg (hk _).1 hA)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hk _).1 hB)
          (mul_pos ((hk _).2 (by linarith)) hB0.2)
    unfold heightRate
    nlinarith [mul_pos hr this]
  · have hs : ‖u‖ ^ 2 = 1 := by
      by_contra hs
      have hlt := plateau_pos (sq_nonneg ‖u‖) (lt_of_le_of_ne (norm_sq_le_one h1) hs)
      exact hB0 ⟨add_pos_of_pos_of_nonneg hlt (expNegInvGlue.nonneg _),
        add_pos_of_pos_of_nonneg hlt (expNegInvGlue.nonneg _)⟩
    have hn : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    have hlev := level_of_ge (u := u) (by rw [hs]; norm_num)
    have hP1 : plateau 1 = 0 := by rw [plateau_of_ge (by norm_num), sub_self]
    simp only [upperDefect, lowerDefect, hs, hP1, zero_add, hlev] at hB0
    have hc2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hz : 1 / 2 ≤ u 2 ^ 2 := by
      by_contra hz
      rw [not_le] at hz
      refine hB0 ⟨expNegInvGlue.pos_of_pos ?_, expNegInvGlue.pos_of_pos ?_⟩ <;> nlinarith
    have hlt : 1 / 2 < u 2 ^ 2 := lt_of_le_of_ne hz (Ne.symm (hedge hn))
    have hz0 : u 2 ≠ 0 := fun h => by rw [h] at hlt; norm_num at hlt
    have hbz : 0 < u 2 * (expNegInvGlue ((Real.sqrt 2)⁻¹ + u 2) -
        expNegInvGlue ((Real.sqrt 2)⁻¹ - u 2)) := by
      rcases hz0.lt_or_gt with h | h
      exacts [mul_pos_of_neg_of_neg h (bump_sub_sign.2 h), mul_pos h (bump_sub_sign.1 h)]
    have hw : 0 < 1 - radialWeight u := by linarith [Sutured.Test.radialWeight_lt_one hlt]
    unfold heightRate
    rw [inner_ambientField (by rw [hs]; norm_num), hs, outerWeight_of_ge (by norm_num),
      deriv_plateau_one, hlev, one_mul, mul_one]
    rw [hlev] at hfirst
    nlinarith [mul_pos hw hbz, mul_nonneg hr.le hfirst]

/-- The height increases along the field except at the edges of the band and at the zeros. -/
theorem mfderiv_height_field_pos (p : ClosedBall 3) (hedge : ‖p.val‖ = 1 → p.val 2 ^ 2 ≠ 1 / 2)
    (h0 : field p ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field p)) := by
  have hf := contDiffAt_ambientHeight p.norm_val_le
  have hz : ambientField p.val ≠ 0 := fun h => h0 <| by
    apply (ClosedBall.bijective_mvfderiv_val p).1
    rw [mvfderiv_val_field, h, map_zero]
  have h1 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field p)) =
      fderiv ℝ ambientHeight p.val (ambientField p.val) := by
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (ambientHeight ∘ (ClosedBall.val : ClosedBall 3 → _)) p (field p) = _
    rw [mfderiv_comp p (hf.contMDiffAt.mdifferentiableAt (by simp))
      ((ClosedBall.contMDiff_val p).mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) ambientHeight p.val
      (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p (field p)) = _
    rw [mfderiv_eq_fderiv, mvfderiv_val_field]
    rfl
  rw [h1]
  have hc : HasDerivAt (fun t : ℝ => p.val + t • ambientField p.val) (ambientField p.val) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ambientField p.val)).const_add p.val
  have h2 := hasDerivAt_ambientHeight (c := fun t : ℝ => p.val + t • ambientField p.val)
    (t := 0) (by simpa using hc) (by simpa using p.norm_val_le)
  have h3 : HasDerivAt (fun t : ℝ => ambientHeight (p.val + t • ambientField p.val))
      (fderiv ℝ ambientHeight p.val (ambientField p.val)) 0 :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  rw [h3.unique h2]
  simp only [zero_smul, add_zero]
  exact div_pos (heightRate_pos p.norm_val_le hz hedge) (pow_pos (defects_pos p.norm_val_le) 2)

end Sutured.Stabilised
