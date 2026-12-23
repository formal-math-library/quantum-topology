/-
The turning arcs on the axes of the two solid tori.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleLanes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegsRegular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PageOrder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SplitWindows
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Sheared

/-!
# The arcs on the axes

Near the face of a ball the axis of a solid torus, read in the slab, runs through the middle of a
quarter on a curve with one extremum of the height: in the signed cosine `z` of half the angle of
the axis its place is `arcPoint top z`.  The legs to the holes `1`, `2` follow it in both
directions through the extremum to the coupon of their column.

## Main definitions

* `BordismPresentation.ModularFunctor.arcPoint`: the curve.
* `BordismPresentation.ModularFunctor.axisDepth`: the cosine of half the angle along the axis.

## Main results

* `BordismPresentation.ModularFunctor.slabColeg_eq_arcPoint`, `slabLeg_eq_arcPoint`.
* `BordismPresentation.ModularFunctor.hasFrontFraming_slabColeg`, `hasFrontFraming_slabLeg`.
-/

open Set Filter RibbonGraphB
open DGGPR (sqRadius)
open scoped ContDiff Topology Manifold Real
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

section Curve

/-- The slope of the place with the depth `z` on an arc. -/
def arcSlope (z : ℝ) : ℝ :=
  slabSlope (-√(1 - z ^ 2)) z

/-- The logarithmic height of the place with the depth `z` on the lower arc (`top`), resp. the
upper one. -/
def arcLog (top : Bool) (z : ℝ) : ℝ :=
  (if top then 0 else Real.log 2) - outward top * (Real.log (1 - z ^ 2) / 2)

/-- The arc through the quarter with its extremum at the depth `0`. -/
def arcPoint (top : Bool) (z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + slabShrink (arcSlope z), 5 / 8 * (arcLog top z + 1 / 4))

variable {z : ℝ}

theorem arc_sq_le (hz : |z| ≤ 3 / 5) : z ^ 2 ≤ 9 / 25 ∧ 4 / 5 ≤ √(1 - z ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  exact ⟨by nlinarith, Real.le_sqrt_of_sq_le (by nlinarith)⟩

/-- The arc is in its quarter. -/
theorem arcPoint_mem (top : Bool) (hz : |z| ≤ 3 / 5) :
    (arcPoint top z).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨-, hw⟩ := arc_sq_le hz
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h := Real.le_sqrt_of_sq_le (show (7 / 5 : ℝ) ^ 2 ≤ 2 by norm_num)
  obtain ⟨g1, g2⟩ := slabShrink_mem (r := arcSlope z) (by
    rw [arcSlope, slabSlope]
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith)
  exact ⟨by simp only [arcPoint]; linarith, by simp only [arcPoint]; linarith⟩

/-- The velocity of the arc. -/
theorem hasDerivAt_arcPoint (top : Bool) (hz : |z| ≤ 3 / 5) :
    ∃ c > (0 : ℝ),
      HasDerivAt (arcPoint top) (0, c, 5 / 8 * (outward top * (z / (1 - z ^ 2)))) z := by
  obtain ⟨hz2, hw⟩ := arc_sq_le hz
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have hp : 0 < 1 - z ^ 2 := by linarith
  have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_id' z).pow 2).const_sub 1
  have hroot : HasDerivAt (fun s : ℝ => √(1 - s ^ 2)) (-(z / √(1 - z ^ 2))) z :=
    (hsq.sqrt hp.ne').congr_deriv (by field_simp)
  have h := Real.one_lt_sqrt_two
  have hden : (√2 - -√(1 - z ^ 2) - z) ≠ 0 := by linarith
  have hη := (((hasDerivAt_id' z).sub hroot.neg).div
    ((hroot.neg.const_sub (√2)).sub (hasDerivAt_id' z)) hden)
  obtain ⟨k, hk, hs⟩ := hasDerivAt_slabShrink (arcSlope z)
  have hη' : HasDerivAt arcSlope ((√2 * (√(1 - z ^ 2) - z) + 2) / √(1 - z ^ 2) /
      (√2 - -√(1 - z ^ 2) - z) ^ 2) z := by
    refine hη.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    have hw2 := Real.sq_sqrt hp.le
    set w := √(1 - z ^ 2)
    field_simp
    linear_combination 2 * hw2
  have hlog : HasDerivAt (arcLog top) (outward top * (z / (1 - z ^ 2))) z := by
    refine ((((hsq.log hp.ne').div_const 2).const_mul (outward top)).const_sub _).congr_deriv ?_
    field_simp
  have hpos : 0 < (√2 * (√(1 - z ^ 2) - z) + 2) / √(1 - z ^ 2) /
      (√2 - -√(1 - z ^ 2) - z) ^ 2 :=
    div_pos (div_pos (by nlinarith) (by linarith)) (pow_pos (by linarith) 2)
  refine ⟨_, mul_pos hk hpos, ?_⟩
  exact (hasDerivAt_const z (1 / 2 : ℝ)).prodMk (((hs.comp z hη').const_add (1 / 2 : ℝ)).prodMk
    ((hlog.add_const (1 / 4)).const_mul (5 / 8 : ℝ)))

/-- Along the arc the width grows. -/
theorem strictMonoOn_arcPoint (top : Bool) :
    StrictMonoOn (fun z => (arcPoint top z).2.1) (Icc (-(3 / 5)) (3 / 5)) := by
  have hd : ∀ z ∈ Icc (-(3 / 5) : ℝ) (3 / 5), ∃ c > (0 : ℝ),
      HasDerivAt (fun z => (arcPoint top z).2.1) c z := fun z hz => by
    obtain ⟨c, hc, h⟩ := hasDerivAt_arcPoint top (abs_le.2 hz)
    exact ⟨c, hc, (hasDerivAt_coords h).1⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z hz => (hd z hz).choose_spec.2.continuousAt.continuousWithinAt) fun z hz => ?_
  obtain ⟨c, hc, h⟩ := hd z (interior_subset hz)
  rw [h.deriv]
  exact hc

/-- The height goes off the extremum with the distance from it. -/
theorem arcPoint_height_lt (top : Bool) {z z' : ℝ} (h : |z| < |z'|) (hz' : |z'| ≤ 3 / 5) :
    0 < outward top * ((arcPoint top z').2.2 - (arcPoint top z).2.2) := by
  obtain ⟨hz2, -⟩ := arc_sq_le hz'
  have hl : Real.log (1 - z' ^ 2) < Real.log (1 - z ^ 2) :=
    Real.log_lt_log (by linarith) (by linarith [sq_lt_sq.2 h])
  cases top <;> simp [arcPoint, arcLog, outward] <;> linarith

theorem arcPoint_height_zero (top : Bool) :
    (arcPoint top 0).2.2 = 5 / 8 * ((if top then 0 else Real.log 2) + 1 / 4) := by
  simp [arcPoint, arcLog]

end Curve

section Depth

/-- The cosine of half the angle of the axis at the height `τ` of the shell. -/
def axisDepth (τ : ℝ) : ℝ :=
  Real.cos (axisAngle (axisRadius τ) / 2)

theorem axisDepth_eq_of_ge {τ : ℝ} (hτ : 3 / 16 ≤ τ) :
    axisAngle (axisRadius τ) = π * (1 - (1 - τ) / 64) ∧
      axisDepth τ = Real.sin (π * (1 - τ) / 128) := by
  have e : axisAngle (axisRadius τ) = π * (1 - (1 - τ) / 64) := by
    rw [axisRadius_eq_of_ge hτ, faceProfile, mul_div_cancel₀ _ (by positivity), axisAngle_column]
  refine ⟨e, ?_⟩
  rw [axisDepth, e, show π * (1 - (1 - τ) / 64) / 2 = π / 2 - π * (1 - τ) / 128 by ring,
    Real.cos_pi_div_two_sub]

theorem strictMonoOn_axisRadius : StrictMonoOn axisRadius (Icc 0 (9 / 8)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hs => (differentiableAt_axisRadius hs.1).continuousAt.continuousWithinAt)
    fun _ hs => deriv_axisRadius_pos (interior_subset hs).1

theorem axisAngle_radius_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (9 / 8)) :
    0 < axisRadius τ ∧ axisAngle (axisRadius τ) ∈ Ioo 0 (2 * π) := by
  have hR : 0 < axisRadius τ := shellRadius_pos (by simp [unitDirs]) hτ.1
  refine ⟨hR, axisAngle_zero ▸ strictMono_axisAngle hR, ?_⟩
  have h := strictMono_axisAngle.monotone
    (strictMonoOn_axisRadius.monotoneOn hτ (right_mem_Icc.2 (by norm_num)) hτ.2)
  rw [(axisDepth_eq_of_ge (τ := 9 / 8) (by norm_num)).1] at h
  linarith [Real.pi_pos]

/-- Along the axis the cosine of half the angle falls. -/
theorem exists_hasDerivAt_axisDepth {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (9 / 8)) :
    ∃ d < (0 : ℝ), HasDerivAt axisDepth d τ := by
  obtain ⟨-, h1, h2⟩ := axisAngle_radius_mem hτ
  have hd := deriv_axisRadius_pos hτ.1
  refine ⟨_, ?_, ((hasDerivAt_axisAngle
    (differentiableAt_axisRadius hτ.1).hasDerivAt).div_const 2).cos⟩
  have := bandWidth_pos
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith))) (by positivity)

theorem strictAntiOn_axisDepth : StrictAntiOn axisDepth (Icc 0 (9 / 8)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (exists_hasDerivAt_axisDepth hs).choose_spec.2.continuousAt.continuousWithinAt)
    fun s hs => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_axisDepth (interior_subset hs)
      rw [h.deriv]
      exact hd

theorem axisDepth_one : axisDepth 1 = 0 := by
  simp [(axisDepth_eq_of_ge (τ := 1) (by norm_num)).2]

theorem axisDepth_eighth : 3 / 5 < axisDepth (1 / 8) := by
  have hR : axisRadius (1 / 8) = 9 / 64 := by
    rw [axisRadius, shellRadius, smoothStep_of_le (by norm_num) le_rfl]
    norm_num
  have h := abs_le.1 (abs_axisAngle_le (9 / 64))
  rw [abs_of_pos (show (0 : ℝ) < 9 / 64 by norm_num)] at h
  have hb : (axisAngle (9 / 64) / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  rw [axisDepth, hR]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := axisAngle (9 / 64) / 2)]

/-- The height of the shell from which the axis is on the arc. -/
theorem exists_axisDepth_eq {w : ℝ} (hw : w ∈ Ioo (1 / 50 : ℝ) (3 / 5)) :
    ∃ τ ∈ Ioo (1 / 8 : ℝ) (3 / 4), axisDepth τ = w := by
  have hc : ContinuousOn axisDepth (Icc (1 / 8) (3 / 4)) := fun s hs =>
    (exists_hasDerivAt_axisDepth ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ).choose_spec.2.continuousAt.continuousWithinAt
  refine intermediate_value_Ioo' (by norm_num) hc ⟨?_, hw.2.trans axisDepth_eighth⟩
  rw [(axisDepth_eq_of_ge (τ := 3 / 4) (by norm_num)).2]
  refine lt_of_le_of_lt (Real.sin_le (by positivity)) ?_
  linarith [Real.pi_lt_d2, hw.1]

/-- Beyond such a height the cosine is small. -/
theorem abs_axisDepth_le {τ₀ τ : ℝ} (h0 : τ₀ ∈ Ioo (1 / 8 : ℝ) (3 / 4))
    (hw : axisDepth τ₀ ≤ 3 / 5) (hτ : τ ∈ Icc τ₀ (9 / 8)) : |axisDepth τ| ≤ 3 / 5 := by
  have hmem : τ ∈ Icc (0 : ℝ) (9 / 8) := ⟨by linarith [h0.1, hτ.1], hτ.2⟩
  refine abs_le.2 ⟨?_, (strictAntiOn_axisDepth.antitoneOn ⟨by linarith [h0.1], by linarith [h0.2]⟩
    hmem hτ.1).trans hw⟩
  refine le_trans ?_ (strictAntiOn_axisDepth.antitoneOn hmem (right_mem_Icc.2 (by norm_num)) hτ.2)
  rw [(axisDepth_eq_of_ge (τ := 9 / 8) (by norm_num)).2,
    show π * (1 - 9 / 8) / 128 = -(π / 1024) by ring, Real.sin_neg]
  linarith [Real.sin_le_one (π / 1024), Real.sin_le (show 0 ≤ π / 1024 by positivity),
    Real.pi_lt_d2]

end Depth

section Points

variable {σ R θ w : ℝ}

/-- The cosine and the sine of the angle of either half of the axis in the depth. -/
theorem axisAngle_half (hσ : σ = 1 ∨ σ = -1) (hR : axisAngle R ∈ Ioo 0 (2 * π))
    (hw : σ * Real.cos (axisAngle R / 2) = w) :
    Real.cos (axisAngle (σ * R)) ≠ 1 ∧ Real.cos (axisAngle (σ * R)) = 2 * w ^ 2 - 1 ∧
      ∃ s > (0 : ℝ), Real.sin (axisAngle (σ * R)) = s * w := by
  have hs : 0 < Real.sin (axisAngle R / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hR.1]) (by linarith [hR.2])
  have hsq := Real.sin_sq_add_cos_sq (axisAngle R / 2)
  have e2 : w ^ 2 = Real.cos (axisAngle R / 2) ^ 2 := by
    rw [← hw]
    rcases hσ with rfl | rfl <;> ring
  have hc : Real.cos (axisAngle (σ * R)) = 2 * w ^ 2 - 1 := by
    have h := Real.cos_two_mul (axisAngle R / 2)
    rw [show 2 * (axisAngle R / 2) = axisAngle R by ring] at h
    rcases hσ with rfl | rfl <;> simp [axisAngle_neg, h, e2]
  refine ⟨by nlinarith, hc, 2 * Real.sin (axisAngle R / 2), by positivity, ?_⟩
  have h := Real.sin_two_mul (axisAngle R / 2)
  rw [show 2 * (axisAngle R / 2) = axisAngle R by ring] at h
  rw [← hw]
  rcases hσ with rfl | rfl <;> simp [axisAngle_neg, h]

/-- On the arcs the logarithm is off the band of the crossings. -/
theorem arcLog_mem (hz : |w| ≤ 3 / 5) :
    arcLog true w ∈ Icc (0 : ℝ) (crossingHeight - 1 / 10) ∧
      arcLog false w ∈ Icc (crossingHeight + 1 / 10) (7 / 10) := by
  obtain ⟨hz2, -⟩ := arc_sq_le hz
  have hlo : Real.log (1 - w ^ 2) ≤ 0 := Real.log_nonpos (by linarith) (by nlinarith)
  have h5 : Real.log (5 / 4) ≤ 246 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
    norm_num
  have hhi : -(2 * Real.log (5 / 4)) ≤ Real.log (1 - w ^ 2) := by
    rw [show 2 * Real.log (5 / 4) = Real.log ((5 / 4) ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num; linarith)
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  simp only [arcLog, outward, crossingHeight, mem_Icc, if_true, Bool.false_eq_true, if_false,
    zero_sub]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The axis of the exchanged solid torus is on the lower arc.** -/
theorem slabCoord_swap_axis_arc (hσ : σ = 1 ∨ σ = -1) (hR : axisAngle R ∈ Ioo 0 (2 * π))
    (hw : σ * Real.cos (axisAngle R / 2) = w) (hz : |w| ≤ 3 / 5) :
    let x := Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * R))
    slabCoord x = arcPoint true w ∧ sphereLog x = arcLog true w ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  intro x
  obtain ⟨hne, hc, s, hs, hsin⟩ := axisAngle_half hσ hR hw
  obtain ⟨hY, hZ, hneg⟩ := axisY_zero_neg hne
  obtain ⟨hz2, -⟩ := arc_sq_le hz
  have hsq : axisSquare (0, σ * R) = 4 * (1 - w ^ 2) := by
    rw [axisSquare, hY, hZ]
    linear_combination Real.sin_sq_add_cos_sq (axisAngle (σ * R)) - 2 * hc
  have hA : 0 < axisSquare (0, σ * R) := by linarith
  have hL : sphereLog x = arcLog true w := by
    show logRadius _ = _
    rw [pictureCoords_swap_axis hA, (logRadius_flip_axis hA).2, hsq, Real.log_sqrt (by linarith),
      Real.log_mul four_ne_zero (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    simp [arcLog, outward]
    ring
  obtain ⟨⟨hl0, hl1⟩, -⟩ := arcLog_mem hz
  have hmem : sphereLog x ∈ Icc (0 : ℝ) 1 :=
    ⟨hL ▸ hl0, by linarith [crossingHeight_bounds.2]⟩
  have hexp : 1 / Real.exp (sphereLog x) = √(1 - w ^ 2) := by
    rw [hL, one_div, ← Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    simp [arcLog, outward]
    ring
  refine ⟨?_, hL, ?_⟩
  · set σ' : ℝ := if 0 ≤ w then 1 else -1
    have hσ' : σ' * |w| = w := by
      simp only [σ']
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]; ring
    refine (slabCoord_swap_axis_middle (σ := σ') hne ?_ hmem).trans ?_
    · rw [hsin, abs_mul, abs_of_pos hs, mul_left_comm, hσ']
    · change slabPlace (sphereLog x) (secondPlace σ' (sphereLog x)) = _
      rw [secondPlace_of_band (Or.inl (hL ▸ hl1)), secondDepth, hexp,
        Real.sq_sqrt (by linarith), sub_sub_cancel, Real.sqrt_sq_eq_abs, hσ', hL]
      simp [slabPlace, arcPoint, arcSlope, slabShrink]
  · have hw' := pictureCoords_swap_axis_zero hne
    have hne' : pictureCoords x ≠ 0 := fun e => by
      have := congrArg (fun v => v.2.1) (hw'.symm.trans e)
      norm_num at this
    exact (regular_middle (swap_axis_fst_ne_one hA) rfl hne'
      ⟨le_trans (by norm_num) hmem.1, hmem.2⟩
      (turned_lt_of_nonpos hne' (by rw [hw']; norm_num) _)).2

/-- **The axis of the first solid torus is on the upper arc.** -/
theorem slabCoord_axis_arc (hσ : σ = 1 ∨ σ = -1) (hR : axisAngle R ∈ Ioo 0 (2 * π))
    (hw : σ * Real.cos (axisAngle R / 2) = w) (hz : |w| ≤ 3 / 5) :
    let x := solidPoint (0, 0, σ * R)
    slabCoord x = arcPoint false w ∧ sphereLog x = arcLog false w ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  intro x
  obtain ⟨hne, hc, s, hs, hsin⟩ := axisAngle_half hσ hR hw
  obtain ⟨hY, hZ, hneg⟩ := axisY_zero_neg hne
  obtain ⟨hz2, -⟩ := arc_sq_le hz
  have hsq : axisY (0, σ * R) ^ 2 + axisZ (0, σ * R) ^ 2 = 4 * (1 - w ^ 2) := by
    rw [hY, hZ]
    linear_combination Real.sin_sq_add_cos_sq (axisAngle (σ * R)) - 2 * hc
  have hL : sphereLog x = arcLog false w := by
    show logRadius _ = _
    rw [pictureCoords_axis, (logRadius_axisPlane _ _).1, hsq, Real.log_sqrt (by linarith),
      Real.log_mul four_ne_zero (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    simp [arcLog, outward]
    ring
  obtain ⟨-, hl0, hl1⟩ := arcLog_mem hz
  have hmem : sphereLog x ∈ Icc (-(7 / 100) : ℝ) (7 / 10) :=
    ⟨by linarith [crossingHeight_bounds.1], hL ▸ hl1⟩
  have hexp : Real.exp (sphereLog x) / 2 = √(1 - w ^ 2) := by
    rw [hL, show arcLog false w = Real.log 2 + Real.log (1 - w ^ 2) / 2 by simp [arcLog, outward],
      Real.exp_add, Real.exp_log two_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    ring_nf
  refine ⟨?_, hL, ?_⟩
  · set σ' : ℝ := if 0 ≤ w then 1 else -1
    have hσ' : σ' * |w| = w := by
      simp only [σ']
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]; ring
    refine (slabCoord_axis_middle (σ := σ') hne ?_ hmem).trans ?_
    · rw [hsin, abs_mul, abs_of_pos hs, mul_left_comm, hσ']
    · change slabPlace (sphereLog x) (firstPlace σ' (sphereLog x)) = _
      rw [firstPlace_of_band (Or.inr (hL ▸ hl0)), firstDepth, hexp,
        Real.sq_sqrt (by linarith), sub_sub_cancel, Real.sqrt_sq_eq_abs, hσ', hL]
      simp [slabPlace, arcPoint, arcSlope, slabShrink]
  · have hne' : pictureCoords x ≠ 0 := by
      rw [pictureCoords_axis]
      exact (axisPlane_ne_zero (by rw [hsq]; linarith)).1
    exact (regular_middle (solidPoint_axis_fst_ne_one _ _) rfl hne'
      ⟨hmem.1, hmem.2.trans (by norm_num)⟩
      (turned_lt_of_nonpos hne' (by rw [pictureCoords_axis]; show axisY _ ≤ 0; linarith) _)).2

end Points

section Framing

/-- A move across the page at a point of the axis is level and to the front, up to a move along
the axis. -/
theorem deriv_across_axis {G : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p : ℝ → ℝ} {q : ℝ → ℝ × ℝ × ℝ} {p' c z t : ℝ} {D : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ (fun v => slabCoord (G v)) (0, 0, p t)) (hp : HasDerivAt p p' t)
    (hp' : p' ≠ 0) (hq₀ : q (1 / 2) = (0, 0, p t)) (hq : HasDerivAt q (0, -c, z) (1 / 2))
    (hD : HasDerivAt (fun s => slabCoord (G (0, s, p t))) D 0) (hD2 : D.2.1 = 0)
    (hD3 : D.2.2 = 0) :
    HasDerivAt (fun a => slabCoord (G (q a))) ((-c * D.1) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      (z / p') • deriv (fun r => slabCoord (G (0, 0, p r))) t) (1 / 2) := by
  set F := fun v => slabCoord (G v)
  set A := fderiv ℝ F (0, 0, p t)
  have hA : A (0, 1, 0) = D := by
    have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), s, p t)) (0, 1, 0) 0 :=
      (hasDerivAt_const 0 0).prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (p t)))
    exact HasDerivAt.unique (f := fun s : ℝ => F (0, s, p t))
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (l := F) hG.hasFDerivAt hline rfl) hD
  have hV : HasDerivAt (fun r => slabCoord (G (0, 0, p r))) (p' • A (0, 0, 1)) t := by
    refine (HasFDerivAt.comp_hasDerivAt t (l := F) hG.hasFDerivAt
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hp))).congr_deriv ?_
    rw [← map_smul]
    simp [A]
  refine (HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) (l := F) hG.hasFDerivAt hq
    hq₀.symm).congr_deriv ?_
  rw [show ((0, -c, z) : ℝ × ℝ × ℝ) = (-c) • (0, 1, 0) + z • (0, 0, 1) by simp, map_add, map_smul,
    map_smul, hA, hV.deriv, smul_smul, div_mul_cancel₀ _ hp']
  congr 1
  ext <;> simp [hD2, hD3]

variable {k : ℕ}

/-- **A coleg to the hole `1` or `2` near the column is on the lower arc.** -/
theorem slabColeg_eq_arcPoint (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Icc (-(9 / 8) : ℝ) (-(1 / 16))) (hz : |axisDepth (-t)| ≤ 3 / 5) :
    slabColeg k t = arcPoint true (axisSide k * axisDepth (-t)) := by
  have hmem : -t ∈ Icc (0 : ℝ) (9 / 8) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [slabColeg, hopfColeg_axis hk ht.2]
  exact (slabCoord_swap_axis_arc (w := axisSide k * axisDepth (-t))
    (axisSide_cases k) (axisAngle_radius_mem hmem).2 rfl (by
    rcases axisSide_cases k with h | h <;> simpa [h] using hz)).1

/-- **A leg to the hole `1` or `2` near the column is on the upper arc.** -/
theorem slabLeg_eq_arcPoint (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Icc (17 / 16 : ℝ) (17 / 8)) (hz : |axisDepth (t - 1)| ≤ 3 / 5) :
    slabLeg k t = arcPoint false (axisSide k * axisDepth (t - 1)) := by
  have hmem : t - 1 ∈ Icc (0 : ℝ) (9 / 8) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [slabLeg, hopfLeg_axis hk ht.1]
  exact (slabCoord_axis_arc (w := axisSide k * axisDepth (t - 1))
    (axisSide_cases k) (axisAngle_radius_mem hmem).2 rfl (by
    rcases axisSide_cases k with h | h <;> simpa [h] using hz)).1

/-- **Colegs on the arc are framed to the front.** -/
theorem hasFrontFraming_slabColeg (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ico (-(13 / 12) : ℝ) (-(1 / 16))) (hz : |axisDepth (-t)| ≤ 3 / 5) :
    HasFrontFraming (slabColeg k) (slabColegFraming k) t := by
  have hmem : -t ∈ Icc (0 : ℝ) (9 / 8) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hσ := axisSide_cases k
  have hR := (axisAngle_radius_mem hmem).2
  have hw : |axisSide k * axisDepth (-t)| ≤ 3 / 5 := by
    rcases hσ with h | h <;> simpa [h] using hz
  obtain ⟨-, hL, hsm⟩ := slabCoord_swap_axis_arc (w := axisSide k * axisDepth (-t)) hσ hR rfl hw
  obtain ⟨hne, -⟩ := axisAngle_half hσ hR rfl
  obtain ⟨⟨hl0, hl1⟩, -⟩ := arcLog_mem hw
  have hmL : sphereLog (Manifold.sphereEquiv swapTori
      (solidPoint (0, 0, axisSide k * axisRadius (-t)))) ∈ Icc (0 : ℝ) 1 :=
    ⟨hL ▸ hl0, by rw [hL]; linarith [crossingHeight_bounds.2]⟩
  obtain ⟨D, hD, hD3, hD1, hD2⟩ := hasDerivAt_slabCoord_swap_axis hne hmL
  have hlow : logRadius (pictureCoords (Manifold.sphereEquiv swapTori
      (solidPoint (0, 0, axisSide k * axisRadius (-t))))) ≤ crossingHeight - 1 / 10 := by
    rw [show logRadius _ = arcLog true _ from hL]; exact hl1
  replace hD2 := hD2 (by
    rw [one_div (Real.exp _), (crossingTurn_of_le hlow).2]
    simp)
  have h1t : (17 : ℝ) / 16 ≤ 1 - t := by linarith [ht.2]
  obtain ⟨c, hc, z, hq⟩ := hasDerivAt_hopfSpace_axis_page isSupportedFamily_turnedMotion hk h1t
  have hp := (hasDerivAt_axisRadius_neg (show t ≤ 0 by linarith [ht.2])).const_mul (axisSide k)
  have hp' : axisSide k * -deriv axisRadius (-t) ≠ 0 := by
    have := deriv_axisRadius_pos hmem.1
    rcases hσ with h | h <;> rw [h] <;> intro e <;> linarith
  have hd := deriv_across_axis (G := fun v => Manifold.sphereEquiv swapTori (solidPoint v))
    (p := fun s => axisSide k * axisRadius (-s)) (t := t)
    ((contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := slabCoord)
      (0, 0, axisSide k * axisRadius (-t)) hsm (swap_contMDiff _))).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    hp hp' (q := fun a => hopfSpace turnedMotion (a, holePlace k, 1 - t))
    (by rw [hopfSpace_side isSupportedFamily_turnedMotion hk h1t, show 1 - t - 1 = -t by ring])
    hq hD hD2 hD3
  have hev : (fun r => slabCoord (Manifold.sphereEquiv swapTori
      (solidPoint (0, 0, axisSide k * axisRadius (-r))))) =ᶠ[𝓝 t] slabColeg k :=
    (gt_mem_nhds ht.2).mono fun r hr => by
      rw [slabColeg, hopfColeg_axis hk hr.le]
  rw [hev.deriv_eq] at hd
  have hk3 : k < 3 := by rcases hk with rfl | rfl <;> norm_num
  have hdiff := differentiableAt_slabCoord_hopfCochart ⟨k, hk3⟩ t ⟨ht.1, by linarith [ht.2]⟩
  rw [colegPath_of_le k (by linarith [ht.2])] at hdiff
  have e := fderiv_across hdiff hd
  rw [← colegPath_of_le k (by linarith [ht.2])] at e
  exact ⟨-c * D.1, mul_pos_of_neg_of_neg (neg_lt_zero.2 hc) hD1, _, e⟩

/-- **Legs on the arc are framed to the front.** -/
theorem hasFrontFraming_slabLeg (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioc (17 / 16 : ℝ) (25 / 12)) (hz : |axisDepth (t - 1)| ≤ 3 / 5) :
    HasFrontFraming (slabLeg k) (slabLegFraming k) t := by
  have hmem : t - 1 ∈ Icc (0 : ℝ) (9 / 8) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hσ := axisSide_cases k
  have hR := (axisAngle_radius_mem hmem).2
  have hw : |axisSide k * axisDepth (t - 1)| ≤ 3 / 5 := by
    rcases hσ with h | h <;> simpa [h] using hz
  obtain ⟨-, hL, hsm⟩ := slabCoord_axis_arc (w := axisSide k * axisDepth (t - 1)) hσ hR rfl hw
  obtain ⟨hne, -⟩ := axisAngle_half hσ hR rfl
  obtain ⟨-, hl0, hl1⟩ := arcLog_mem hw
  have hmL : sphereLog (solidPoint (0, 0, axisSide k * axisRadius (t - 1))) ∈
      Icc (-(7 / 100) : ℝ) (7 / 10) :=
    ⟨by rw [hL]; linarith [crossingHeight_bounds.1], hL ▸ hl1⟩
  obtain ⟨D, hD, hD3, hD1, hD2⟩ := hasDerivAt_slabCoord_axis hne hmL
  have hhigh : crossingHeight + 1 / 10 ≤ logRadius (pictureCoords
      (solidPoint (0, 0, axisSide k * axisRadius (t - 1)))) := by
    rw [show logRadius _ = arcLog false _ from hL]; exact hl0
  replace hD2 := hD2 (by
    rw [(crossingTurn_of_ge hhigh).1]
    simp)
  obtain ⟨c, hc, z, hq⟩ :=
    hasDerivAt_hopfSpace_axis_page isSupportedFamily_holeMotion hk ht.1.le
  have hp := (hasDerivAt_axisRadius_shift (show 1 ≤ t by linarith [ht.1])).const_mul (axisSide k)
  have hp' : axisSide k * deriv axisRadius (t - 1) ≠ 0 := by
    have := deriv_axisRadius_pos hmem.1
    rcases hσ with h | h <;> rw [h] <;> intro e <;> linarith
  have hd := deriv_across_axis (G := solidPoint)
    (p := fun s => axisSide k * axisRadius (s - 1)) (t := t)
    ((contMDiffAt_iff_contDiffAt.1 (hsm.comp (0, 0, axisSide k * axisRadius (t - 1))
      (contMDiff_solidPoint _))).differentiableAt
      (by simp))
    hp hp' (q := fun a => hopfSpace holeMotion (a, holePlace k, t))
    (by rw [hopfSpace_side isSupportedFamily_holeMotion hk ht.1.le]) hq hD hD2 hD3
  have hev : (fun r => slabCoord (solidPoint (0, 0, axisSide k * axisRadius (r - 1)))) =ᶠ[𝓝 t]
      slabLeg k :=
    (lt_mem_nhds ht.1).mono fun r hr => by
      rw [slabLeg, hopfLeg_axis hk hr.le]
  rw [hev.deriv_eq] at hd
  have hk3 : k < 3 := by rcases hk with rfl | rfl <;> norm_num
  have hdiff := differentiableAt_slabCoord_hopfChart ⟨k, hk3⟩ t ⟨by linarith [ht.1], ht.2⟩
  rw [legPath_of_ge k (by linarith [ht.1])] at hdiff
  have e := fderiv_across hdiff hd
  rw [← legPath_of_ge k (by linarith [ht.1])] at e
  exact ⟨-c * D.1, mul_pos_of_neg_of_neg (neg_lt_zero.2 hc) hD1, _, e⟩

end Framing

end BordismPresentation.ModularFunctor

end
