/-
The trajectories of the stabilised ball that join its zeros to the surface.
-/
import Canon.Sutured.Models.Stabilised.Gradient
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The discs of the two zeros

The ascending disc of the zero of index one lies in the plane `y = 0` near the centre, where the
field is linear in suitable coordinates, and cuts the level in an oval.  The symmetry
`(x, y, z) ↦ (y, x, -z)` reverses the field and the level and exchanges the zeros, so the
descending disc of the other zero cuts the level in the image of that oval.

## Main results

* `Sutured.Stabilised.exists_tendsto_lowerPoint_iff`,
  `Sutured.Stabilised.exists_tendsto_upperPoint_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (contDiff_coord)

/-! ### Integral curves -/

theorem mdifferentiableWithinAt_of_val {c : ℝ → ClosedBall 3} {s : Set ℝ} {t : ℝ} {v : Space}
    (h : HasDerivWithinAt (fun r => (c r).val) v s t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s t := by
  obtain ⟨U, hU, hU'⟩ : ∃ U : Space ≃ₗᵢ[ℝ] Space,
      chartAt (EuclideanHalfSpace 3) (c t) = ClosedBall.chart U ∧
        U (c t).val ≠ ClosedBall.pole 3 := by
    rw [ClosedBall.chartAt_eq]
    by_cases hp : (c t).val = ClosedBall.pole 3
    · exact ⟨LinearIsometryEquiv.neg ℝ, if_pos hp,
        by simpa [hp] using ClosedBall.neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, if_neg hp, by simpa using hp⟩
  have hc : ContinuousWithinAt c s t :=
    ClosedBall.isEmbedding_val.isInducing.continuousWithinAt_iff.2 h.continuousWithinAt
  rw [mdifferentiableWithinAt_iff_target]
  refine ⟨hc, ?_⟩
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
  have hd := ((ContDiffAt.inversion (c := fun _ => ClosedBall.pole 3) (R := fun _ => Real.sqrt 2)
    (n := (1 : ℕ∞)) contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU').differentiableAt
      (by simp)).comp_differentiableWithinAt t h.differentiableWithinAt
  refine hd.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hc.preimage_mem_nhdsWithin ((ClosedBall.chart U).open_source.mem_nhds hU')]
      with r hr
    simp only [Function.comp_apply, extChartAt_coe, hU, modelWithCornersEuclideanHalfSpace_toFun]
    exact ClosedBall.val_chart_apply U hr
  · simp only [Function.comp_apply, extChartAt_coe, hU, modelWithCornersEuclideanHalfSpace_toFun]
    exact ClosedBall.val_chart_apply U hU'

/-- On a set with unique derivatives the integral curves of the field are the curves moving with
it in space. -/
theorem isMIntegralCurveOn_iff {c : ℝ → ClosedBall 3} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsMIntegralCurveOn c field s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun r => (c r).val) (ambientField (c t).val) s t := by
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (((ClosedBall.contMDiff_val (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).comp_hasMFDerivWithinAt t h
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    show mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Space) (c t) ((1 : ℝ) • field (c t)) =
      (1 : ℝ) • ambientField (c t).val
    rw [one_smul, one_smul, mvfderiv_val_field]
  · have hm := (mdifferentiableWithinAt_of_val h).hasMFDerivWithinAt
    have h1 := (((ClosedBall.contMDiff_val (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).comp_hasMFDerivWithinAt t hm
    obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ →L[ℝ] Space, HasFDerivWithinAt (fun r => (c r).val) L s t ∧
        L 1 = mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Space) (c t)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) c s t (1 : ℝ)) :=
      ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1, rfl⟩
    have h2 := (hL.hasDerivWithinAt.derivWithin (hs t ht)).symm.trans (h.derivWithin (hs t ht))
    refine hm.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show _ = (1 : ℝ) • field (c t)
    rw [one_smul]
    apply (ClosedBall.bijective_mvfderiv_val (c t)).1
    rw [mvfderiv_val_field]
    exact hL1.symm.trans h2

/-! ### The symmetry -/

/-- The symmetry `(x, y, z) ↦ (y, x, -z)`. -/
def swapFlip : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 1, u 0, -u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r u => by ext i; fin_cases i <;> simp }

theorem swapFlip_apply (u : Space) : swapFlip u = !₂[u 1, u 0, -u 2] := rfl

theorem swapFlip_swapFlip (u : Space) : swapFlip (swapFlip u) = u := by
  ext i; fin_cases i <;> simp [swapFlip_apply]

theorem norm_swapFlip (u : Space) : ‖swapFlip u‖ = ‖u‖ := by
  simp [swapFlip_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm (u 1 ^ 2)]

theorem coord_swapFlip (u : Space) : coord (swapFlip u) = swapFlip (coord u) := by
  rw [coord, coord, map_smul]

theorem axisSq_swapFlip (u : Space) : axisSq (swapFlip u) = axisSq u := by
  show u 1 ^ 2 + u 0 ^ 2 = u 0 ^ 2 + u 1 ^ 2
  exact add_comm _ _

theorem saddleFun_swapFlip (u : Space) : saddleFun (swapFlip u) = -saddleFun u := by
  simp [saddleFun, swapFlip_apply]

theorem coreField_swapFlip (u : Space) : coreField (swapFlip u) = -swapFlip (coreField u) := by
  have hw : coreWeight (swapFlip u) = coreWeight u := by
    rw [coreWeight, coreWeight, axisSq_swapFlip, show swapFlip u 2 = -u 2 from rfl, neg_sq]
  have hv : vertical (swapFlip u) = vertical u := by
    rw [vertical, vertical, axisSq_swapFlip, show swapFlip u 2 = -u 2 from rfl, dip_neg]
  ext i
  simp only [coreField, hw, hv]
  fin_cases i <;> simp [swapFlip_apply]

theorem bend_swapFlip (u : Space) : bend (swapFlip u) = -bend u := by
  simp only [bend, axisSq_swapFlip, saddleFun_swapFlip]
  simp [swapFlip_apply, dipIntegral_neg]
  ring

theorem level_swapFlip (u : Space) : level (swapFlip u) = -level u := by
  rw [level, level, norm_swapFlip, coord_swapFlip, bend_swapFlip]
  simp [swapFlip_apply]
  ring

theorem ambientField_swapFlip (u : Space) :
    ambientField (swapFlip u) = -swapFlip (ambientField u) := by
  have hw : Sutured.Test.radialWeight (swapFlip u) = Sutured.Test.radialWeight u := by
    simp [Sutured.Test.radialWeight, swapFlip_apply]
  rw [ambientField, ambientField, norm_swapFlip, coord_swapFlip, coreField_swapFlip, hw,
    map_sub, map_smul, map_smul, smul_neg, show swapFlip u 2 = -u 2 from rfl]
  simp only [mul_neg, neg_smul]
  abel

theorem swapFlip_lowerPoint : swapFlip lowerPoint.val = upperPoint.val := by
  ext i; fin_cases i <;> simp [swapFlip_apply, lowerPoint, upperPoint, axisPoint]

/-! ### Facts near the centre -/

/-- Below `-ε` and above `ε` the field rises. -/
theorem ambientField_two_pos_of_sq {u : Space} (h1 : ‖u‖ ≤ 1) (hz : scale ^ 2 < u 2 ^ 2) :
    0 < ambientField u 2 := by
  rcases le_or_gt (1 / 16) (‖u‖ ^ 2) with h | h
  · exact ambientField_two_pos h h1
  · rw [ambientField_of_le (by linarith)]
    refine mul_pos (speed_pos _) (vertical_pos ?_)
    rw [coord_apply, div_pow, one_lt_div (pow_pos scale_pos 2)]
    exact hz

/-- The level does not decrease along the field. -/
theorem levelRate_nonneg {u : Space} (h1 : ‖u‖ ≤ 1) : 0 ≤ levelRate u := by
  by_cases h0 : ambientField u = 0
  · obtain ⟨a, b, c⟩ := (ambientField_eq_zero_iff h1).1 h0
    rw [levelRate_of_small]
    · exact mul_nonneg (speed_pos _).le (vertical_add_bendRate_nonneg _)
    · rw [norm_sq_eq_coords, axisSq, a, b, c]
      linarith [twenty_five_mul_sq_scale_lt, sq_nonneg scale]
  · exact (levelRate_pos h1 h0).le

/-- The equation of the level in the plane `y = 0` of the model. -/
theorem level_of_small {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 16) (hy : u 1 = 0) :
    level u = scale * (coord u 2 - nearWeight (axisSq (coord u)) * dipIntegral (coord u 2) +
      steepness * (coord u 0 ^ 2 / (1 + coord u 0 ^ 2))) := by
  have h1 : coord u 1 = 0 := by simp [coord_apply, hy]
  rw [level_of_le h, bend]
  simp only [saddleFun, axisSq, h1, ne_eq, two_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero]
  ring

/-- In the plane `y = 0` above `-ε` the points below the level are near the centre. -/
theorem bounds_of_level_nonpos {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 16) (hy : u 1 = 0)
    (hz : -1 ≤ coord u 2) (hl : level u ≤ 0) :
    coord u 2 ^ 2 ≤ 3 ∧ coord u 0 ^ 2 ≤ 1 / 50 ∧ ‖u‖ ^ 2 ≤ 1 / 64 := by
  rw [level_of_small h hy] at hl
  have hl' := nonpos_of_mul_nonpos_right hl scale_pos
  set x := coord u 0
  set t := x ^ 2 / (1 + x ^ 2)
  have hm := thousand_le_steepness
  have ht : 0 ≤ t := by positivity
  have hN := nearWeight_mem (axisSq (coord u))
  have hH := abs_le.1 (abs_dipIntegral_le (coord u 2))
  have h1 : steepness * t ≤ 10 := by nlinarith [hN.1, hN.2]
  have hx : x ^ 2 ≤ 1 / 50 := by
    have ht' : t ≤ 1 / 100 := by nlinarith
    have := (div_le_iff₀ (by positivity)).1 ht'
    linarith
  have hy' : coord u 1 = 0 := by simp [coord_apply, hy]
  have hr : axisSq (coord u) = x ^ 2 := by simp [axisSq, hy', x]
  have hz' : coord u 2 ^ 2 ≤ 3 := by
    by_contra hc
    rw [not_le] at hc
    have h3 : Real.sqrt 3 < coord u 2 := by
      rcases le_or_gt (coord u 2) (Real.sqrt 3) with h' | h'
      · exfalso
        rcases le_or_gt 0 (coord u 2) with h0 | h0
        · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        · nlinarith
      · exact h'
    have := dipIntegral_le h3.le
    rw [nearWeight_of_le (by rw [hr]; linarith), one_mul] at hl'
    nlinarith
  refine ⟨hz', hx, ?_⟩
  have := coord_radius u
  rw [hr, eq_div_iff (pow_ne_zero 2 scale_pos.ne')] at this
  nlinarith [twenty_five_mul_sq_scale_lt, sq_nonneg scale]

/-- The oval where the ascending disc meets the level. -/
def lowerOval : Set Space :=
  {u | u 1 = 0 ∧ coord u 2 ∈ Icc 0 (Real.sqrt 3) ∧ coord u 0 ^ 2 ≤ 1 ∧ level u = 0}

/-! ### Necessity -/

theorem mem_lowerOval_of_tendsto {c : ℝ → ClosedBall 3}
    (hc : IsMIntegralCurveOn c field (Iic 0)) (hl : level (c 0).val = 0)
    (hlim : Tendsto c atBot (𝓝 lowerPoint)) : (c 0).val ∈ lowerOval := by
  set g := fun t => (c t).val with hg
  have hd : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt g (ambientField (g t)) (Iic 0) t :=
    (isMIntegralCurveOn_iff (uniqueDiffOn_Iic (0 : ℝ))).1 hc
  have hn : ∀ t, ‖g t‖ ≤ 1 := fun t => (c t).norm_val_le
  have hgc : ContinuousOn g (Iic 0) := fun t ht => (hd t ht).continuousWithinAt
  have hcoord : ∀ i, ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun r => g r i) (ambientField (g t) i) (Iic 0) t := fun i t ht =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have hglim : Tendsto g atBot (𝓝 (axisPoint 1)) := (ClosedBall.continuous_val.tendsto _).comp hlim
  have hev : ∀ᶠ t in atBot, g t ∈ zeroSource 1 :=
    hglim.eventually ((zeroHomeomorph 1 (by norm_num)).open_source.mem_nhds
      (axisPoint_mem (by norm_num)))
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 hev
  set T := min T₀ 0
  have hT : ∀ t ≤ T, g t ∈ zeroSource 1 := fun t ht => hT₀ t (ht.trans (min_le_left _ _))
  have hT0 : T ≤ 0 := min_le_right _ _
  -- the second coordinate vanishes near the zero
  have hy1 : ∀ t ≤ T, g t 1 = 0 := by
    intro t ht
    have hk : ∀ r ∈ Iic T, HasDerivWithinAt (fun r => g r 1 * Real.exp r) 0 (Iic T) r := by
      intro r hr
      refine (((hcoord 1 r (le_trans hr hT0)).mono (Iic_subset_Iic.2 hT0)).mul
        (Real.hasDerivAt_exp r).hasDerivWithinAt).congr_deriv ?_
      rw [ambientField_of_mem (by norm_num) (hT r hr)]
      simp [coord_apply, mul_div_cancel₀ _ scale_pos.ne']
    have hlim0 : Tendsto (fun r => g r 1 * Real.exp r) atBot (𝓝 (0 * 0)) :=
      (((contDiff_coord 1).continuous.tendsto _).comp hglim).mul Real.tendsto_exp_atBot
        |>.congr' (Eventually.of_forall fun _ => rfl) |> fun h => by simpa [axisPoint] using h
    have hconst : ∀ r ≤ T, g r 1 * Real.exp r = g t 1 * Real.exp t := fun r hr => by
      have := (convex_Iic T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hk
        (fun _ _ => norm_zero.le) (mem_Iic.2 ht) (mem_Iic.2 hr)
      simpa [sub_eq_zero] using this
    have := tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr'
      ((eventually_le_atBot T).mono fun r hr => (hconst r hr).symm))
    rw [mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (Real.exp_pos t).ne'
  -- and then everywhere
  have hy : ∀ t ∈ Iic (0 : ℝ), g t 1 = 0 := by
    intro t ht
    rcases le_total t T with h' | h'
    · exact hy1 t h'
    set a : Space → ℝ := fun u => -(speed (‖u‖ ^ 2) * coreWeight (coord u) / scale) -
      outerWeight (‖u‖ ^ 2) * Sutured.Test.radialWeight u * u 2
    have ha : ∀ u, ambientField u 1 = a u * u 1 := fun u => by
      simp [ambientField, coreField, a, coord_apply]
      field_simp
    have hac : Continuous a := by
      refine (((?_ : Continuous fun u : Space => speed (‖u‖ ^ 2)).mul
        (contDiff_coreWeight.continuous.comp contDiff_coord'.continuous)).div_const scale).neg.sub
          ?_
      · exact continuous_const.add (continuous_const.mul
          (Real.smoothTransition.continuous.comp (((continuous_norm.pow 2).sub
            continuous_const).mul continuous_const)))
      · refine (((Real.smoothTransition.continuous.comp (((continuous_norm.pow 2).sub
          continuous_const).mul continuous_const))).mul ?_).mul (contDiff_coord 2).continuous
        exact continuous_const.sub (expNegInvGlue.contDiff.continuous (n := 0) |>.comp
          (((contDiff_coord 2).continuous.pow 2).sub continuous_const))
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := T) (b := (0 : ℝ))).exists_bound_of_continuousOn
      (hac.comp_continuousOn (hgc.mono Icc_subset_Iic_self))
    have hmono : AntitoneOn (fun r => g r 1 ^ 2 * Real.exp (-(2 * K) * r)) (Icc T 0) := by
      have hsub : Icc T (0 : ℝ) ⊆ Iic 0 := Icc_subset_Iic_self
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun r => (2 * (a (g r) - K)) * (g r 1 ^ 2 * Real.exp (-(2 * K) * r)))
        (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_
      · exact ((((contDiff_coord 1).continuous.comp_continuousOn hgc).mono hsub).pow 2 |>.mul
          (Continuous.continuousOn (by fun_prop))) r hr
      · have hr' : r ∈ Icc T (0 : ℝ) := interior_subset hr
        refine ((((hcoord 1 r hr'.2).mono (interior_subset.trans hsub)).pow 2).mul
          ((hasDerivAt_id r).const_mul (-(2 * K))).exp.hasDerivWithinAt).congr_deriv ?_
        rw [ha]
        simp
        ring
      · have hb : |a (g r)| ≤ K := hK r (interior_subset hr)
        have := (abs_le.1 hb).2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [this]) (by positivity)
    have h := hmono (left_mem_Icc.2 hT0) ⟨h', ht⟩ h'
    simp only [hy1 T le_rfl, ne_eq, two_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
    have h2 : 0 < Real.exp (-(2 * K) * t) := Real.exp_pos _
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
      (nonpos_of_mul_nonpos_left h h2) (sq_nonneg _))
  -- the height is at least `-ε`
  have hz : ∀ t ∈ Iic (0 : ℝ), -scale ≤ g t 2 := by
    intro t ht
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rcases le_total t T with h' | h'
    · have h1 := (hT t h').2.1
      rw [one_mul, coord_apply, lt_div_iff₀ scale_pos] at h1
      linarith [scale_pos]
    have hstart : -g T 2 ≤ scale + δ := by
      have h1 := (hT T le_rfl).2.1
      rw [one_mul, coord_apply, lt_div_iff₀ scale_pos] at h1
      linarith [scale_pos]
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun r => -g r 2)
      (f' := fun r => -ambientField (g r) 2) (B := fun _ => scale + δ) (B' := fun _ => 0)
      (a := T) (b := 0)
      (((contDiff_coord 2).continuous.comp_continuousOn hgc).mono Icc_subset_Iic_self).neg
      (fun r hr => ((hcoord 2 r hr.2.le).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) Icc_subset_Iic_self)).neg)
      hstart (fun r => hasDerivAt_const r _)
      (fun r hr he => by
        have he' : g r 2 = -(scale + δ) := by linarith
        have h2 : scale ^ 2 < g r 2 ^ 2 := by rw [he']; nlinarith [scale_pos]
        linarith [ambientField_two_pos_of_sq (hn r) h2])
      ⟨h', ht⟩
    linarith
  have hlev : ∀ t ∈ Iic (0 : ℝ), level (g t) ≤ 0 := by
    intro t ht
    have hm : MonotoneOn (fun r => level (g r)) (Iic 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) (f' := fun r => levelRate (g r))
        (fun r hr => (hasDerivWithinAt_level (hd r hr)).continuousWithinAt)
        (fun r hr => (hasDerivWithinAt_level (hd r (interior_subset hr))).mono interior_subset)
        (fun r _ => levelRate_nonneg (hn r))
    exact (hm ht self_mem_Iic ht).trans_eq hl
  have hb : ∀ t ∈ Iic (0 : ℝ), ‖g t‖ ^ 2 ≤ 1 / 16 → ‖g t‖ ^ 2 ≤ 1 / 64 := fun t ht h =>
    (bounds_of_level_nonpos h (hy t ht) (by
      rw [coord_apply, le_div_iff₀ scale_pos]; linarith [hz t ht]) (hlev t ht)).2.2
  have hsmall : ‖g 0‖ ^ 2 ≤ 1 / 16 := by
    by_contra hcon
    rw [not_le] at hcon
    have hTs : ‖g T‖ ^ 2 < 1 / 32 := by
      linarith [norm_sq_lt_of_mem (by norm_num) (hT T le_rfl), twenty_five_mul_sq_scale_lt,
        sq_nonneg scale]
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hT0
      ((hgc.mono Icc_subset_Iic_self).norm.pow 2)
      (show (1 / 32 : ℝ) ∈ Icc (‖g T‖ ^ 2) (‖g 0‖ ^ 2) from ⟨hTs.le, by linarith⟩)
    have he' : ‖g r‖ ^ 2 = 1 / 32 := he
    linarith [hb r hr.2 (by linarith)]
  obtain ⟨hz2, hx2, -⟩ := bounds_of_level_nonpos hsmall (hy 0 self_mem_Iic) (by
    rw [coord_apply, le_div_iff₀ scale_pos]; linarith [hz 0 self_mem_Iic]) hl.le
  refine ⟨hy 0 self_mem_Iic, ⟨?_, Real.le_sqrt_of_sq_le hz2⟩, by linarith, hl⟩
  have h := hl
  rw [level_of_small hsmall (hy 0 self_mem_Iic), mul_eq_zero, or_iff_right scale_pos.ne',
    nearWeight_of_le (by simp [axisSq, coord_apply, hy 0 self_mem_Iic]; simpa [coord_apply] using
      (show coord (g 0) 0 ^ 2 ≤ 1 by linarith)),
    dipIntegral_of_sq_le (by linarith)] at h
  by_contra hneg
  rw [not_le] at hneg
  have ht : 0 ≤ steepness * (coord (g 0) 0 ^ 2 / (1 + coord (g 0) 0 ^ 2)) :=
    mul_nonneg (by linarith [thousand_le_steepness]) (by positivity)
  nlinarith [mul_neg_of_neg_of_pos hneg
    (show 0 < 3 - coord (g 0) 2 ^ 2 by
      nlinarith [show -1 ≤ coord (g 0) 2 by
        rw [coord_apply, le_div_iff₀ scale_pos]; linarith [hz 0 self_mem_Iic]])]

/-! ### Sufficiency -/

theorem exists_tendsto_of_mem_lowerOval {p : ClosedBall 3} (hp : p.val ∈ lowerOval) :
    ∃ c : ℝ → ClosedBall 3, IsMIntegralCurveOn c field (Iic 0) ∧ c 0 = p ∧
      Tendsto c atBot (𝓝 lowerPoint) := by
  obtain ⟨hy, ⟨hz0, hz3⟩, hx, -⟩ := hp
  set x := coord p.val 0
  set z := coord p.val 2
  have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left] <;> norm_num
  set ζ := (z - 1) / (z + 1)
  have hζ1 : -1 ≤ ζ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hζ2 : ζ ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  set g : ℝ → Space := fun t =>
    scale • !₂[x * Real.exp t, 0, (1 + ζ * Real.exp t) / (1 - ζ * Real.exp t)]
  have hrange : ∀ t : ℝ, t ≤ 0 → -1 ≤ ζ * Real.exp t ∧ ζ * Real.exp t ≤ 1 / 3 := fun t ht => by
    have h1 := Real.exp_le_one_iff.2 ht
    have h2 := Real.exp_pos t
    constructor <;> nlinarith
  have hcore : ∀ t : ℝ, t ≤ 0 → coord (g t) = !₂[x * Real.exp t, 0,
      (1 + ζ * Real.exp t) / (1 - ζ * Real.exp t)] := fun t _ => by
    rw [coord, inv_smul_smul₀ scale_pos.ne']
  have hZ : ∀ t : ℝ, t ≤ 0 → ((1 + ζ * Real.exp t) / (1 - ζ * Real.exp t)) ^ 2 ≤ 4 ∧
      (x * Real.exp t) ^ 2 ≤ 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := hrange t ht
    refine ⟨?_, ?_⟩
    · rw [div_pow, div_le_iff₀ (by nlinarith)]
      nlinarith
    · rw [mul_pow]
      exact mul_le_one₀ hx (sq_nonneg _) (by nlinarith [Real.exp_pos t, Real.exp_le_one_iff.2 ht])
  have hnorm : ∀ t : ℝ, t ≤ 0 → ‖g t‖ ^ 2 ≤ 1 / 32 := fun t ht => by
    have h := coord_radius (g t)
    rw [hcore t ht] at h
    simp [axisSq] at h
    rw [eq_div_iff (pow_ne_zero 2 scale_pos.ne')] at h
    nlinarith [hZ t ht, twenty_five_mul_sq_scale_lt, sq_nonneg scale]
  classical
  let c : ℝ → ClosedBall 3 := fun t =>
    if h : t ≤ 0 then ClosedBall.mk (g t) (by nlinarith [hnorm t h, norm_nonneg (g t)])
    else lowerPoint
  have hcv : ∀ t : ℝ, t ≤ 0 → (c t).val = g t := fun t ht => by simp [c, ht]
  refine ⟨c, (isMIntegralCurveOn_iff (uniqueDiffOn_Iic (0 : ℝ))).2 fun t ht => ?_, ClosedBall.ext ?_,
    ?_⟩
  · refine (HasDerivAt.hasDerivWithinAt ?_).congr (fun r hr => hcv r hr) (hcv t ht)
    rw [hcv t ht, ambientField_of_small (hnorm t ht)]
    refine HasDerivAt.const_smul scale ?_
    obtain ⟨h1, h2⟩ := hrange t ht
    have hden : 1 - ζ * Real.exp t ≠ 0 := by linarith
    refine Sutured.Test.hasDerivAt_euclidean fun i => ?_
    rw [hcore t ht, coreField, coreWeight_of_le, vertical_of_le]
    · fin_cases i
      · simpa using (Real.hasDerivAt_exp t).const_mul x
      · simpa using hasDerivAt_const t (0 : ℝ)
      · refine ((((Real.hasDerivAt_exp t).const_mul ζ).const_add 1).div
          (((Real.hasDerivAt_exp t).const_mul ζ).const_sub 1) hden).congr_deriv ?_
        simp
        field_simp
        ring
    · simp only [axisSq, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, two_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact (hZ t ht).2
    · simpa using (hZ t ht).1
    · simp [axisSq]
      linarith [(hZ t ht).1, (hZ t ht).2]
  · rw [hcv 0 le_rfl]
    have hζ' : (1 + ζ) / (1 - ζ) = z := by
      have hz1 : z + 1 ≠ 0 := by linarith
      simp only [ζ]
      field_simp
      ring
    ext i
    fin_cases i <;> simp [g, hζ', x, z, coord_apply, hy,
      mul_div_cancel₀ _ scale_pos.ne']
  · rw [ClosedBall.isEmbedding_val.tendsto_nhds_iff]
    have he := Real.tendsto_exp_atBot
    have h3 : Tendsto (fun t => (1 + ζ * Real.exp t) / (1 - ζ * Real.exp t)) atBot (𝓝 1) := by
      simpa [Pi.div_def] using
        ((he.const_mul ζ).const_add 1).div ((he.const_mul ζ).const_sub 1) (by simp)
    have hlim : Tendsto g atBot (𝓝 (scale • !₂[0, 0, 1])) := by
      refine Tendsto.const_smul ?_ scale
      refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.2 fun i => ?_)
      fin_cases i
      · simpa using he.const_mul x
      · simp
      · simpa using h3
    have hval : lowerPoint.val = scale • !₂[0, 0, 1] := by
      ext i; fin_cases i <;> simp [lowerPoint, axisPoint]
    rw [hval]
    exact hlim.congr' ((eventually_le_atBot 0).mono fun t ht => (hcv t ht).symm)

/-- The ascending disc of the zero of index one cuts the level in the oval. -/
theorem exists_tendsto_lowerPoint_iff (p : ClosedBall 3) (hl : level p.val = 0) :
    (∃ c : ℝ → ClosedBall 3, IsMIntegralCurveOn c field (Iic 0) ∧ c 0 = p ∧
      Tendsto c atBot (𝓝 lowerPoint)) ↔ p.val ∈ lowerOval :=
  ⟨fun ⟨_, hc, h0, hlim⟩ => h0 ▸ mem_lowerOval_of_tendsto hc (by rw [h0]; exact hl) hlim,
    exists_tendsto_of_mem_lowerOval⟩

/-- The symmetry on the ball. -/
def ballSwap (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (swapFlip p.val) (by rw [norm_swapFlip]; exact p.norm_val_le)

theorem ballSwap_ballSwap (p : ClosedBall 3) : ballSwap (ballSwap p) = p :=
  ClosedBall.ext (swapFlip_swapFlip _)

theorem continuous_ballSwap : Continuous ballSwap :=
  Continuous.subtype_mk (swapFlip.continuous.comp ClosedBall.continuous_val) _

theorem ballSwap_lowerPoint : ballSwap lowerPoint = upperPoint :=
  ClosedBall.ext swapFlip_lowerPoint

/-- The symmetry turns trajectories round. -/
theorem isMIntegralCurveOn_ballSwap {c : ℝ → ClosedBall 3} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hs' : UniqueDiffOn ℝ (Neg.neg ⁻¹' s)) (hc : IsMIntegralCurveOn c field s) :
    IsMIntegralCurveOn (fun t => ballSwap (c (-t))) field (Neg.neg ⁻¹' s) := by
  refine (isMIntegralCurveOn_iff hs').2 fun t ht => ?_
  have h1 := ((isMIntegralCurveOn_iff hs).1 hc (-t) ht).scomp (x := t)
    ((hasDerivAt_neg t).hasDerivWithinAt (s := Neg.neg ⁻¹' s)) (mapsTo_preimage _ _)
  refine (swapFlip.hasFDerivAt.comp_hasDerivWithinAt t h1).congr_deriv ?_
  rw [neg_one_smul, map_neg]
  show -swapFlip (ambientField (c (-t)).val) = ambientField (swapFlip (c (-t)).val)
  rw [ambientField_swapFlip]

/-- The descending disc of the zero of index two cuts the level in the image of the oval. -/
theorem exists_tendsto_upperPoint_iff (p : ClosedBall 3) (hl : level p.val = 0) :
    (∃ c : ℝ → ClosedBall 3, IsMIntegralCurveOn c field (Ici 0) ∧ c 0 = p ∧
      Tendsto c atTop (𝓝 upperPoint)) ↔ swapFlip p.val ∈ lowerOval := by
  rw [show swapFlip p.val = (ballSwap p).val from rfl, ← exists_tendsto_lowerPoint_iff (ballSwap p)
    (by show level (swapFlip p.val) = 0; rw [level_swapFlip, hl, neg_zero])]
  have hI : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by simp
  have hJ : (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici 0 := by simp
  constructor
  · rintro ⟨c, hc, h0, hlim⟩
    refine ⟨fun t => ballSwap (c (-t)), ?_, by simp [h0], ?_⟩
    · have := isMIntegralCurveOn_ballSwap (uniqueDiffOn_Ici (0 : ℝ))
        (by rw [hI]; exact uniqueDiffOn_Iic (0 : ℝ)) hc
      rwa [hI] at this
    · have h := (continuous_ballSwap.tendsto upperPoint).comp (hlim.comp tendsto_neg_atBot_atTop)
      rw [← ballSwap_lowerPoint, ballSwap_ballSwap] at h
      exact h
  · rintro ⟨c, hc, h0, hlim⟩
    refine ⟨fun t => ballSwap (c (-t)), ?_, by simp [h0, ballSwap_ballSwap], ?_⟩
    · have := isMIntegralCurveOn_ballSwap (uniqueDiffOn_Iic (0 : ℝ))
        (by rw [hJ]; exact uniqueDiffOn_Ici (0 : ℝ)) hc
      rwa [hJ] at this
    · have h := (continuous_ballSwap.tendsto lowerPoint).comp (hlim.comp tendsto_neg_atTop_atBot)
      rw [ballSwap_lowerPoint] at h
      exact h

end Sutured.Stabilised
