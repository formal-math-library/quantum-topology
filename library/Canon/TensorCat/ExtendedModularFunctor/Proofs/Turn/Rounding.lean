/-
The motion of space along the turning curve.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.RibbonGraph.Boundary
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Profile

/-!
# Turning a coupon round on its line

The line through the middle of the cube is moved onto the turning curve through curves which are
injective and regular, with a frame that turns a small square round the middle into the opposite
one.  The extension of isotopies of germs gives a diffeomorphism of space, supported in the open
cube, which does this.

## Main definitions

* `BordismPresentation.ModularFunctor.turnMotion`: the motion of a neighbourhood of the line.
* `BordismPresentation.ModularFunctor.middleSquare ε`: the small square round its middle.

## Main results

* `BordismPresentation.ModularFunctor.exists_turnRounding`: the diffeomorphism.
-/

open Set Filter Function RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The height of the curve of the stage `s`. -/
def stageHeight (s t : ℝ) : ℝ :=
  t + s * (turnHeight (turnTime t) - t)

/-- The place of the curve of the stage `s`, before the shear. -/
def stagePlace (s t : ℝ) : ℝ :=
  1 / 2 + s * (turnPlace (turnTime t) - 1 / 2) + s * (1 - s) * turnTilt t

/-- The velocity of the height of the stage `s`. -/
def stageHeightVel (s t : ℝ) : ℝ :=
  1 + s * (deriv (turnHeight ∘ turnTime) t - 1)

/-- The velocity of the place of the stage `s`. -/
def stagePlaceVel (s t : ℝ) : ℝ :=
  s * deriv (turnPlace ∘ turnTime) t + s * (1 - s) * deriv turnTilt t

/-- The shear of the stage `s`, which shifts the lines above the coupon. -/
def turnShear (s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 - s / 4 * turnStep (8 * p.2.2 - 3), p.2.2)

/-- The motion of the stage `s` near the line: along the line to the curve of the stage, across
it along the normal of this curve. -/
def turnMotion (s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  turnShear s (p.1, stagePlace s p.2.2 + (p.2.1 - 1 / 2) * stageHeightVel s p.2.2,
    stageHeight s p.2.2 - (p.2.1 - 1 / 2) * stagePlaceVel s p.2.2)

/-- The velocity of the height. -/
theorem hasDerivAt_stageHeight (s t : ℝ) :
    HasDerivAt (stageHeight s) (stageHeightVel s t) t :=
  (hasDerivAt_id t).add ((((contDiff_turnHeight.comp contDiff_turnTime).differentiable
    (by simp) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul s)

/-- The velocity of the place. -/
theorem hasDerivAt_stagePlace (s t : ℝ) : HasDerivAt (stagePlace s) (stagePlaceVel s t) t :=
  (((((contDiff_turnPlace.comp contDiff_turnTime).differentiable (by simp) t).hasDerivAt.sub_const
    (1 / 2)).const_mul s).const_add (1 / 2)).add
    (((contDiff_turnTilt.differentiable (by simp) t).hasDerivAt).const_mul (s * (1 - s)))

/-- The shear is injective. -/
theorem injective_turnShear (s : ℝ) : Injective (turnShear s) := fun p q h => by
  simp only [turnShear, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h3] at h2
  exact Prod.ext h1 (Prod.ext (by linarith) h3)

/-- The motion is smooth. -/
theorem contDiff_turnMotion : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => turnMotion z.1 z.2 := by
  have hH : ContDiff ℝ ∞ (turnHeight ∘ turnTime) := contDiff_turnHeight.comp contDiff_turnTime
  have hP : ContDiff ℝ ∞ (turnPlace ∘ turnTime) := contDiff_turnPlace.comp contDiff_turnTime
  have := (contDiff_infty_iff_deriv.1 hH).2
  have := (contDiff_infty_iff_deriv.1 hP).2
  have := (contDiff_infty_iff_deriv.1 contDiff_turnTilt).2
  have := contDiff_turnStep
  have := contDiff_turnTilt
  have := contDiff_turnTime
  have := contDiff_turnHeight
  have := contDiff_turnPlace
  unfold turnMotion turnShear stagePlace stageHeight stagePlaceVel stageHeightVel
  fun_prop

/-- The motion starts at the identity. -/
theorem turnMotion_zero (p : ℝ × ℝ × ℝ) : turnMotion 0 p = p := by
  simp [turnMotion, turnShear, stagePlace, stageHeight, stagePlaceVel, stageHeightVel]

/-- Near the ends the motion is the identity. -/
theorem turnMotion_end (s : ℝ) {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1 / 32 ∨ 31 / 32 < p.2.2) :
    turnMotion s p = p := by
  have key : ∀ t : ℝ, t < 1 / 32 ∨ 31 / 32 < t → turnTilt t = 0 ∧
      turnHeight (turnTime t) = t ∧ turnPlace (turnTime t) - 1 / 2 =
        1 / 4 * turnStep (8 * t - 3) := by
    intro t ht
    rcases ht with ht | ht
    · refine ⟨?_, ?_, ?_⟩
      · rw [turnTilt, plateau_eq_zero (by norm_num) (Or.inl (by linarith)), mul_zero]
      · rw [turnTime_of_le (by linarith), turnHeight_of_le (by linarith)]
      · rw [turnTime_of_le (by linarith), turnPlace]
        rw [turnStep_of_le (by linarith), turnStep_of_le (by linarith),
          turnStep_of_le (by linarith),
          turnStep_of_le (by linarith), turnStep_of_le (by linarith)]
        ring
    · refine ⟨?_, ?_, ?_⟩
      · rw [turnTilt, plateau_eq_zero (by norm_num) (Or.inr (by linarith)), mul_zero]
      · rw [turnTime_of_ge (by linarith), turnHeight_of_ge (by linarith)]
        ring
      · rw [turnTime_of_ge (by linarith), turnPlace]
        rw [turnStep_of_ge (by linarith), turnStep_of_ge (by linarith),
          turnStep_of_ge (by linarith),
          turnStep_of_ge (by linarith), turnStep_of_ge (by linarith)]
        ring
  obtain ⟨hk, hH, hP⟩ := key _ h
  have hnhd : ∀ᶠ t in 𝓝 p.2.2, t < 1 / 32 ∨ 31 / 32 < t := by
    rcases h with h | h
    · filter_upwards [Iio_mem_nhds h] with t ht using Or.inl ht
    · filter_upwards [Ioi_mem_nhds h] with t ht using Or.inr ht
  have d1 : deriv (turnHeight ∘ turnTime) p.2.2 = 1 := by
    exact (Filter.EventuallyEq.deriv_eq (f₁ := turnHeight ∘ turnTime) (f := id)
      (hnhd.mono fun t ht => (key t ht).2.1)).trans (deriv_id _)
  have d2 : deriv turnTilt p.2.2 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      (hnhd.mono fun t ht => (key t ht).1), deriv_const]
  have d3 : deriv (turnPlace ∘ turnTime) p.2.2 = 0 := by
    have hc : turnPlace ∘ turnTime =ᶠ[𝓝 p.2.2]
        fun _ => 1 / 2 + 1 / 4 * turnStep (8 * p.2.2 - 3) := by
      rcases h with h | h
      · filter_upwards [Iio_mem_nhds h] with t ht
        have e := (key t (Or.inl ht)).2.2
        rw [turnStep_of_le (by linarith [mem_Iio.1 ht])] at e ⊢
        simp only [comp_apply]
        linarith
      · filter_upwards [Ioi_mem_nhds h] with t ht
        have e := (key t (Or.inr ht)).2.2
        rw [turnStep_of_ge (by linarith [mem_Ioi.1 ht])] at e ⊢
        simp only [comp_apply]
        linarith
    rw [hc.deriv_eq, deriv_const]
  simp only [turnMotion, turnShear, stagePlace, stageHeight, stagePlaceVel, stageHeightVel, d1, d2,
    d3, hk, hH, hP]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring_nf

/-- **The curves of the stages are injective.** -/
theorem stage_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (hT : stageHeight s t = stageHeight s t') (hY : stagePlace s t = stagePlace s t') : t = t' := by
  wlog htt : t < t' generalizing t t'
  · rcases eq_or_lt_of_le (not_lt.1 htt) with h | h
    · exact h.symm
    · exact (this hT.symm hY.symm h).symm
  exfalso
  simp only [stageHeight, stagePlace] at hT hY
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · linarith
  have hle : turnHeight (turnTime t') ≤ turnHeight (turnTime t) := by
    by_contra hc
    nlinarith [mul_pos hs0 (sub_pos.2 (not_le.1 hc)),
      mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 htt).le]
  obtain ⟨hb, hk⟩ := mem_span_of_le htt hle
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · -- on the curve itself equal heights and places force one parameter
    have hb' : turnPlace (turnTime t) = turnPlace (turnTime t') := by linarith
    exact (turnPlace_lt_of_turnHeight_eq (strictMono_turnTime htt) (by linarith)).ne hb'
  · nlinarith [mul_pos (mul_pos hs0 (sub_pos.2 hs1)) (sub_pos.2 hk),
      mul_nonneg hs0.le (sub_nonneg.2 hb)]

/-- **The curves of the stages are regular.** -/
theorem stage_regular {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    stageHeightVel s t ≠ 0 ∨ stagePlaceVel s t ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [stageHeightVel, stagePlaceVel] at h1 h2
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · norm_num at h1
  have hle : deriv (turnHeight ∘ turnTime) t ≤ 0 := by
    by_contra hc
    nlinarith [mul_pos hs0 (not_le.1 hc), hs.2]
  have hk := deriv_turnTilt (turnTime_mem_of_deriv_le hle).2
  have hb := deriv_turnPlace_comp_nonneg hle
  rw [hk] at h2
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · have := deriv_turnPlace_comp_pos (t := t) (by linarith)
    linarith
  · nlinarith [mul_pos hs0 (sub_pos.2 hs1), mul_nonneg hs0.le hb]

/-- **The differential of the motion on the line is bijective.** -/
theorem bijective_fderiv_turnMotion {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 = 1 / 2) : Bijective (fderiv ℝ (turnMotion s) p) := by
  let π₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hw : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 - 1 / 2) π₂ p :=
    π₂.hasFDerivAt.sub_const _
  have hh : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) π₃ p := π₃.hasFDerivAt
  have hH : ContDiff ℝ ∞ (turnHeight ∘ turnTime) := contDiff_turnHeight.comp contDiff_turnTime
  have hP : ContDiff ℝ ∞ (turnPlace ∘ turnTime) := contDiff_turnPlace.comp contDiff_turnTime
  have c1 : ContDiff ℝ ∞ (stageHeightVel s) := by
    have := (contDiff_infty_iff_deriv.1 hH).2
    unfold stageHeightVel
    fun_prop
  have c2 : ContDiff ℝ ∞ (stagePlaceVel s) := by
    have := (contDiff_infty_iff_deriv.1 hP).2
    have := (contDiff_infty_iff_deriv.1 contDiff_turnTilt).2
    unfold stagePlaceVel
    fun_prop
  set a := stageHeightVel s p.2.2 with ha
  set b := stagePlaceVel s p.2.2 with hb
  obtain ⟨L₁, hL₁⟩ := ((c1.differentiable (by simp) p.2.2).comp p hh.differentiableAt)
  obtain ⟨L₂, hL₂⟩ := ((c2.differentiable (by simp) p.2.2).comp p hh.differentiableAt)
  have hY : HasFDerivAt
      (fun q : ℝ × ℝ × ℝ => stagePlace s q.2.2 + (q.2.1 - 1 / 2) * stageHeightVel s q.2.2)
      (b • π₃ + a • π₂) p := by
    refine (((hasDerivAt_stagePlace s p.2.2).comp_hasFDerivAt p hh).add
      (hw.mul hL₁)).congr_fderiv ?_
    ext <;> simp [hp, a, b]
  have hT : HasFDerivAt
      (fun q : ℝ × ℝ × ℝ => stageHeight s q.2.2 - (q.2.1 - 1 / 2) * stagePlaceVel s q.2.2)
      (a • π₃ - b • π₂) p := by
    refine (((hasDerivAt_stageHeight s p.2.2).comp_hasFDerivAt p hh).sub
      (hw.mul hL₂)).congr_fderiv ?_
    ext <;> simp [hp, a, b]
  have hg := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk (hY.prodMk hT) (x := p)
  let c : ℝ := s / 4 * (deriv turnStep (8 * (stageHeight s p.2.2) - 3) * 8)
  have hS : HasFDerivAt (turnShear s)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((π₂ - c • π₃).prod π₃))
      (p.1, stagePlace s p.2.2 + (p.2.1 - 1 / 2) * a,
        stageHeight s p.2.2 - (p.2.1 - 1 / 2) * b) := by
    have hd : HasDerivAt (fun t : ℝ => s / 4 * turnStep (8 * t - 3)) c (stageHeight s p.2.2) :=
      ((((contDiff_turnStep.differentiable (by simp)) _).hasDerivAt.comp _
        (((hasDerivAt_id _).const_mul (8 : ℝ)).sub_const 3)).const_mul (s / 4)).congr_deriv
        (by simp [c])
    refine (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk
      ((π₂.hasFDerivAt.sub ?_).prodMk π₃.hasFDerivAt)
    refine hd.comp_hasFDerivAt_of_eq _ π₃.hasFDerivAt ?_
    simp [hp]
  have hF : HasFDerivAt (turnMotion s) _ p := hS.comp p hg
  have hinj : Injective (fderiv ℝ (turnMotion s) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hF.fderiv] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      add_apply, smul_apply, π₂, π₃, smul_eq_mul,
      Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have h4 : b * v.2.2 + a * v.2.1 = 0 := by
      rw [h3, mul_zero, sub_zero] at h2
      exact h2
    have hab : 0 < a * a + b * b := by
      rcases stage_regular hs p.2.2 with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]
    have hu : v.2.1 = 0 := (mul_eq_zero.1 (show (a * a + b * b) * v.2.1 = 0 by
      linear_combination a * h4 - b * h3)).resolve_left hab.ne'
    have hv : v.2.2 = 0 := (mul_eq_zero.1 (show (a * a + b * b) * v.2.2 = 0 by
      linear_combination b * h4 + a * h3)).resolve_left hab.ne'
    exact Prod.ext h1 (Prod.ext hu hv)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The height of the turning curve stays in the cube. -/
theorem turnHeight_mem {v : ℝ} (h : v ∈ Ioo (0 : ℝ) (7 / 4)) : turnHeight v ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rcases le_total v (9 / 16) with hv | hv
    · have := strictMonoOn_turnHeight_left (mem_Iic.2 (by norm_num : (0 : ℝ) ≤ 9 / 16))
        (mem_Iic.2 hv) h.1
      rwa [turnHeight_of_le (by norm_num)] at this
    · linarith [le_turnHeight hv]
  · rcases le_total v (15 / 16) with hv | hv
    · linarith [turnHeight_le hv]
    · have := strictMonoOn_turnHeight_right (mem_Ici.2 hv)
        (mem_Ici.2 (by norm_num : (15 / 16 : ℝ) ≤ 7 / 4)) h.2
      rw [turnHeight_of_ge (v := 7 / 4) (by norm_num)] at this
      linarith

/-- The place of the turning curve keeps off the sides. -/
theorem turnPlace_mem (v : ℝ) : turnPlace v ∈ Icc (3 / 8 : ℝ) (7 / 8) := by
  have hm : Monotone turnStep := monotone_smoothStep (by norm_num)
  have h0 : ∀ x, 0 ≤ turnStep x := smoothStep_nonneg _ _
  have h1 : ∀ x, turnStep x ≤ 1 := smoothStep_le_one _ _
  have e1 := hm (show 8 * v - 4 ≤ 8 * v by linarith)
  have e2 := hm (show 8 * v - 11 ≤ 8 * v - 7 by linarith)
  have := h0 (8 * v - 11)
  have := h1 (8 * v)
  have := h0 (8 * v - 4)
  have := h0 (8 * v - 7)
  have := h1 (8 * v - 4)
  have := h1 (8 * v - 7)
  simp only [turnPlace, mem_Icc]
  constructor <;> linarith

/-- **The curves of the stages stay in the open cube.** -/
theorem turnMotion_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    turnMotion s (1 / 2, 1 / 2, t) ∈ openCube := by
  have hv : turnTime t ∈ Ioo (0 : ℝ) (7 / 4) := by
    constructor
    · have := strictMono_turnTime ht.1
      rwa [turnTime_of_le (by norm_num)] at this
    · have := strictMono_turnTime ht.2
      rw [turnTime_of_ge (t := 1) (by norm_num)] at this
      linarith
  obtain ⟨h1, h2⟩ := turnHeight_mem hv
  obtain ⟨b1, b2⟩ := turnPlace_mem (turnTime t)
  have k1 : |turnTilt t| ≤ 1 / 8 := by
    rw [turnTilt, abs_mul, abs_of_nonneg (plateau_nonneg _ _ _ _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (plateau_le_one _ _ _ _)).trans ?_
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  rw [abs_le] at k1
  have hS0 : ∀ x, 0 ≤ turnStep x := smoothStep_nonneg _ _
  have hS1 : ∀ x, turnStep x ≤ 1 := smoothStep_le_one _ _
  have e1 := mul_nonneg hs.1 (hS0 (8 * stageHeight s t - 3))
  have e2 := mul_le_mul_of_nonneg_left (hS1 (8 * stageHeight s t - 3)) hs.1
  have hs' : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  simp only [turnMotion, turnShear, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo,
    sub_self, zero_mul, add_zero, sub_zero]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp only [stagePlace]
    nlinarith [mul_le_mul_of_nonneg_left k1.1 hs', mul_le_mul_of_nonneg_left b1 hs.1, hs.1, hs.2]
  · simp only [stagePlace]
    nlinarith [mul_le_mul_of_nonneg_left k1.2 hs', mul_le_mul_of_nonneg_left b2 hs.1, hs.1, hs.2]
  all_goals
    simp only [stageHeight]
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · linarith [ht.1, ht.2]
  · nlinarith [mul_pos h0 h1, mul_nonneg (sub_nonneg.2 hs.2) ht.1.le]
  · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ht.2.le)]

/-- Near the middle the motion ends at the point reflection, moved under the coupon. -/
theorem turnMotion_one_middle {p : ℝ × ℝ × ℝ} (h : p.2.2 ∈ Ioo (7 / 16 : ℝ) (9 / 16)) :
    turnMotion 1 p = (p.1, 5 / 8 - (p.2.1 - 1 / 2), 5 / 16 - (p.2.2 - 1 / 2)) := by
  have key : ∀ t ∈ Ioo (7 / 16 : ℝ) (9 / 16),
      turnHeight (turnTime t) = 13 / 16 - t ∧ turnPlace (turnTime t) = 5 / 8 := by
    intro t ht
    rw [turnTime_middle ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      turnHeight_lower (by linarith [ht.1]), arcHeight_of_le (by linarith [ht.2]), turnPlace,
      turnStep_of_ge (s := 8 * (t + 5 / 16)) (by linarith [ht.1]),
      turnStep_of_ge (s := 8 * (t + 5 / 16) - 4) (by linarith [ht.1]),
      turnStep_of_le (s := 8 * (t + 5 / 16) - 7) (by linarith [ht.2]),
      turnStep_of_le (s := 8 * (t + 5 / 16) - 11) (by linarith [ht.2])]
    constructor <;> ring
  obtain ⟨hH, hP⟩ := key _ h
  have hn := Ioo_mem_nhds h.1 h.2
  have d1 : deriv (turnHeight ∘ turnTime) p.2.2 = -1 := by
    refine (Filter.EventuallyEq.deriv_eq (f₁ := turnHeight ∘ turnTime)
      (f := fun t : ℝ => 13 / 16 - t)
      (Filter.eventually_of_mem hn fun t ht => (key t ht).1)).trans ?_
    simp
  have d2 : deriv (turnPlace ∘ turnTime) p.2.2 = 0 := by
    refine (Filter.EventuallyEq.deriv_eq (f₁ := turnPlace ∘ turnTime)
      (f := fun _ : ℝ => (5 / 8 : ℝ))
      (Filter.eventually_of_mem hn fun t ht => (key t ht).2)).trans ?_
    simp
  simp only [turnMotion, turnShear, stagePlace, stageHeight, stagePlaceVel, stageHeightVel, d1, d2,
    hH, hP]
  rw [turnStep_of_le (by linarith [h.1])]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- The small square in the plane of the centres round the middle, of half width `ε`. -/
def middleSquare (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {1 / 2} ×ˢ Icc (1 / 2 - ε) (1 / 2 + ε) ×ˢ Icc (1 / 2 - ε) (1 / 2 + ε)

/-- **Turning round on the line.**  A diffeomorphism of space, supported in the open cube, is the
last stage of the motion near the line and a small square round its middle. -/
theorem exists_turnRounding :
    ∃ (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 64) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ x ∉ K, Θ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
          (fderiv ℝ Θ x (0, 0, 1))) ∧
        ∀ p ∈ ({1 / 2} : Set ℝ) ×ˢ ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∪ middleSquare ε,
          Θ =ᶠ[𝓝 p] turnMotion 1 := by
  set L : Set (ℝ × ℝ × ℝ) := {1 / 2} ×ˢ {1 / 2} ×ˢ Icc (0 : ℝ) 1 with hLdef
  have hLc : IsCompact L := isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  let F : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun z => (z.1, turnMotion z.1 z.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk contDiff_turnMotion
  have hFd : ∀ z : ℝ × ℝ × ℝ × ℝ, Bijective (fderiv ℝ (turnMotion z.1) z.2) →
      Bijective (fderiv ℝ F z) := fun z hz => by
    have h1 : HasFDerivAt (turnMotion z.1)
        ((fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ => turnMotion w.1 w.2) z).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) z.2 :=
      ((contDiff_turnMotion.differentiable (by simp) z).hasFDerivAt.comp z.2
        (f := fun q : ℝ × ℝ × ℝ => (z.1, q))
        (hasFDerivAt_prodMk_right z.1 z.2) :)
    have h2 : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        (fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ => turnMotion w.1 w.2) z)) z :=
      hasFDerivAt_fst.prodMk (contDiff_turnMotion.differentiable (by simp) z).hasFDerivAt
    have hinj : Injective (fderiv ℝ F z) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [h2.fderiv, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      obtain ⟨e1, e2⟩ := hv
      have e : fderiv ℝ (turnMotion z.1) z.2 v.2 = fderiv ℝ (turnMotion z.1) z.2 0 := by
        rw [map_zero, h1.fderiv, ContinuousLinearMap.comp_apply]
        exact (congrArg _ (show ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ) v.2 = v from
          Prod.ext (Eq.symm e1) rfl)).trans e2
      exact Prod.ext e1 (hz.1 e)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hder : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ L, Bijective (fderiv ℝ (turnMotion z.1) z.2) :=
    fun z hz => bijective_fderiv_turnMotion hz.1 hz.2.2.1
  have hinj : InjOn F (Icc (0 : ℝ) 1 ×ˢ L) := by
    rintro ⟨s, x, u, t⟩ ⟨hs, hx, hu, ht⟩ ⟨s', x', u', t'⟩ ⟨-, hx', hu', ht'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    simp only [mem_singleton_iff] at hx hu hx' hu'
    subst hx hu hx' hu'
    have e' := injective_turnShear s (by simpa [turnMotion] using e :
      turnShear s (1 / 2, stagePlace s t, stageHeight s t) =
        turnShear s (1 / 2, stagePlace s t', stageHeight s t'))
    simp only [Prod.mk.injEq, true_and] at e'
    rw [stage_injective hs e'.2 e'.1]
  obtain ⟨N, hN, hNinj⟩ := hinj.exists_mem_nhdsSet (isCompact_Icc.prod hLc)
    (fun z _ => hF.continuous.continuousAt) fun z hz => by
      obtain ⟨Φ, hzΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
        (I := 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun w => hF.contMDiff.contMDiffAt)
        (by rw [mfderiv_eq_fderiv]; exact hFd z (hder z hz))
      exact ⟨Φ.source, Φ.open_source.mem_nhds hzΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  let G : Set (ℝ × ℝ × ℝ × ℝ) := {z | Bijective (fderiv ℝ (turnMotion z.1) z.2)}
  have hGopen : IsOpen G := by
    have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => fderiv ℝ (turnMotion z.1) z.2 :=
      (ContDiff.fderiv (f := fun (w : ℝ × ℝ × ℝ × ℝ) q => turnMotion w.1 q) (g := Prod.snd)
        (n := 0) (m := 1) ((contDiff_turnMotion.comp (contDiff_fst.fst.prodMk contDiff_snd)).of_le
          (by simp)) contDiff_snd (by norm_num)).continuous
    have e : G = (fun z => fderiv ℝ (turnMotion z.1) z.2) ⁻¹'
        range ((↑) : ((ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) := by
      ext z
      refine ⟨fun h => ⟨ContinuousLinearEquiv.ofBijective _
        (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2), rfl⟩, ?_⟩
      rintro ⟨A, hA⟩
      show Bijective (fderiv ℝ (turnMotion z.1) z.2)
      rw [← show (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ (turnMotion z.1) z.2 from hA]
      exact A.bijective
    rw [e]
    exact ContinuousLinearEquiv.isOpen.preimage hc
  have isOpen_openCube : IsOpen openCube :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst) |>.inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  let P : Set (ℝ × ℝ × ℝ × ℝ) := interior N ∩ G ∩ F ⁻¹' (univ ×ˢ openCube)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.prod (isCompact_singleton.prod
    (isCompact_singleton.prod (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4))))
    ).exists_thickening_subset_open (((isOpen_interior.inter hGopen).inter
      ((isOpen_univ.prod isOpen_openCube).preimage hF.continuous)) : IsOpen P)
    (show Icc (0 : ℝ) 1 ×ˢ ({1 / 2} : Set ℝ) ×ˢ ({1 / 2} : Set ℝ) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) ⊆ P by
      rintro ⟨s, x, u, t⟩ ⟨hs, hx, hu, ht⟩
      have hmem : ((s, x, u, t) : ℝ × ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ L :=
        ⟨hs, hx, hu, by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨⟨subset_interior_iff_mem_nhdsSet.2 hN hmem, hder _ hmem⟩, trivial, ?_⟩
      simp only [mem_singleton_iff] at hx hu
      subst hx hu
      exact turnMotion_mem hs ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set ε := min (δ / 2) (1 / 64) with hεdef
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 64) := ⟨lt_min (half_pos hδ) (by norm_num), min_le_right _ _⟩
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ middleSquare ε, (s, p) ∈ P := by
    rintro s hs ⟨x, u, t⟩ ⟨hx, hu, ht⟩
    refine hsub (Metric.mem_thickening_iff.2 ⟨(s, 1 / 2, 1 / 2, t),
      ⟨hs, rfl, rfl, by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩, ?_⟩)
    simp only [mem_singleton_iff] at hx
    subst hx
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
    refine ⟨hδ, hδ, ?_, hδ⟩
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (1 / 64 : ℝ)]
  have hKc : IsCompact (L ∪ middleSquare ε) :=
    hLc.union (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (W := univ) (O := openCube) (V := {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 32 ∨ 31 / 32 < p.2.2})
    (f := turnMotion) hKc isOpen_univ (subset_univ _) contDiff_turnMotion.contDiffOn
    (fun y _ => turnMotion_zero y) isOpen_openCube
    ((isOpen_lt continuous_snd.snd continuous_const).union
      (isOpen_lt continuous_const continuous_snd.snd))
    (fun s y hy => turnMotion_end s hy.1)
    (fun s hs a ha b hb e => (Prod.mk.inj (hNinj
      (ha.elim (fun h => subset_of_mem_nhdsSet hN (show (s, a) ∈ Icc (0 : ℝ) 1 ×ˢ L from ⟨hs, h⟩))
        fun h => interior_subset (hsq s hs a h).1.1)
      (hb.elim (fun h => subset_of_mem_nhdsSet hN (show (s, b) ∈ Icc (0 : ℝ) 1 ×ˢ L from ⟨hs, h⟩))
        fun h => interior_subset (hsq s hs b h).1.1) (Prod.ext rfl e :
          F (s, a) = F (s, b)))).2)
    (fun s hs y hy => hy.elim (fun h => hder (s, y) ⟨hs, h⟩) fun h => (hsq s hs y h).1.2)
    (fun s hs y hy => by
      rcases hy with ⟨hx, hu, ht⟩ | h
      · obtain ⟨x, u, t⟩ := y
        simp only [mem_singleton_iff] at hx hu
        subst hx hu
        rcases lt_or_ge t (1 / 32) with h' | h'
        · exact Or.inr (Or.inl h')
        rcases lt_or_ge (31 / 32) t with h'' | h''
        · exact Or.inr (Or.inr h'')
        exact Or.inl (turnMotion_mem hs ⟨by linarith, by linarith⟩)
      · exact Or.inl (hsq s hs y h).2.2)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨K, hK, hKO, hid⟩ := hΘ.2.2.2
  refine ⟨⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩,
    (hΘ.contDiff 1).contMDiff, (hΘ'.contDiff 1).contMDiff⟩, K, ε, hε, hK, hKO, hid 1,
    fun x => ?_, fun p hp => ?_⟩
  · have h' := hΘ.det_fderiv_pos 1 x
    have e := (Module.Basis.ofEquivFun spaceCoord).det_comp
      (fderiv ℝ (Θ 1) x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun spaceCoord)
    rw [Module.Basis.det_self, mul_one] at e
    have h'' := det_spaceBasis fun i => fderiv ℝ (Θ 1) x ((Module.Basis.ofEquivFun spaceCoord) i)
    rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h''
    exact lt_of_lt_of_eq h' (e.symm.trans h'')
  · filter_upwards [hev.filter_mono (nhds_le_nhdsSet hp)] with q hq
    show Θ 1 q = turnMotion 1 q
    rw [hq 1, hτ1]

end BordismPresentation.ModularFunctor

end
