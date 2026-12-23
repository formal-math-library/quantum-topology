/-
The local model of a stabilisation: its profiles and the rate of change of its height.
-/
import Canon.Sutured.Models.BallField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The local model of a stabilisation

In space with coordinates `(x, y, z)` the field `Sutured.Stabilised.coreField` is the vertical unit
field outside a bounded set, and inside it has two zeros `(0, 0, ± 1)`, which cancel: near them it
is `(x, -y, (z² - 1) / 2)`.  The function `z + Sutured.Stabilised.bend` increases along it.  Its
zero level is a plane with a handle.

## Main definitions

* `Sutured.Stabilised.coreField`: the field.
* `Sutured.Stabilised.bend`: the function added to the vertical coordinate.

## Main results

* `Sutured.Stabilised.bendRate_nonneg`, `Sutured.Stabilised.vertical_add_bendRate_pos`: the sum
  increases along the field except at the two zeros.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Sutured.Stabilised

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

theorem contDiff_transition {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun u => smoothTransition (f u) :=
  smoothTransition.contDiff.comp hf

/-- The derivative of the smooth transition is bounded. -/
theorem exists_slope_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv smoothTransition x| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ((hC x hx).trans_eq' (Real.norm_eq_abs _).symm).trans (le_max_left _ _)
  · have h : smoothTransition =ᶠ[𝓝 x] fun _ => smoothTransition x := by
      rcases not_and_or.1 hx with h | h <;> rw [not_le] at h
      · filter_upwards [Iio_mem_nhds h] with y (hy : y < 0)
        rw [smoothTransition.zero_of_nonpos hy.le, smoothTransition.zero_of_nonpos h.le]
      · filter_upwards [Ioi_mem_nhds h] with y (hy : 1 < y)
        rw [smoothTransition.one_of_one_le hy.le, smoothTransition.one_of_one_le h.le]
    rw [h.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- A bound for the slope of the smooth transition. -/
def slopeBound : ℝ := exists_slope_bound.choose

theorem slopeBound_nonneg : 0 ≤ slopeBound := exists_slope_bound.choose_spec.1

theorem abs_deriv_transition_le (x : ℝ) : |deriv smoothTransition x| ≤ slopeBound :=
  exists_slope_bound.choose_spec.2 x

/-- The squared distance from the axis. -/
def axisSq (u : Space) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The saddle function of the two horizontal coordinates. -/
def saddleFun (u : Space) : ℝ := u 0 ^ 2 - u 1 ^ 2

theorem axisSq_nonneg (u : Space) : 0 ≤ axisSq u := by unfold axisSq; positivity

theorem saddleFun_sq_le (u : Space) : saddleFun u ^ 2 ≤ axisSq u ^ 2 := by
  unfold saddleFun axisSq
  nlinarith [mul_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1))]

theorem abs_saddleFun_le (u : Space) : |saddleFun u| ≤ axisSq u := by
  simpa [abs_of_nonneg (axisSq_nonneg u)] using sq_le_sq.1 (saddleFun_sq_le u)

theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq :=
  ((Sutured.Test.contDiff_coord 0).pow 2).add ((Sutured.Test.contDiff_coord 1).pow 2)

theorem contDiff_saddleFun : ContDiff ℝ ∞ saddleFun :=
  ((Sutured.Test.contDiff_coord 0).pow 2).sub ((Sutured.Test.contDiff_coord 1).pow 2)

/-- The weight of the dip about the axis: one within distance one, zero beyond two. -/
def nearWeight (r : ℝ) : ℝ := smoothTransition ((4 - r) / 3)

theorem nearWeight_of_le {r : ℝ} (h : r ≤ 1) : nearWeight r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem nearWeight_of_ge {r : ℝ} (h : 4 ≤ r) : nearWeight r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem nearWeight_mem (r : ℝ) : nearWeight r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem contDiff_nearWeight : ContDiff ℝ ∞ nearWeight :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

theorem hasDerivAt_nearWeight (r : ℝ) :
    HasDerivAt nearWeight (deriv smoothTransition ((4 - r) / 3) * (-1 / 3)) r :=
  ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp r
    (((hasDerivAt_id' r).const_sub 4).div_const 3)

theorem abs_deriv_nearWeight_le (r : ℝ) : |deriv nearWeight r| ≤ slopeBound / 3 := by
  rw [(hasDerivAt_nearWeight r).deriv, abs_mul]
  norm_num
  linarith [abs_deriv_transition_le ((4 - r) / 3)]

theorem deriv_nearWeight_eq_zero {r : ℝ} (h : r ≤ 1 ∨ 4 ≤ r) : deriv nearWeight r = 0 := by
  rcases h with h | h
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [nearWeight_of_le h]; exact (nearWeight_mem y).2)
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [nearWeight_of_ge h]; exact (nearWeight_mem y).1)

/-- The depth of the dip of the vertical speed. -/
def dip (z : ℝ) : ℝ := smoothTransition ((9 - z ^ 2) / 5) * ((3 - z ^ 2) / 2)

theorem contDiff_dip : ContDiff ℝ ∞ dip :=
  (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 5)).mul
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 2)

theorem dip_of_sq_le {z : ℝ} (h : z ^ 2 ≤ 4) : dip z = (3 - z ^ 2) / 2 := by
  rw [dip, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem dip_of_sq_ge {z : ℝ} (h : 9 ≤ z ^ 2) : dip z = 0 := by
  rw [dip, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem dip_nonpos {z : ℝ} (h : 3 ≤ z ^ 2) : dip z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) (by linarith)

theorem abs_dip_le (z : ℝ) : |dip z| ≤ 3 := by
  rcases le_or_gt (z ^ 2) 9 with h | h
  · rw [dip, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    refine (mul_le_mul (smoothTransition.le_one _) (?_ : _ ≤ (3 : ℝ)) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg z]
  · simp [dip_of_sq_ge h.le]

theorem dip_le_one_of_one_le {z : ℝ} (h : 1 ≤ z ^ 2) : dip z ≤ 1 := by
  rcases le_or_gt 3 (z ^ 2) with h' | h'
  · linarith [dip_nonpos h']
  · rw [dip_of_sq_le (by linarith)]; linarith

theorem dip_lt_one_of_one_lt {z : ℝ} (h : 1 < z ^ 2) : dip z < 1 := by
  rcases le_or_gt 3 (z ^ 2) with h' | h'
  · linarith [dip_nonpos h']
  · rw [dip_of_sq_le (by linarith)]; linarith

theorem dip_neg (z : ℝ) : dip (-z) = dip z := by simp [dip]

/-- The primitive of the dip that vanishes at zero. -/
def dipIntegral (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, dip t

theorem hasDerivAt_dipIntegral (z : ℝ) : HasDerivAt dipIntegral (dip z) z :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_dip.continuous.intervalIntegrable 0 z)
    (contDiff_dip.continuous.stronglyMeasurableAtFilter _ _) contDiff_dip.continuous.continuousAt

theorem contDiff_dipIntegral : ContDiff ℝ ∞ dipIntegral := by
  refine contDiff_infty_iff_deriv.2 ⟨fun z => (hasDerivAt_dipIntegral z).differentiableAt, ?_⟩
  rw [show deriv dipIntegral = dip from funext fun z => (hasDerivAt_dipIntegral z).deriv]
  exact contDiff_dip

theorem dipIntegral_zero : dipIntegral 0 = 0 := intervalIntegral.integral_same

theorem dipIntegral_neg (z : ℝ) : dipIntegral (-z) = -dipIntegral z := by
  have h : ∀ w, HasDerivAt (fun w => dipIntegral (-w) + dipIntegral w) 0 w := fun w => by
    have h1 := ((hasDerivAt_dipIntegral (-w)).scomp w (hasDerivAt_neg w)).add
      (hasDerivAt_dipIntegral w)
    exact h1.congr_deriv (by simp [dip_neg])
  have := is_const_of_deriv_eq_zero (fun w => (h w).differentiableAt) (fun w => (h w).deriv) z 0
  simp [dipIntegral_zero] at this
  linarith

theorem dipIntegral_of_sq_le {z : ℝ} (h : z ^ 2 ≤ 4) :
    dipIntegral z = 3 * z / 2 - z ^ 3 / 6 := by
  rw [dipIntegral, intervalIntegral.integral_congr (g := fun t => (3 - t ^ 2) / 2) fun t ht => ?_]
  · simp only [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    simp
    ring
  · refine dip_of_sq_le ?_
    rcases mem_uIcc.1 ht with h' | h' <;> nlinarith

theorem dipIntegral_le {z : ℝ} (h : Real.sqrt 3 ≤ z) : dipIntegral z ≤ Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : dipIntegral (Real.sqrt 3) = Real.sqrt 3 := by
    rw [dipIntegral_of_sq_le (by linarith)]
    linear_combination (-Real.sqrt 3 / 6) * h3
  refine le_of_le_of_eq ((antitoneOn_of_deriv_nonpos (convex_Ici (Real.sqrt 3))
    contDiff_dipIntegral.continuous.continuousOn
    (contDiff_dipIntegral.differentiable (by simp)).differentiableOn fun t ht => ?_)
      (self_mem_Ici) h h) hv
  rw [interior_Ici] at ht
  rw [(hasDerivAt_dipIntegral t).deriv]
  exact dip_nonpos (by nlinarith [Real.sqrt_nonneg 3, show Real.sqrt 3 < t from ht])

theorem abs_dipIntegral_le (z : ℝ) : |dipIntegral z| ≤ 9 := by
  suffices h : ∀ z, 0 ≤ z → |dipIntegral z| ≤ 9 by
    rcases le_total 0 z with hz | hz
    · exact h z hz
    · have := h (-z) (by linarith)
      rwa [dipIntegral_neg, abs_neg] at this
  intro z hz
  have h : ∀ w, 0 ≤ w → w ≤ 3 → |dipIntegral w| ≤ 9 := fun w h0 h3 => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := w) (C := 3)
      (f := dip) fun t _ => abs_dip_le t
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at this
    exact this.trans (by linarith)
  rcases le_or_gt z 3 with h' | h'
  · exact h z hz h'
  · have hc : dipIntegral z = dipIntegral 3 := by
      refine constant_of_derivWithin_zero (contDiff_dipIntegral.differentiable
        (by simp)).differentiableOn (fun t ht => ?_) z (right_mem_Icc.2 h'.le)
      rw [((hasDerivAt_dipIntegral t).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc h' t (Ico_subset_Icc_self ht))]
      exact dip_of_sq_ge (by nlinarith [ht.1])
    rw [hc]
    exact h 3 (by norm_num) le_rfl

/-- The weight of the horizontal motion: one on the ball of squared radius `13`, zero beyond
`25`. -/
def coreWeight (u : Space) : ℝ := smoothTransition ((25 - (axisSq u + u 2 ^ 2)) / 12)

theorem coreWeight_nonneg (u : Space) : 0 ≤ coreWeight u := smoothTransition.nonneg _

theorem coreWeight_of_le {u : Space} (h : axisSq u + u 2 ^ 2 ≤ 13) : coreWeight u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem coreWeight_of_ge {u : Space} (h : 25 ≤ axisSq u + u 2 ^ 2) : coreWeight u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_coreWeight : ContDiff ℝ ∞ coreWeight :=
  contDiff_transition ((contDiff_const.sub (contDiff_axisSq.add
    ((Sutured.Test.contDiff_coord 2).pow 2))).div_const 12)

/-- The vertical speed. -/
def vertical (u : Space) : ℝ := 1 - nearWeight (axisSq u) * dip (u 2)

theorem contDiff_vertical : ContDiff ℝ ∞ vertical :=
  contDiff_const.sub ((contDiff_nearWeight.comp contDiff_axisSq).mul
    (contDiff_dip.comp (Sutured.Test.contDiff_coord 2)))

theorem vertical_of_ge {u : Space} (h : 25 ≤ axisSq u + u 2 ^ 2) : vertical u = 1 := by
  rcases le_or_gt 4 (axisSq u) with h' | h'
  · simp [vertical, nearWeight_of_ge h']
  · simp [vertical, dip_of_sq_ge (show 9 ≤ u 2 ^ 2 by linarith)]

theorem vertical_pos {u : Space} (h : 1 < u 2 ^ 2) : 0 < vertical u := by
  have h1 := dip_lt_one_of_one_lt h
  have h2 := nearWeight_mem (axisSq u)
  rcases le_or_gt (dip (u 2)) 0 with h3 | h3 <;> unfold vertical <;> nlinarith [h2.1, h2.2]

theorem vertical_of_le {u : Space} (hr : axisSq u ≤ 1) (hz : u 2 ^ 2 ≤ 4) :
    vertical u = (u 2 ^ 2 - 1) / 2 := by
  rw [vertical, nearWeight_of_le hr, dip_of_sq_le hz]
  ring

/-- The field of the model. -/
def coreField (u : Space) : Space :=
  !₂[coreWeight u * u 0, -(coreWeight u * u 1), vertical u]

theorem contDiff_coreField : ContDiff ℝ ∞ coreField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [contDiff_coreWeight.mul (Sutured.Test.contDiff_coord 0),
    (contDiff_coreWeight.mul (Sutured.Test.contDiff_coord 1)).neg, contDiff_vertical]

theorem coreField_of_ge {u : Space} (h : 25 ≤ axisSq u + u 2 ^ 2) :
    coreField u = !₂[0, 0, 1] := by
  simp [coreField, coreWeight_of_ge h, vertical_of_ge h]

/-- The steepness of the saddle. -/
def steepness : ℝ := 1000 + 100 * slopeBound

theorem thousand_le_steepness : 1000 ≤ steepness := by
  unfold steepness
  linarith [slopeBound_nonneg]

/-- The function that the model adds to the vertical coordinate. -/
def bend (u : Space) : ℝ :=
  -(nearWeight (axisSq u) * dipIntegral (u 2)) + steepness * (saddleFun u / (1 + axisSq u))

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  ((contDiff_nearWeight.comp contDiff_axisSq).mul
    (contDiff_dipIntegral.comp (Sutured.Test.contDiff_coord 2))).neg.add
    (contDiff_const.mul (contDiff_saddleFun.div (contDiff_const.add contDiff_axisSq)
      fun u => by linarith [axisSq_nonneg u]))

theorem abs_bend_le (u : Space) : |bend u| ≤ 9 + steepness := by
  have h1 : |nearWeight (axisSq u) * dipIntegral (u 2)| ≤ 9 := by
    rw [abs_mul, abs_of_nonneg (nearWeight_mem _).1]
    exact (mul_le_mul (nearWeight_mem _).2 (abs_dipIntegral_le _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 9)
  have h2 : |steepness * (saddleFun u / (1 + axisSq u))| ≤ steepness := by
    have hs : 0 ≤ steepness := by linarith [thousand_le_steepness]
    have hr := axisSq_nonneg u
    rw [abs_mul, abs_of_nonneg hs]
    refine mul_le_of_le_one_right hs ?_
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + axisSq u), div_le_one (by linarith)]
    linarith [abs_saddleFun_le u]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

/-- The rate at which `bend` changes along the field. -/
def bendRate (u : Space) : ℝ :=
  -(deriv nearWeight (axisSq u) * (2 * coreWeight u * saddleFun u) * dipIntegral (u 2) +
      nearWeight (axisSq u) * (dip (u 2) * vertical u)) +
    steepness * coreWeight u *
      ((2 * axisSq u * (1 + axisSq u) - 2 * saddleFun u ^ 2) / (1 + axisSq u) ^ 2)

/-- The rate at which the vertical coordinate and `bend` together change along the field, split
into two non-negative parts. -/
theorem vertical_add_bendRate (u : Space) :
    vertical u + bendRate u = vertical u ^ 2 + coreWeight u *
      (steepness * ((2 * axisSq u * (1 + axisSq u) - 2 * saddleFun u ^ 2) / (1 + axisSq u) ^ 2) -
        2 * deriv nearWeight (axisSq u) * saddleFun u * dipIntegral (u 2)) := by
  simp only [bendRate, vertical]
  ring

/-- The second part is non-negative, and positive off the axis. -/
theorem saddleRate_pos {u : Space} (h : 0 < axisSq u) :
    0 < steepness * ((2 * axisSq u * (1 + axisSq u) - 2 * saddleFun u ^ 2) / (1 + axisSq u) ^ 2) -
        2 * deriv nearWeight (axisSq u) * saddleFun u * dipIntegral (u 2) := by
  have hm := thousand_le_steepness
  have hq := saddleFun_sq_le u
  set r := axisSq u
  have h1 : 2 * r / (1 + r) ^ 2 ≤ (2 * r * (1 + r) - 2 * saddleFun u ^ 2) / (1 + r) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : steepness * (2 * r / (1 + r) ^ 2) ≤ steepness *
      ((2 * r * (1 + r) - 2 * saddleFun u ^ 2) / (1 + r) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 0 < steepness * (2 * r / (1 + r) ^ 2) := mul_pos (by linarith) (by positivity)
  by_cases hr : 1 ≤ r ∧ r ≤ 4
  · have h4 : |2 * deriv nearWeight r * saddleFun u * dipIntegral (u 2)| ≤
        2 * (slopeBound / 3) * 4 * 9 := by
      have hK := slopeBound_nonneg
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
      exacts [abs_deriv_nearWeight_le r, (abs_saddleFun_le u).trans hr.2, abs_dipIntegral_le _]
    have h5 : (8 / 25 : ℝ) ≤ 2 * r / (1 + r) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ steepness)
    have h7 := (abs_le.1 h4).2
    unfold steepness at h2 h3 h6 hm ⊢
    linarith [slopeBound_nonneg]
  · rw [deriv_nearWeight_eq_zero]
    · simp only [mul_zero, zero_mul, sub_zero]
      linarith
    · rcases not_and_or.1 hr with h' | h' <;> rw [not_le] at h'
      exacts [Or.inl h'.le, Or.inr h'.le]

/-- Along the field the vertical coordinate and `bend` together do not decrease. -/
theorem vertical_add_bendRate_nonneg (u : Space) : 0 ≤ vertical u + bendRate u := by
  rw [vertical_add_bendRate]
  rcases (axisSq_nonneg u).eq_or_lt with h | h
  · have h0 : saddleFun u = 0 := by
      have := abs_saddleFun_le u
      rw [← h, abs_nonpos_iff] at this
      exact this
    simp [← h, h0, sq_nonneg]
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (coreWeight_nonneg u) (saddleRate_pos h).le)

/-- They increase except at the two zeros. -/
theorem vertical_add_bendRate_pos {u : Space} (h : ¬(u 0 = 0 ∧ u 1 = 0 ∧ u 2 ^ 2 = 1)) :
    0 < vertical u + bendRate u := by
  rw [vertical_add_bendRate]
  rcases (axisSq_nonneg u).eq_or_lt with hr | hr
  · have h01 : u 0 = 0 ∧ u 1 = 0 := by
      have h' : u 0 ^ 2 + u 1 ^ 2 = 0 := hr.symm
      constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hv : vertical u ≠ 0 := fun hv => by
      rcases le_or_gt (u 2 ^ 2) 1 with hz | hz
      · rw [vertical_of_le (by rw [← hr]; norm_num) (by linarith)] at hv
        exact h ⟨h01.1, h01.2, by linarith⟩
      · exact (vertical_pos hz).ne' hv
    simp [← hr, saddleFun, h01, pow_two_pos_of_ne_zero hv]
  · rcases (coreWeight_nonneg u).eq_or_lt with hc | hc
    · rcases le_or_gt (axisSq u + u 2 ^ 2) 13 with h' | h'
      · rw [coreWeight_of_le h'] at hc; norm_num at hc
      · have hv : vertical u ≠ 0 := by
          rcases le_or_gt 4 (axisSq u) with h4 | h4
          · simp [vertical, nearWeight_of_ge h4]
          · exact (vertical_pos (by linarith)).ne'
        rw [← hc, zero_mul, add_zero]
        exact pow_two_pos_of_ne_zero hv
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (saddleRate_pos hr))

theorem coreField_eq_zero_iff (u : Space) :
    coreField u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 ^ 2 = 1 := by
  constructor
  · intro h
    by_contra hne
    have h0 : coreWeight u * u 0 = 0 := congrArg (fun v : Space => v 0) h
    have h1 : -(coreWeight u * u 1) = 0 := congrArg (fun v : Space => v 1) h
    have h2 : vertical u = 0 := congrArg (fun v : Space => v 2) h
    have := vertical_add_bendRate_pos hne
    rw [vertical_add_bendRate, h2] at this
    rcases (coreWeight_nonneg u).eq_or_lt with hc | hc
    · rw [← hc] at this; norm_num at this
    · have e0 := (mul_eq_zero.1 h0).resolve_left hc.ne'
      have e1 := (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hc.ne'
      simp [axisSq, saddleFun, e0, e1] at this
  · rintro ⟨h0, h1, h2⟩
    have hv : vertical u = 0 := by
      rw [vertical_of_le (by norm_num [axisSq, h0, h1]) (by linarith), h2]
      norm_num
    ext i
    fin_cases i <;> simp [coreField, h0, h1, hv]

theorem hasDerivWithinAt_bend {c : ℝ → Space} {s : Set ℝ} {t : ℝ} {k : ℝ} {v : Space}
    (hc : HasDerivWithinAt c v s t) (hv : v = k • coreField (c t)) :
    HasDerivWithinAt (fun r => bend (c r)) (k * bendRate (c t)) s t := by
  have h : ∀ i, HasDerivWithinAt (fun r => c r i) (k * coreField (c t) i) s t := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc).congr_deriv
      (by simp [hv])
  have hr : HasDerivWithinAt (fun r => axisSq (c r))
      (k * (2 * coreWeight (c t) * saddleFun (c t))) s t :=
    (((h 0).pow 2).add ((h 1).pow 2)).congr_deriv (by simp [coreField, saddleFun]; ring)
  have hq : HasDerivWithinAt (fun r => saddleFun (c r))
      (k * (2 * coreWeight (c t) * axisSq (c t))) s t :=
    (((h 0).pow 2).sub ((h 1).pow 2)).congr_deriv (by simp [coreField, axisSq]; ring)
  have hn := ((contDiff_nearWeight.differentiable (by simp) (axisSq (c t))).hasDerivAt
    ).comp_hasDerivWithinAt t hr
  have hH := (hasDerivAt_dipIntegral (c t 2)).comp_hasDerivWithinAt t (h 2)
  have hd : (1 : ℝ) + axisSq (c t) ≠ 0 := by linarith [axisSq_nonneg (c t)]
  refine ((hn.mul hH).neg.add ((hq.div (hr.const_add 1) hd).const_mul steepness)).congr_deriv ?_
  simp only [Function.comp_apply, bendRate, coreField, PiLp.toLp_apply, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  field_simp

end Sutured.Stabilised
