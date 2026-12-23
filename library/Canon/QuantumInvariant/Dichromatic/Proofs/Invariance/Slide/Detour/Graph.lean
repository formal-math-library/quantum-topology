import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Band

/-!
# A graph made of the line, the band and the top of the circle

An even function is `-3` for large `|x|`, follows the top of the circle of radius two in the
middle and changes over inside the band.  With it the graph of `slideGraph` passes over the hole.

## Main definitions

* `HandleCalculus.Detour.detourGraph`: the function.

## Main results

* `HandleCalculus.Detour.detourGraph_cases`: where its graph runs.
* `HandleCalculus.Detour.one_lt_normSq_mix`: mixtures of the two graphs pass over the hole.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Detour

/-- The share of the level `29/100` in the function: it starts at `|x| = 99/50`. -/
def levelShare (x : ℝ) : ℝ :=
  smoothTransition ((x ^ 2 - (99 / 50) ^ 2) / ((1999 / 1000) ^ 2 - (99 / 50) ^ 2))

/-- The share of the line in the function: it starts at `|x| = 2`. -/
def lineShare (x : ℝ) : ℝ := smoothTransition ((x ^ 2 - 4) / ((1001 / 500) ^ 2 - 4))

/-- The top of the circle of radius two, continued through the band to the line `y = -3`. -/
def detourGraph (x : ℝ) : ℝ :=
  (1 - levelShare x) * √(4 - x ^ 2) +
    levelShare x * ((1 - lineShare x) * (29 / 100) + lineShare x * -3)

/-- Below `|x| = 99/50` the function is the top of the circle. -/
theorem detourGraph_of_small {x : ℝ} (h : x ^ 2 ≤ (99 / 50) ^ 2) :
    detourGraph x = √(4 - x ^ 2) := by
  rw [detourGraph, levelShare, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

/-- Beyond the changeover the function is the line. -/
theorem detourGraph_of_large {x : ℝ} (h : (1001 / 500) ^ 2 ≤ x ^ 2) : detourGraph x = -3 := by
  rw [detourGraph, levelShare, smoothTransition.one_of_one_le
      (by rw [one_le_div (by norm_num)]; linarith),
    lineShare, smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)]
  ring

/-- The function is smooth. -/
theorem contDiff_detourGraph : ContDiff ℝ ∞ detourGraph := by
  have hl : ContDiff ℝ ∞ levelShare :=
    smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hm : ContDiff ℝ ∞ lineShare :=
    smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge (x ^ 2) 4 with h | h
  · exact ((contDiff_const.sub hl).contDiffAt.mul
      ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt.sqrt (by simp; linarith))).add
        (hl.mul (((contDiff_const.sub hm).mul contDiff_const).add
          (hm.mul contDiff_const))).contDiffAt
  · have : detourGraph =ᶠ[𝓝 x] fun y => (1 - lineShare y) * (29 / 100) + lineShare y * -3 := by
      filter_upwards [(continuous_pow 2).continuousAt.eventually
        (Ioi_mem_nhds (lt_of_lt_of_le (show ((1999 / 1000 : ℝ)) ^ 2 < 4 by norm_num) h))] with y hy
      rw [detourGraph, levelShare, smoothTransition.one_of_one_le
        (by rw [one_le_div (by norm_num)]; linarith [show (1999 / 1000 : ℝ) ^ 2 < y ^ 2 from hy])]
      ring
    exact (((contDiff_const.sub hm).mul contDiff_const).add
      (hm.mul contDiff_const)).contDiffAt.congr_of_eventuallyEq this

/-- The function takes values between the line and the top of the circle. -/
theorem detourGraph_mem (x : ℝ) : detourGraph x ∈ Icc (-3 : ℝ) 2 := by
  have a : 0 ≤ levelShare x := smoothTransition.nonneg _
  have b : levelShare x ≤ 1 := smoothTransition.le_one _
  have c : 0 ≤ lineShare x := smoothTransition.nonneg _
  have d : lineShare x ≤ 1 := smoothTransition.le_one _
  have h : (1 - lineShare x) • (29 / 100 : ℝ) + lineShare x • (-3 : ℝ) ∈ Icc (-3 : ℝ) 2 :=
    convex_Icc (-3 : ℝ) 2 (by norm_num) (by norm_num) (sub_nonneg.2 d) c (sub_add_cancel _ _)
  exact convex_Icc (-3 : ℝ) 2
    ⟨by linarith [Real.sqrt_nonneg (4 - x ^ 2)],
      (Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith [sq_nonneg x]⟩)⟩ h
    (sub_nonneg.2 b) a (sub_add_cancel _ _)

/-- Bounds of the cosine and the sine of the last angle of the band. -/
theorem band_end_bounds :
    49 / 50 ≤ sin (7 / 4) ∧ -(18 / 100) ≤ cos (7 / 4) ∧ cos (7 / 4) ≤ -(175 / 1000) := by
  set d := (7 / 4 : ℝ) - π / 2 with hd
  have h1 : 17915 / 100000 < d := by linarith [pi_lt_d4]
  have h2 : d < 17926 / 100000 := by linarith [pi_gt_d4]
  have hs : sin (7 / 4) = cos d := by rw [hd, cos_sub_pi_div_two]
  have hc : cos (7 / 4) = -sin d := by rw [hd, sin_sub_pi_div_two, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    nlinarith [one_sub_sq_div_two_le_cos (x := d)]
  · rw [hc]
    linarith [sin_le (x := d) (by linarith)]
  · rw [hc]
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ d) (show d ≤ 18 / 100 by linarith) 3
    linarith [sin_ge_sub_cube (x := d) (by linarith)]

/-- The graph runs along the top of the circle, along the line or inside the band off its
middle. -/
theorem detourGraph_cases (x : ℝ) :
    (x ^ 2 ≤ (99 / 50) ^ 2 ∧ detourGraph x = √(4 - x ^ 2)) ∨
      (detourGraph x = -3 ∧ (1001 / 500) ^ 2 ≤ x ^ 2) ∨
      ∃ p ∈ bandRect, p.2 ≠ 0 ∧ bandMap p = (x, detourGraph x) := by
  rcases le_or_gt (x ^ 2) ((99 / 50) ^ 2) with h | h
  · exact .inl ⟨h, detourGraph_of_small h⟩
  rcases le_or_gt ((1001 / 500) ^ 2) (x ^ 2) with h' | h'
  · exact .inr (.inl ⟨detourGraph_of_large h', h'⟩)
  refine .inr (.inr ?_)
  have heven : ∀ y, detourGraph (-y) = detourGraph y := fun y => by
    simp [detourGraph, levelShare, lineShare]
  suffices key : ∀ X, 99 / 50 < X → X < 1001 / 500 →
      ∃ p ∈ bandRect, p.2 ≠ 0 ∧ bandMap p = (X, detourGraph X) by
    rcases le_total 0 x with hx | hx
    · exact key x (by nlinarith) (by nlinarith)
    · obtain ⟨p, hp, hne, e⟩ := key (-x) (by nlinarith) (by nlinarith)
      refine ⟨(p.1, -p.2), ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩, by simpa using hne,
        ?_⟩
      rw [bandMap_neg, Prod.mk.eta, e, heven, neg_neg]
  intro X hX hX'
  obtain ⟨hs, hc0, hc1⟩ := band_end_bounds
  set Y := detourGraph X with hYdef
  have hY : -3 ≤ Y := (detourGraph_mem X).1
  have hsq : √(4 - X ^ 2) ≤ 29 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hY' : Y ≤ 29 / 100 := by
    have a := smoothTransition.nonneg
      ((X ^ 2 - (99 / 50) ^ 2) / ((1999 / 1000) ^ 2 - (99 / 50) ^ 2))
    have b := smoothTransition.le_one
      ((X ^ 2 - (99 / 50) ^ 2) / ((1999 / 1000) ^ 2 - (99 / 50) ^ 2))
    have c := smoothTransition.nonneg ((X ^ 2 - 4) / ((1001 / 500) ^ 2 - 4))
    simp only [hYdef, detourGraph, levelShare, lineShare]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 b)]
  have hout : 4 ≤ X ^ 2 + Y ^ 2 := by
    rcases le_or_gt 4 (X ^ 2) with h4 | h4
    · nlinarith
    · have hm : lineShare X = 0 := smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      have hle : √(4 - X ^ 2) ≤ Y := by
        have a := smoothTransition.nonneg
          ((X ^ 2 - (99 / 50) ^ 2) / ((1999 / 1000) ^ 2 - (99 / 50) ^ 2))
        simp only [hYdef, detourGraph, hm, levelShare]
        nlinarith [mul_le_mul_of_nonneg_left hsq a]
      nlinarith [Real.sq_sqrt (show 0 ≤ 4 - X ^ 2 by linarith),
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2]
  have hlast : X ≤ (bandMap (bandLevel Y 1, 1)).1 := by
    have hF : (0 : ℝ) < 3 - 2 * cos (7 / 4) := by linarith
    have hu : bandLevel Y 1 ≤ 9821 / 10000 := by
      rw [bandLevel, mul_one, div_le_iff₀ hF]
      nlinarith
    simp only [bandMap, mul_one]
    have h2 : 9 / 2 - 2 * sin (7 / 4) ≥ 0 := by linarith [sin_le_one (7 / 4 : ℝ)]
    have h3 : bandLevel Y 1 * (9 / 2 - 2 * sin (7 / 4)) ≤ 9821 / 10000 * (9 / 2 - 2 * sin (7 / 4)) :=
      mul_le_mul_of_nonneg_right hu h2
    nlinarith
  obtain ⟨p, hp, hp0, e⟩ := exists_bandMap_eq (by linarith) hY (by linarith) hout hlast
  refine ⟨p, hp, fun h0 => ?_, e⟩
  have := congrArg Prod.fst e
  simp [bandMap, h0] at this
  linarith

open Cerf in
/-- The slide graph is smooth. -/
theorem contDiff_slideGraph : ContDiff ℝ ∞ slideGraph :=
  contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))

open Cerf in
/-- The slide graph takes values between `-3` and `3`. -/
theorem slideGraph_mem (x : ℝ) : slideGraph x ∈ Icc (-3 : ℝ) 3 := by
  have a := smoothTransition.nonneg ((9 - x ^ 2) / 5)
  have b := smoothTransition.le_one ((9 - x ^ 2) / 5)
  exact ⟨by rw [slideGraph]; linarith, by rw [slideGraph]; linarith⟩

open Cerf in
/-- Far out the slide graph is the line. -/
theorem slideGraph_of_large {x : ℝ} (h : 9 ≤ x ^ 2) : slideGraph x = -3 := by
  rw [slideGraph, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

open Cerf in
/-- Mixtures of the two graphs pass outside the unit circle. -/
theorem one_lt_normSq_mix {x l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    1 < x ^ 2 + ((1 - l) * detourGraph x + l * slideGraph x) ^ 2 := by
  rcases lt_or_ge 1 (x ^ 2) with h | h
  · linarith [sq_nonneg ((1 - l) * detourGraph x + l * slideGraph x)]
  rw [detourGraph_of_small (by norm_num; linarith), slideGraph,
    smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)]
  have hs : 3 / 2 ≤ √(4 - x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have : 3 / 2 ≤ (1 - l) * √(4 - x ^ 2) + l * (-3 + 6 * 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.2 h1)]
  nlinarith [sq_nonneg x]

end HandleCalculus.Detour

end
