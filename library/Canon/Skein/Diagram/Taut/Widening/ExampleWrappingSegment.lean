import Canon.Skein.Diagram.Taut
import Canon.Skein.Diagram.Taut.Sanity

open Set

namespace WeakSegmentExamples

open CurveDiagram

/-- On the figure-eight the parameter `1/2` may end a weak segment: it lies over the crossing. -/
theorem isSegmentEnd_figureEight_half :
    figureEight.IsSegmentEnd (.inr (0 : Fin 1)) (1 / 2) := by
  left
  change eightCurve (1 / 2) ∈ figureEight.cross
  rw [eightCurve_half]
  exact zero_mem_cross_figureEight

/-- On the figure-eight the parameter `1/4` may not end a weak segment: its image `1` is no
crossing, and a loop has no ends. -/
theorem not_isSegmentEnd_figureEight_quarter :
    ¬ figureEight.IsSegmentEnd (.inr (0 : Fin 1)) (1 / 4) := by
  have h1 : eightCurve (1 / 4) = 1 := by
    apply Complex.ext
    · rw [re_eightCurve, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      simp
    · rw [im_eightCurve, show 4 * Real.pi * (1 / 4) = Real.pi by ring, Real.sin_pi]
      simp
  rintro (⟨a, b, hne, ha, hb, hxa, hxb⟩ | ⟨h, -⟩)
  · change eightCurve a.2 = eightCurve (1 / 4) at hxa
    change eightCurve b.2 = eightCurve (1 / 4) at hxb
    rcases eightCurve_pair_cases a b ha hb (hxa.trans hxb.symm) with h | ⟨h | h, -⟩
    · exact hne h
    · rw [h, eightCurve_zero, h1] at hxa
      exact zero_ne_one hxa
    · rw [h, eightCurve_half, h1] at hxa
      exact zero_ne_one hxa
  · exact Bool.false_ne_true h

/-- On the straight arc from `0` to `1` the end `1` may end a weak segment (the arc-end clause;
the arc has no crossings). -/
theorem isSegmentEnd_straightArc_one : straightArc.IsSegmentEnd (.inl (0 : Fin 1)) 1 :=
  Or.inr ⟨rfl, Or.inr rfl⟩

/-- On the straight arc the interior parameter `1/2` may not end a weak segment: the arc has no
crossings, and `1/2` is not an end of it. -/
theorem not_isSegmentEnd_straightArc_half :
    ¬ straightArc.IsSegmentEnd (.inl (0 : Fin 1)) (1 / 2) := by
  have hX : straightArc.cross = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨a, b, hne, _, _, hxa, hxb⟩ ↦
      hne (eq_of_ofReal_eq a b (hxa.trans hxb.symm))
  rintro (h | ⟨-, h | h⟩)
  · rw [hX] at h
    exact h
  · norm_num at h
  · norm_num at h

/-- On the unit circle (a loop with no crossings) the parameter `0` may not end a weak segment:
the parameter ends of a loop are no ends of the component. -/
theorem not_isSegmentEnd_unitCircle_zero : ¬ unitCircle.IsSegmentEnd (.inr (0 : Fin 1)) 0 := by
  rintro (h | ⟨h, -⟩)
  · rw [cross_unitCircle] at h
    exact h
  · exact Bool.false_ne_true h

/-- The weak segment of the figure-eight from the parameter `0` to `3/2`: it starts over the
crossing, runs one and a half times round the loop, and ends over the crossing. -/
noncomputable def wrapSeg : figureEight.WeakSegment where
  comp := .inr (0 : Fin 1)
  src := 0
  tgt := 3 / 2
  src_mem := trivial
  tgt_mem := trivial
  src_ne_tgt := by norm_num
  isSegmentEnd_src := Or.inl (by
    change eightCurve 0 ∈ figureEight.cross
    rw [eightCurve_zero]
    exact zero_mem_cross_figureEight)
  isSegmentEnd_tgt := Or.inl (by
    change eightCurve (3 / 2) ∈ figureEight.cross
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, eightCurve_periodic, eightCurve_half]
    exact zero_mem_cross_figureEight)

/-- The wrapping weak segment is not a segment: it lies on a loop and runs more than once round
(its parameter interval has length `3/2`). -/
theorem not_isSegment_wrapSeg : ¬ wrapSeg.IsSegment ∧ |wrapSeg.tgt - wrapSeg.src| = 3 / 2 := by
  have hl : |wrapSeg.tgt - wrapSeg.src| = 3 / 2 := by
    change |(3 / 2 : ℝ) - 0| = 3 / 2
    norm_num
  refine ⟨?_, hl⟩
  rintro (h | h)
  · exact Bool.false_ne_true h
  · rw [hl] at h
    norm_num at h

/-- Weak segments that are not segments exist: on the figure-eight a weak segment may run more
than once round its loop. -/
theorem exists_weakSegment_figureEight_not_isSegment :
    ∃ σ : figureEight.WeakSegment, ¬ σ.IsSegment ∧ 1 < |σ.tgt - σ.src| :=
  ⟨wrapSeg, not_isSegment_wrapSeg.1, by rw [not_isSegment_wrapSeg.2]; norm_num⟩

/-- Between its ends the wrapping weak segment passes the crossing at the parameters `1/2` and
`1`, where it might have stopped: a weak segment need not end at the first crossing it meets. -/
theorem wrapSeg_passes_crossing (s : ℝ) (hs : s = 1 / 2 ∨ s = 1) :
    s ∈ Ioo wrapSeg.src wrapSeg.tgt ∧ figureEight.IsSegmentEnd wrapSeg.comp s := by
  have h0 : eightCurve 1 = 0 := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, eightCurve_periodic, eightCurve_zero]
  refine ⟨?_, Or.inl ?_⟩
  · change s ∈ Ioo (0 : ℝ) (3 / 2)
    rcases hs with rfl | rfl <;> constructor <;> norm_num
  · change eightCurve s ∈ figureEight.cross
    rcases hs with rfl | rfl
    · rw [eightCurve_half]
      exact zero_mem_cross_figureEight
    · rw [h0]
      exact zero_mem_cross_figureEight

/-- The parameters of the wrapping weak segment that lie over the crossing point `0` are exactly
`0, 1/2, 1, 3/2`: the segment meets the crossing four times, twice in its interior. -/
theorem wrapSeg_params_over_crossing :
    {t ∈ Icc wrapSeg.src wrapSeg.tgt | figureEight.path wrapSeg.comp t = 0} =
      {0, 1 / 2, 1, 3 / 2} := by
  ext t
  change (t ∈ Icc (0 : ℝ) (3 / 2) ∧ eightCurve t = 0) ↔ _
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, h⟩
    have hs : Real.sin (2 * Real.pi * t) = 0 := by
      rw [← re_eightCurve, h, Complex.zero_re]
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    have ht : t = n / 2 := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      apply mul_right_cancel₀ hπ
      linarith
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hn3 : (n : ℝ) ≤ 3 := by linarith
    have hn0' : 0 ≤ n := by exact_mod_cast hn0
    have hn3' : n ≤ 3 := by exact_mod_cast hn3
    interval_cases n <;> rw [ht] <;> norm_num
  · have h1 : eightCurve 1 = 0 := by
      rw [show (1 : ℝ) = 0 + 1 by norm_num, eightCurve_periodic, eightCurve_zero]
    have h32 : eightCurve (3 / 2) = 0 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, eightCurve_periodic, eightCurve_half]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, by norm_num⟩, eightCurve_zero⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, eightCurve_half⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, h1⟩
    · exact ⟨⟨by norm_num, le_rfl⟩, h32⟩

/-- The wrapping weak segment differs from the lobe `figureEightSeg` of the checks, which runs
from `0` to `1/2` and is a segment. -/
theorem wrapSeg_ne_figureEightSeg : wrapSeg ≠ figureEightSeg ∧ figureEightSeg.IsSegment := by
  refine ⟨fun h ↦ ?_, Or.inr ?_⟩
  · have := congrArg WeakSegment.tgt h
    change (3 / 2 : ℝ) = 1 / 2 at this
    norm_num at this
  · change |(1 / 2 : ℝ) - 0| < 1
    norm_num

end WeakSegmentExamples
