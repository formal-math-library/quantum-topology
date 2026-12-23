import Canon.Skein.Surface.Pants

namespace SkeinSurfacePants.Widening

/-- The norm of a real number read in `ℂ` is its absolute value. -/
theorem norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The base points `1/4` and `-1/4` lie in the closed standard pants, but not in the set
`{z | ‖z‖ ≤ 1 ∧ 1/4 < ‖z - 1/2‖ ∧ 1/4 < ‖z + 1/2‖}` that the printed strict inequality gives:
`1/4` lies on the circle `‖z - 1/2‖ = 1/4` and `-1/4` on the circle `‖z + 1/2‖ = 1/4`.
Catalogue: qt-def-pair-of-pants. -/
theorem standardPants_print_excludes_basepoints :
    ((1/4 : ℂ) ∈ standardPants ∧
        (1/4 : ℂ) ∉ {z : ℂ | ‖z‖ ≤ 1 ∧ 1/4 < ‖z - 1/2‖ ∧ 1/4 < ‖z + 1/2‖}) ∧
      ((-(1/4) : ℂ) ∈ standardPants ∧
        (-(1/4) : ℂ) ∉ {z : ℂ | ‖z‖ ≤ 1 ∧ 1/4 < ‖z - 1/2‖ ∧ 1/4 < ‖z + 1/2‖}) := by
  have a : ‖(1/4 : ℂ)‖ = 1/4 := by
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by push_cast; ring, norm_ofReal_eq_abs]; norm_num
  have b : ‖(1/4 : ℂ) - 1/2‖ = 1/4 := by
    rw [show (1/4 : ℂ) - 1/2 = ((-(1/4) : ℝ) : ℂ) by push_cast; ring, norm_ofReal_eq_abs]
    norm_num
  have c : ‖(1/4 : ℂ) + 1/2‖ = 3/4 := by
    rw [show (1/4 : ℂ) + 1/2 = ((3/4 : ℝ) : ℂ) by push_cast; ring, norm_ofReal_eq_abs]
    norm_num
  have d : ‖(-(1/4) : ℂ)‖ = 1/4 := by rw [norm_neg, a]
  have e : ‖(-(1/4) : ℂ) - 1/2‖ = 3/4 := by
    rw [show (-(1/4) : ℂ) - 1/2 = ((-(3/4)) : ℝ) by push_cast; ring, norm_ofReal_eq_abs]
    norm_num
  have f : ‖(-(1/4) : ℂ) + 1/2‖ = 1/4 := by
    rw [show (-(1/4) : ℂ) + 1/2 = ((1/4 : ℝ) : ℂ) by push_cast; ring, norm_ofReal_eq_abs]
    norm_num
  simp only [standardPants, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Set.mem_union,
    Set.mem_ofPred_eq, dist_eq_norm, sub_zero, sub_neg_eq_add, not_or, not_and, not_lt]
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun _ h ↦ ?_⟩, ⟨?_, ?_, ?_⟩, fun _ _ ↦ ?_⟩
  · rw [a]; norm_num
  · rw [c]; norm_num
  · rw [b]
  · rw [b] at h; exact (lt_irrefl _ h).elim
  · rw [d]; norm_num
  · rw [f]
  · rw [e]; norm_num
  · rw [f]

/-- The same statement under the singular name: the base points `1/4` and `-1/4` lie in the
closed standard pants and outside the set that the printed strict inequality gives.
Catalogue: qt-def-pair-of-pants. -/
theorem standardPants_print_excludes_basepoint :
    ((1/4 : ℂ) ∈ standardPants ∧
        (1/4 : ℂ) ∉ {z : ℂ | ‖z‖ ≤ 1 ∧ 1/4 < ‖z - 1/2‖ ∧ 1/4 < ‖z + 1/2‖}) ∧
      ((-(1/4) : ℂ) ∈ standardPants ∧
        (-(1/4) : ℂ) ∉ {z : ℂ | ‖z‖ ≤ 1 ∧ 1/4 < ‖z - 1/2‖ ∧ 1/4 < ‖z + 1/2‖}) :=
  standardPants_print_excludes_basepoints

end SkeinSurfacePants.Widening
