import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section

namespace PowerBoundedSubringSanity

/-- `ℝ` with its usual topology is not non-archimedean: an open additive subgroup inside
`(-1, 1)` would contain some `δ / 2 > 0` and so all its multiples. Ours. -/
theorem not_nonarchimedeanRing_real : ¬ NonarchimedeanRing ℝ := by
  intro h
  obtain ⟨V, hV⟩ := h.is_nonarchimedean (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp V.isOpen 0 (zero_mem V)
  have hx : δ / 2 ∈ V := hδV (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hmem : (n : ℝ) * (δ / 2) ∈ V := by
    rw [← nsmul_eq_mul]
    exact nsmul_mem hx n
  have h1 := hV hmem
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  rw [div_lt_iff₀ hδ] at hn
  linarith

/-- The subring `A°` cannot be formed over `ℝ` with its usual topology (not a Huber ring): there
is no non-archimedean structure under which it would exist. Ours.
See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem not_exists_nonarchimedeanRing_coe_powerBoundedSubring_real :
    ¬ ∃ _ : NonarchimedeanRing ℝ, (powerBoundedSubring ℝ : Set ℝ) = powerBounded ℝ :=
  fun ⟨h, _⟩ => PowerBoundedSubringSanity.not_nonarchimedeanRing_real h

end PowerBoundedSubringSanity
