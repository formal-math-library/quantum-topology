import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# Crossing paths in the closed disc

A path in the closed disc that joins two points of the circle on either side of the ends of an arc
across the disc meets the arc.
-/

noncomputable section

open Complex Set Metric
open scoped Real

namespace Canon

/-- A path in the closed disc whose ends are separated on the circle by the ends of an arc across
the disc meets this arc. -/
theorem exists_mem_discArc_of_separated {u : ℝ → ℂ} (hu : IsDiscArc u) {α β γ δ : ℝ}
    (h0 : Circle.exp α = u 0) (h1 : Circle.exp β = u 1) (hγ : γ ∈ Ioo α β)
    (hδ : δ ∈ Ioo β (α + 2 * π)) {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 1))
    (hvm : MapsTo v (Icc 0 1) (closedBall 0 1)) (hv0 : v 0 = Circle.exp γ)
    (hv1 : v 1 = Circle.exp δ) : ∃ s ∈ Icc (0 : ℝ) 1, v s ∈ u '' Icc 0 1 := by
  obtain ⟨P₁, P₂, ⟨hc₁, -, hS₁⟩, ⟨hc₂, -, hS₂⟩, hcov, hinter, -, -⟩ :=
    exists_sides hu (hγ.1.trans hγ.2) (hδ.1.trans hδ.2) h0 h1
  have hmem : ∀ (P : ℂ → ℂ) (b θ : ℝ) (h₁ : u 1 = circularArc β b 0)
      (h₂ : circularArc β b 1 = u 0), (∀ z, P (z : Circle) = joinCurve u (circularArc β b) z) →
      (∃ t ∈ Icc (0 : ℝ) 1, β + t * (b - β) = θ) → (Circle.exp θ : ℂ) ∈ P '' closedBall 0 1 := by
    rintro P b θ h₁ h₂ hP ⟨t, ht, rfl⟩
    obtain ⟨z, hz⟩ : circularArc β b t ∈ range (joinCurve u (circularArc β b)) := by
      rw [range_joinCurve h₁ h₂]
      exact Or.inr (mem_image_of_mem _ ht)
    exact ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, (hP z).trans hz⟩
  have hA : v 0 ∈ P₁ '' closedBall 0 1 := by
    rw [hv0]
    refine hmem P₁ α γ (by simp [circularArc, h1]) (by simp [circularArc, h0]) hS₁
      ⟨(β - γ) / (β - α), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [hγ.2]) (by linarith [hγ.1, hγ.2])
    · exact (div_le_one (by linarith [hγ.1, hγ.2])).2 (by linarith [hγ.1])
    · field_simp [show β - α ≠ 0 by linarith [hγ.1, hγ.2]]
      ring
  have hB : v 1 ∈ P₂ '' closedBall 0 1 := by
    rw [hv1]
    refine hmem P₂ (α + 2 * π) δ (by simp [circularArc, h1])
      (by simp [circularArc, Circle.exp_add, h0]) hS₂
      ⟨(δ - β) / (α + 2 * π - β), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [hδ.1]) (by linarith [hδ.1, hδ.2])
    · exact (div_le_one (by linarith [hδ.1, hδ.2])).2 (by linarith [hδ.2])
    · field_simp [show α + 2 * π - β ≠ 0 by linarith [hδ.1, hδ.2]]
      ring
  have hI : IsPreconnected (v '' Icc 0 1) := isPreconnected_Icc.image v hv
  obtain ⟨x, ⟨s, hs, rfl⟩, hx⟩ := isPreconnected_closed_iff.1 hI _ _
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc₁).isClosed
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc₂).isClosed
    (hvm.image_subset.trans hcov.ge)
    ⟨v 0, mem_image_of_mem v (left_mem_Icc.2 zero_le_one), hA⟩
    ⟨v 1, mem_image_of_mem v (right_mem_Icc.2 zero_le_one), hB⟩
  exact ⟨s, hs, hinter hx⟩

end Canon

end
