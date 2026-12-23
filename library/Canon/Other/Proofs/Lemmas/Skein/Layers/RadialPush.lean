import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Pushing out of a ball in an embedded vector space

Radially pushing the punctured ball of an embedded copy of a vector space onto its sphere gives a
continuous map of the space without the centre onto the complement of the open ball.
-/

noncomputable section

open Set Function Topology Metric

namespace Canon.Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Type*} [TopologicalSpace F]
  [T2Space F] {ψ : V → F}

/-- The map that pushes the ball of radius `ρ` of an embedded vector space radially onto its
sphere, away from the image of the centre, and fixes the other points. -/
def radialPush (ψ : V → F) (ρ : ℝ) : F → F :=
  extend ψ (fun v => ψ ((max 1 (ρ / ‖v‖)) • v)) id

omit [T2Space F] in
/-- The push of a point of the copy. -/
lemma radialPush_apply (hψ : IsOpenEmbedding ψ) (ρ : ℝ) (v : V) :
    radialPush ψ ρ (ψ v) = ψ ((max 1 (ρ / ‖v‖)) • v) :=
  hψ.injective.extend_apply _ _ _

omit [T2Space F] in
/-- The push fixes the points outside the ball. -/
lemma radialPush_eq_self (hψ : IsOpenEmbedding ψ) {ρ : ℝ} {x : F}
    (hx : x ∉ ψ '' ball 0 ρ) (hρ : 0 < ρ) : radialPush ψ ρ x = x := by
  by_cases h : x ∈ range ψ
  · obtain ⟨v, rfl⟩ := h
    have hv : ρ ≤ ‖v‖ := not_lt.1 fun h => hx ⟨v, by simpa using h, rfl⟩
    rw [radialPush_apply hψ, max_eq_left ((div_le_one (hρ.trans_le hv)).2 hv), one_smul]
  · exact extend_apply' _ _ _ h

omit [T2Space F] in
/-- The push takes every point but the centre out of the open ball. -/
lemma radialPush_notMem (hψ : IsOpenEmbedding ψ) {ρ : ℝ} (hρ : 0 < ρ) {x : F} (hx : x ≠ ψ 0) :
    radialPush ψ ρ x ∉ ψ '' ball 0 ρ := by
  by_cases h : x ∈ ψ '' ball 0 ρ
  · obtain ⟨v, hv, rfl⟩ := h
    have hv0 : v ≠ 0 := fun h => hx (h ▸ rfl)
    have hv' : ‖v‖ < ρ := by simpa using hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rintro ⟨w, hw, hw'⟩
    rw [radialPush_apply hψ, max_eq_right ((one_le_div hn).2 hv'.le)] at hw'
    have : ρ < ρ := by
      rw [hψ.injective hw', mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne'] at hw
      exact hw
    exact lt_irrefl _ this
  · rwa [radialPush_eq_self hψ h hρ]

/-- The push is continuous away from the centre. -/
lemma continuousOn_radialPush [FiniteDimensional ℝ V] (hψ : IsOpenEmbedding ψ) {ρ : ℝ}
    (hρ : 0 < ρ) : ContinuousOn (radialPush ψ ρ) {ψ 0}ᶜ := by
  have hcl : IsClosed (ψ '' closedBall 0 ρ) :=
    ((isCompact_closedBall 0 ρ).image hψ.continuous).isClosed
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  by_cases h : x ∈ range ψ
  · obtain ⟨v, rfl⟩ := h
    have hv : v ≠ 0 := fun h => hx (h ▸ rfl)
    rw [← hψ.continuousAt_iff, show radialPush ψ ρ ∘ ψ = fun v => ψ ((max 1 (ρ / ‖v‖)) • v) from
      funext (radialPush_apply hψ ρ)]
    exact hψ.continuous.continuousAt.comp ((continuousAt_const.max (continuousAt_const.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hv))).smul continuousAt_id)
  · refine continuousAt_id.congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds (show x ∉ ψ '' closedBall 0 ρ from fun h' =>
      h (image_subset_range _ _ h'))] with y hy
    exact (radialPush_eq_self hψ (fun h' => hy (image_mono ball_subset_closedBall h')) hρ).symm

end Canon.Skein
