import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Motions with bounded relative displacement

Points moving on straight lines in `ι → ℝ`, with relative displacements bounded by a multiple of
their distance at every time, are carried from start to end by a homeomorphism of the space: in a
short interval of time the displacement extends to a map of Lipschitz constant less than one.
-/

noncomputable section

open Set
open scoped NNReal

namespace Canon

variable {ι T : Type*} [Fintype ι]

/-- A straight motion with bounded relative displacement is the restriction of a homeomorphism of
the space. -/
theorem exists_homeomorph_of_straightMotion (p d : T → ι → ℝ) {L : ℝ≥0}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, ‖d s - d t‖ ≤ L * ‖(p s + u • d s) - (p t + u • d t)‖) :
    ∃ Θ : (ι → ℝ) ≃ₜ (ι → ℝ), ∀ t, Θ (p t) = p t + d t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L : ℝ)
  have hn0 : (0 : ℝ) < n := L.2.trans_lt hn
  suffices key : ∀ k : ℕ, k ≤ n →
      ∃ Θ : (ι → ℝ) ≃ₜ (ι → ℝ), ∀ t, Θ (p t) = p t + ((k : ℝ) / n) • d t by
    obtain ⟨Θ, hΘ⟩ := key n le_rfl
    exact ⟨Θ, fun t => by rw [hΘ, div_self hn0.ne', one_smul]⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨Homeomorph.refl _, fun t => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨Θ, hΘ⟩ := ih (by omega)
    set u : ℝ := (k : ℝ) / n
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hn0).2 ?_⟩
      exact_mod_cast (show k ≤ n by omega)
    set x : T → ι → ℝ := fun t => p t + u • d t
    classical
    -- the displacement, well defined on the moved points
    let G₀ : (ι → ℝ) → ι → ℝ := fun y =>
      if hy : ∃ t, x t = y then (1 / (n : ℝ)) • d hy.choose else 0
    have hG₀ : ∀ t, G₀ (x t) = (1 / (n : ℝ)) • d t := fun t => by
      have hy : ∃ s, x s = x t := ⟨t, rfl⟩
      have := h u hu hy.choose t
      change ‖_‖ ≤ _ * ‖x hy.choose - x t‖ at this
      rw [hy.choose_spec, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
      simp only [G₀, dif_pos hy, this]
    have hlip : LipschitzOnWith (L * (Real.toNNReal (1 / n))) G₀ (range x) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      rw [hG₀, hG₀, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul,
        Real.coe_toNNReal _ (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (h u hu s t) (by positivity)).trans (le_of_eq (by ring))
    obtain ⟨G, hG, heq⟩ := hlip.extend_pi
    have hlt : L * Real.toNNReal (1 / n) < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_one,
        mul_one_div, div_lt_one hn0]
      exact hn
    obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_add_of_lipschitzWith hG hlt
    refine ⟨Θ.trans Ψ, fun t => ?_⟩
    rw [Homeomorph.trans_apply, hΘ, hΨ, ← heq ⟨t, rfl⟩, hG₀ t, add_assoc, ← add_smul]
    push_cast
    congr 2
    ring

end Canon
