import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.PlaneTangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two sides of a disc with marked top and bottom

When the top and the bottom of the disc are marked, the boundary of the punctured disc has a left
and a right side, and the induced orientation climbs on the right and descends on the left.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.DiscTangle

open SmoothDisc

variable {P : Finset SmoothDisc}

lemma mem_marked_of_val {p : SmoothDisc} (hp : p ∈ P) (z : (discSurface P).punctured) :
    SmoothDisc.val z.1 ≠ p.val := fun h => z.2 ((val_injective h) ▸ hp)

/-- A point of the boundary of the punctured disc off two opposite marked points is off the
axis between them. -/
lemma val_zero_ne (htop : point 0 1 ∈ P) (hbot : point 0 (-1) ∈ P)
    {z : (discSurface P).punctured} (hz : ‖SmoothDisc.val z.1‖ = 1) :
    SmoothDisc.val z.1 0 ≠ 0 := fun h0 => by
  have h1 : SmoothDisc.val z.1 1 ^ 2 = 1 := by
    have := norm_sq_plane (SmoothDisc.val z.1)
    rw [hz, h0] at this
    linarith
  rcases sq_eq_one_iff.1 h1 with h | h
  · exact mem_marked_of_val htop z (plane_ext (by simpa using h0) (by simpa using h))
  · exact mem_marked_of_val hbot z (plane_ext (by simpa using h0) (by simpa using h))

/-- A point precedes another along the boundary of a disc with marked top and bottom only if it
is below on the right side or above on the left side. -/
lemma precedes_sides (htop : point 0 1 ∈ P) (hbot : point 0 (-1) ∈ P)
    {x y : (discSurface P).carrier} (h : MarkedSurface.BoundaryPrecedes x y) :
    (0 < SmoothDisc.val x 0 ∧ 0 < SmoothDisc.val y 0 ∧
        SmoothDisc.val x 1 < SmoothDisc.val y 1) ∨
      (SmoothDisc.val x 0 < 0 ∧ SmoothDisc.val y 0 < 0 ∧
        SmoothDisc.val y 1 < SmoothDisc.val x 1) := by
  obtain ⟨γ, s, t, hsm, hs, hst, ht, rfl, rfl, hγ⟩ := h
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => SmoothDisc.val (γ u)
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f u ∧
      ‖f u‖ = 1 ∧ f u 0 * deriv f u 0 + f u 1 * deriv f u 1 = 0 ∧
        0 < cross (f u) (deriv f u) ∧ f u 0 ≠ 0 := by
    intro u hu
    have hc := contDiffAt_val_comp (n := ∞) ((hsm u hu).contMDiffAt (Ioo_mem_nhds hu.1 hu.2))
    have hdiff : DifferentiableAt ℝ (val ∘ γ) u := hc.differentiableAt (by simp)
    obtain ⟨hm, hp⟩ := hγ u hu
    have e : mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u (1 : ℝ) = chartJac (γ u) (deriv f u) := by
      erw [mfderiv_of_plane hdiff]
      show chartJac (γ u) (fderiv ℝ (val ∘ γ) u 1) = _
      rw [fderiv_apply_one_eq_deriv]
      rfl
    rw [e] at hp
    obtain ⟨h1, h2, h3⟩ := isPositiveBoundaryVector_chartJac_iff.1 hp
    exact ⟨hdiff, h1, h2, h3, val_zero_ne (z := ⟨γ u, hm⟩) htop hbot h1⟩
  have hcont : ContinuousOn f (Icc s t) := fun u hu =>
    (hd u (hsub hu)).1.continuousAt.continuousWithinAt
  have hx : ContinuousOn (fun u => f u 0) (Icc s t) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hcont
  have hy : ContinuousOn (fun u => f u 1) (Icc s t) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hcont
  have hderiv : ∀ u ∈ Icc s t, HasDerivAt (fun v => f v 1) (deriv f u 1) u ∧
      0 < f u 0 * deriv f u 1 := fun u hu => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hd u (hsub hu)
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u h0.hasDerivAt,
      ?_⟩
    have hn := norm_sq_plane (f u)
    rw [h1] at hn
    unfold cross at h3
    have key : f u 0 * deriv f u 1 = f u 0 ^ 2 * (f u 0 * deriv f u 1 - f u 1 * deriv f u 0) := by
      linear_combination (f u 0 * deriv f u 1) * hn + (f u 1 * f u 0) * h2
    rw [key]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h4))) h3
  have hnz : ∀ u ∈ Icc s t, f u 0 ≠ 0 := fun u hu => (hd u (hsub hu)).2.2.2.2
  rcases (hnz s (left_mem_Icc.2 hst.le)).lt_or_gt with hneg | hpos
  · have hall : ∀ u ∈ Icc s t, f u 0 < 0 := fun u hu => by
      by_contra hn
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hu.1 (hx.mono (Icc_subset_Icc_right hu.2))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg.le, not_lt.1 hn⟩)
      exact hnz v ⟨hv.1, hv.2.trans hu.2⟩ hv0
    refine .inr ⟨hneg, hall t (right_mem_Icc.2 hst.le), ?_⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc s t) hy (fun u hu => ?_)
      (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
    rw [interior_Icc] at hu
    obtain ⟨h1, h2⟩ := hderiv u (Ioo_subset_Icc_self hu)
    rw [h1.deriv]
    exact neg_of_mul_pos_right h2 (hall u (Ioo_subset_Icc_self hu)).le
  · have hall : ∀ u ∈ Icc s t, 0 < f u 0 := fun u hu => by
      by_contra hn
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.1 (hx.mono (Icc_subset_Icc_right hu.2))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hn, hpos.le⟩)
      exact hnz v ⟨hv.1, hv.2.trans hu.2⟩ hv0
    refine .inl ⟨hpos, hall t (right_mem_Icc.2 hst.le), ?_⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc s t) hy (fun u hu => ?_)
      (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
    rw [interior_Icc] at hu
    obtain ⟨h1, h2⟩ := hderiv u (Ioo_subset_Icc_self hu)
    rw [h1.deriv]
    exact pos_of_mul_pos_right h2 (hall u (Ioo_subset_Icc_self hu)).le

end Canon.Skein.DiscTangle

end
