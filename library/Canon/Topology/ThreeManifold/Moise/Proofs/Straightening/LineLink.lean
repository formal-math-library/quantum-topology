import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sets that are lines in charts are links

A compact set of a closed smooth manifold that is near each of its points a straight line in some
chart is the image of a smooth link.

## Main results

* `Manifold3.exists_link_of_line_charts`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A compact set which near each of its points is a line in a chart is the image of a link. -/
theorem exists_link_of_line_charts {Z : Set M} (hZ : IsCompact Z)
    (hline : ∀ p ∈ Z, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, p ∈ φ.source ∧
      ∃ D c₀ : EuclideanSpace ℝ (Fin n), D ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, q ∈ Z ↔ ∃ r : ℝ, φ q = c₀ + r • D) :
    ∃ (m : ℕ) (L : Knot.Link (𝓡 n) M m), L.carrier = Z := by
  refine BranchedCover.IsSmoothCurves.exists_link ⟨hZ, fun p hp => ?_⟩
  obtain ⟨φ, hφ, hpφ, D, c₀, hD, hev⟩ := hline p hp
  obtain ⟨r₀, hr₀⟩ := hev.self_of_nhds.1 hp
  obtain ⟨O, hOZ, hO, hpO⟩ := eventually_nhds_iff.1 hev
  have hD' : 0 < ‖D‖ := norm_pos_iff.2 hD
  -- a ball about the point in which the chart reads the set as the line
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (φ.isOpen_inter_preimage_symm hO) (φ p)
    ⟨φ.map_source hpφ, show φ.symm (φ p) ∈ O by rwa [φ.left_inv hpφ]⟩
  set δ : ℝ := ε / ((Real.pi + 1) * ‖D‖) with hδ_def
  have hδ : 0 < δ := by positivity
  have hδD : δ * (Real.pi + 1) * ‖D‖ = ε := by
    rw [hδ_def]
    field_simp
  set α : ℝ → EuclideanSpace ℝ (Fin n) := fun t => φ p + (δ * Real.arctan t) • D
  have hαball : ∀ t, α t ∈ Metric.ball (φ p) ε := fun t => by
    have h1 : |Real.arctan t| < Real.pi + 1 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
        by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩
    rw [mem_ball_iff_norm, show α t - φ p = (δ * Real.arctan t) • D from add_sub_cancel_left _ _,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, ← hδD]
    gcongr
  have hαt : ∀ t, α t ∈ φ.target ∧ φ.symm (α t) ∈ O := fun t => hball (hαball t)
  have hαd : ∀ t, HasDerivAt α ((δ * (1 / (1 + t ^ 2))) • D) t := fun t =>
    (((Real.hasDerivAt_arctan t).const_mul δ).smul_const D).const_add (φ p)
  have hαinj : Injective α := fun s t h => Real.arctan_injective
    (mul_left_cancel₀ hδ.ne' (smul_left_injective ℝ hD (add_left_cancel h)))
  have hαs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ α := by
    have h : ContDiff ℝ ∞ α := contDiff_const.add
      ((contDiff_const.mul (Real.contDiff_arctan)).smul contDiff_const)
    exact h.contMDiff
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) (δ * (Real.pi / 4) * ‖D‖), φ.symm ∘ α,
    φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hpφ, Metric.mem_ball_self (by positivity)⟩,
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp_contMDiff hαs fun t => (hαt t).1,
    fun t _ h => ?_, fun s _ t _ h => hαinj (φ.symm.injOn (hαt s).1 (hαt t).1 h), ?_⟩
  · have heq : (φ ∘ (φ.symm ∘ α)) = α := funext fun s => φ.right_inv (hαt s).1
    have hφd : MDifferentiableAt (𝓡 n) (𝓡 n) φ (φ.symm (α t)) :=
      ((contMDiffAt_of_mem_maximalAtlas hφ (φ.map_target (hαt t).1))).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ α) t :=
      (((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp_contMDiff hαs fun t => (hαt t).1) t
        ).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hφd hγd
    rw [heq, h, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hcomp
    have : deriv α t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, hcomp]
      rfl
    rw [(hαd t).deriv, smul_eq_zero] at this
    rcases this with h' | h'
    · exact absurd h' (by positivity)
    · exact hD h'
  · have harc : ∀ {s}, s ∈ Ioo (-1 : ℝ) 1 ↔ |Real.arctan s| < Real.pi / 4 := fun {s} => by
      rw [abs_lt, ← Real.arctan_one, ← Real.arctan_neg, Real.arctan_strictMono.lt_iff_lt,
        Real.arctan_strictMono.lt_iff_lt]
      exact Iff.rfl
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hα : φ (φ.symm (α s)) = α s := φ.right_inv (hαt s).1
      refine ⟨(hOZ _ (hαt s).2).2 ⟨r₀ + δ * Real.arctan s, ?_⟩, φ.map_target (hαt s).1, ?_⟩
      · rw [hα, show α s = φ p + (δ * Real.arctan s) • D from rfl, hr₀, add_smul, add_assoc]
      · rw [mem_preimage, comp_apply, hα, mem_ball_iff_norm,
          show α s - φ p = (δ * Real.arctan s) • D from add_sub_cancel_left _ _, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        have := harc.1 hs
        gcongr
    · rintro q ⟨hqZ, hqs, hqb⟩
      rw [mem_preimage, mem_ball_iff_norm] at hqb
      have hqO : q ∈ O := by
        have hπ : δ * (Real.pi / 4) * ‖D‖ < ε := by
          rw [← hδD]
          gcongr
          linarith [Real.pi_pos]
        have h := (hball (mem_ball_iff_norm.2 (hqb.trans hπ))).2
        rwa [mem_preimage, φ.left_inv hqs] at h
      obtain ⟨r, hr⟩ := (hOZ q hqO).1 hqZ
      rw [hr, hr₀, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at hqb
      set u := (r - r₀) / δ with hu_def
      have hu : |u| < Real.pi / 4 := by
        rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, mul_comm]
        exact lt_of_mul_lt_mul_right hqb (norm_nonneg D)
      have htan : Real.arctan (Real.tan u) = u := Real.arctan_tan
        (by linarith [(abs_lt.1 hu).1, Real.pi_pos]) (by linarith [(abs_lt.1 hu).2, Real.pi_pos])
      refine ⟨Real.tan u, harc.2 (by rwa [htan]), ?_⟩
      rw [comp_apply, show α (Real.tan u) = φ q by
        show φ p + (δ * Real.arctan (Real.tan u)) • D = φ q
        rw [htan, hu_def, mul_div_cancel₀ _ hδ.ne', hr, hr₀, add_assoc, ← add_smul,
          add_sub_cancel], φ.left_inv hqs]

end Manifold3

end
