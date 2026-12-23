import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Moving a point inside a connected open set

In a space with charts in a finite-dimensional normed space, any point of a connected open set is
carried to any other by a homeomorphism that fixes all points outside the set.

## Main results

* `Canon.exists_homeomorph_move`
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A short vector moves the origin by a homeomorphism fixed outside the unit ball. -/
theorem exists_homeomorph_move_zero {w : E} (hw : ‖w‖ < 1) :
    ∃ r : E ≃ₜ E, r 0 = w ∧ ∀ v ∉ closedBall (0 : E) 1, r v = v := by
  have := FiniteDimensional.complete ℝ E
  set f : E → E := fun v => v + max 0 (1 - ‖v‖) • w with hf
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ ‖w‖₊ := by
    intro u _ v _
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, hf,
      show ∀ a b : ℝ, (u + a • w) - (v + b • w) - (u - v) = (a - b) • w from fun a b => by
        rw [sub_smul]; abel, norm_smul, coe_nnnorm, Real.norm_eq_abs, mul_comm ‖w‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show (1 - ‖u‖) - (1 - ‖v‖) = ‖v‖ - ‖u‖ by ring, norm_sub_rev u v]
    exact abs_norm_sub_norm_le v u
  have hc : Subsingleton E ∨
      ‖w‖₊ < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    have : NontrivialTopology E := inferInstance
    refine .inr ?_
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      show ‖ContinuousLinearMap.id ℝ E‖₊ = 1 from NNReal.eq ContinuousLinearMap.norm_id, inv_one,
      ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hw
  refine ⟨ApproximatesLinearOn.toHomeomorph f happ hc, ?_, fun v hv => ?_⟩
  · show f 0 = w
    simp [hf]
  · show f v = v
    rw [mem_closedBall_zero_iff, not_le] at hv
    simp [hf, max_eq_left (sub_nonpos.2 hv.le)]

variable (E) {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]

include E in
/-- A point of a connected open set of a manifold is carried to every other point of it by a
homeomorphism that fixes the outside. -/
theorem exists_homeomorph_move {U : Set Y} (hU : IsOpen U) (hUc : IsPreconnected U) {x y : Y}
    (hx : x ∈ U) (hy : y ∈ U) : ∃ h : Y ≃ₜ Y, h x = y ∧ ∀ z ∉ U, h z = z := by
  let P : Y → Y → Prop := fun a b => ∃ h : Y ≃ₜ Y, h a = b ∧ ∀ z ∉ U, h z = z
  refine hUc.induction₂ P (fun a ha => ?_) (fun a b c _ _ _ hab hbc => ?_)
    (fun a b _ _ hab => ?_) hx hy
  · refine mem_nhdsWithin_of_mem_nhds ?_
    set φ := chartAt E a
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hU) (φ a)
      ⟨φ.map_source (mem_chart_source E a), by
        rwa [mem_preimage, φ.left_inv (mem_chart_source E a)]⟩
    let ψ : OpenPartialHomeomorph E Y :=
      (OpenPartialHomeomorph.univBall (φ a) ε).trans φ.symm
    have hmem : ∀ v, OpenPartialHomeomorph.univBall (φ a) ε v ∈ φ.target ∩ φ.symm ⁻¹' U :=
      fun v => hball (by
        rw [← OpenPartialHomeomorph.univBall_target (φ a) hε]
        exact OpenPartialHomeomorph.map_source _ (by simp))
    have hψs : ψ.source = univ := eq_univ_of_forall fun v => ⟨by simp, (hmem v).1⟩
    have hψ : IsOpenEmbedding ψ := ψ.isOpenEmbedding hψs
    have hψ0 : ψ 0 = a := by simp [ψ, φ.left_inv (mem_chart_source E a)]
    filter_upwards [(hψ.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, hψ0⟩] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨r, hr0, hr⟩ := exists_homeomorph_move_zero (mem_ball_zero_iff.1 hw)
    obtain ⟨h, hh, hfix⟩ := exists_homeomorph_extend hψ r (isCompact_closedBall 0 1) hr
    refine ⟨h, by rw [← hψ0, hh, hr0], fun z hz => hfix z ?_⟩
    rintro ⟨v, -, rfl⟩
    exact hz (hmem v).2
  · obtain ⟨g, hg, hg'⟩ := hab
    obtain ⟨g', hg₁, hg₁'⟩ := hbc
    exact ⟨g.trans g', by simp [hg, hg₁], fun z hz => by simp [hg' z hz, hg₁' z hz]⟩
  · obtain ⟨g, hg, hg'⟩ := hab
    exact ⟨g.symm, g.symm_apply_eq.2 hg.symm, fun z hz => g.symm_apply_eq.2 (hg' z hz).symm⟩

end Canon
