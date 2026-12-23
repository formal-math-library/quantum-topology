import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A ball in a chart collapsed to its centre

Taking the closed unit ball of a chart out of a set that contains the chart leaves what taking
out its centre leaves, up to homeomorphism: radially the ball is blown up from the centre and the
set stays fixed outside the ball of radius two.

## Main results

* `Canon.exists_homeomorph_sdiff_image_closedBall`
-/

noncomputable section

open Set Function Metric Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]

/-- The outside of the unit ball drawn into the space without the origin. -/
private def collapse (v : E) : E := min 1 (2 - 2 / ‖v‖) • v

/-- The space without the origin blown up to the outside of the unit ball. -/
private def blowUp (v : E) : E := max 1 (1 / 2 + 1 / ‖v‖) • v

private lemma collapse_of_two_le {v : E} (h : 2 ≤ ‖v‖) : collapse v = v := by
  have : 2 / ‖v‖ ≤ 1 := (div_le_one (by linarith)).2 h
  rw [collapse, min_eq_left (by linarith), one_smul]

private lemma blowUp_of_two_le {v : E} (h : 2 ≤ ‖v‖) : blowUp v = v := by
  have : 1 / ‖v‖ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h
  rw [blowUp, max_eq_left (by linarith), one_smul]

private lemma blowUp_collapse {v : E} (h : 1 < ‖v‖) :
    collapse v ≠ 0 ∧ blowUp (collapse v) = v := by
  set r := ‖v‖
  have hr : 0 < r := by linarith
  have hv : v ≠ 0 := norm_pos_iff.1 hr
  have hc : 0 < min 1 (2 - 2 / r) := lt_min one_pos (by
    linarith [(div_lt_iff₀ hr).2 (show 2 < 2 * r by linarith)])
  refine ⟨smul_ne_zero hc.ne' hv, ?_⟩
  rw [blowUp, collapse, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  rcases le_or_gt 2 r with h2 | h2
  · have e : min 1 (2 - 2 / r) = 1 := min_eq_left (by linarith [(div_le_one hr).2 h2])
    have := one_div_le_one_div_of_le two_pos h2
    rw [e, one_mul, max_eq_left (by linarith), one_mul, one_smul]
  · have e : min 1 (2 - 2 / r) = 2 - 2 / r :=
      min_eq_right (by linarith [(one_lt_div hr).2 h2])
    have h3 : (2 - 2 / r) * r = 2 * r - 2 := by field_simp
    have h4 : 1 / 2 ≤ 1 / (2 * r - 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [e, h3, max_eq_right (by linarith),
      show (1 / 2 + 1 / (2 * r - 2)) * (2 - 2 / r) = 1 by
        have h5 : 2 * r - 2 ≠ 0 := by linarith
        rw [show (1 : ℝ) / 2 + 1 / (2 * r - 2) = r / (2 * r - 2) by
            rw [div_add_div _ _ two_ne_zero h5,
              div_eq_div_iff (mul_ne_zero two_ne_zero h5) h5]
            ring,
          show 2 - 2 / r = (2 * r - 2) / r by field_simp,
          div_mul_div_comm, mul_comm, div_self (mul_ne_zero h5 hr.ne')], one_smul]

private lemma collapse_blowUp {v : E} (h : v ≠ 0) :
    1 < ‖blowUp v‖ ∧ collapse (blowUp v) = v := by
  set r := ‖v‖
  have hr : 0 < r := norm_pos_iff.2 h
  have hd : 0 < max 1 (1 / 2 + 1 / r) := lt_max_of_lt_left one_pos
  have hn : ‖blowUp v‖ = max 1 (1 / 2 + 1 / r) * r := by
    rw [blowUp, norm_smul, Real.norm_of_nonneg hd.le]
  rcases le_or_gt 2 r with h2 | h2
  · rw [blowUp_of_two_le h2, collapse_of_two_le h2]
    exact ⟨by linarith, rfl⟩
  have h3 : 1 / 2 ≤ 1 / r := one_div_le_one_div_of_le hr h2.le
  rw [max_eq_right (by linarith), add_mul, div_mul_cancel₀ 1 hr.ne'] at hn
  refine ⟨by rw [hn]; linarith, ?_⟩
  have hden : 0 < 1 / 2 * r + 1 := by linarith
  rw [collapse, hn, min_eq_right (by
      linarith [(one_lt_div hden).2 (show 1 / 2 * r + 1 < 2 by linarith)]),
    blowUp, max_eq_right (by linarith), smul_smul,
    show (2 - 2 / (1 / 2 * r + 1)) * (1 / 2 + 1 / r) = 1 by
      field_simp
      ring, one_smul]

variable {f : E → X}

omit [NormedSpace ℝ E] in
private lemma continuousAt_extend [ProperSpace E] [T2Space X] (hf : IsOpenEmbedding f) {k : E → E}
    (hfix : ∀ v, 2 ≤ ‖v‖ → k v = v) {x : X} (hx : ∀ v, f v = x → ContinuousAt k v) :
    ContinuousAt (extend f (f ∘ k) id) x := by
  by_cases h : x ∈ range f
  · obtain ⟨v, rfl⟩ := h
    rw [← hf.continuousAt_iff, extend_comp hf.injective]
    exact hf.continuous.continuousAt.comp (hx v rfl)
  · refine continuousAt_id.congr (Filter.eventuallyEq_of_mem
      (((isCompact_closedBall (0 : E) 2).image hf.continuous).isClosed.isOpen_compl.mem_nhds
        fun hm ↦ h (image_subset_range _ _ hm)) fun y hy ↦ ?_)
    by_cases hy' : y ∈ range f
    · obtain ⟨w, rfl⟩ := hy'
      rw [hf.injective.extend_apply, comp_apply, hfix w, id]
      by_contra hw
      exact hy ⟨w, mem_closedBall_zero_iff.2 (le_of_not_ge hw), rfl⟩
    · rw [extend_apply' _ _ _ hy']

/-- A set that contains a chart, without the closed unit ball of the chart, is homeomorphic to
the set without the centre. -/
theorem exists_homeomorph_sdiff_image_closedBall [ProperSpace E] [T2Space X]
    (hf : IsOpenEmbedding f) {U : Set X} (hU : range f ⊆ U) :
    Nonempty (↥(U \ f '' closedBall 0 1) ≃ₜ ↥(U \ {f 0})) := by
  set F := extend f (f ∘ collapse) id
  set G := extend f (f ∘ blowUp) id
  have hF : ∀ v, F (f v) = f (collapse v) := hf.injective.extend_apply _ _
  have hG : ∀ v, G (f v) = f (blowUp v) := hf.injective.extend_apply _ _
  have hout : ∀ {v}, f v ∈ U \ f '' closedBall 0 1 → 1 < ‖v‖ := fun h ↦
    not_le.1 fun hv ↦ h.2 ⟨_, mem_closedBall_zero_iff.2 hv, rfl⟩
  have hne : ∀ {v}, f v ∈ U \ {f 0} → v ≠ 0 := fun h e ↦ h.2 (e ▸ rfl)
  have hFm : ∀ x ∈ U \ f '' closedBall 0 1, F x ∈ U \ {f 0} ∧ G (F x) = x := by
    intro x hx
    by_cases h : x ∈ range f
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨h0, hv⟩ := blowUp_collapse (hout hx)
      rw [hF, hG, hv]
      exact ⟨⟨hU (mem_range_self _), fun e ↦ h0 (hf.injective e)⟩, rfl⟩
    · have e : F x = x := extend_apply' _ _ _ h
      rw [e]
      exact ⟨⟨hx.1, fun e' ↦ h ⟨0, (mem_singleton_iff.1 e').symm⟩⟩, extend_apply' _ _ _ h⟩
  have hGm : ∀ x ∈ U \ {f 0}, G x ∈ U \ f '' closedBall 0 1 ∧ F (G x) = x := by
    intro x hx
    by_cases h : x ∈ range f
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨h1, hv⟩ := collapse_blowUp (hne hx)
      rw [hG, hF, hv]
      refine ⟨⟨hU (mem_range_self _), ?_⟩, rfl⟩
      rintro ⟨w, hw, e⟩
      rw [hf.injective e, mem_closedBall_zero_iff] at hw
      linarith
    · have e : G x = x := extend_apply' _ _ _ h
      rw [e]
      exact ⟨⟨hx.1, fun hm ↦ h (image_subset_range _ _ hm)⟩, extend_apply' _ _ _ h⟩
  have hFc : ∀ x : ↥(U \ f '' closedBall 0 1), ContinuousAt F x := fun x ↦
    continuousAt_extend hf (fun _ ↦ collapse_of_two_le) fun v hv ↦ by
      have : ‖v‖ ≠ 0 := (zero_lt_one.trans (hout (hv ▸ x.2))).ne'
      exact (continuousAt_const.min (continuousAt_const.sub
        (continuousAt_const.div continuous_norm.continuousAt this))).smul continuousAt_id
  have hGc : ∀ x : ↥(U \ {f 0}), ContinuousAt G x := fun x ↦
    continuousAt_extend hf (fun _ ↦ blowUp_of_two_le) fun v hv ↦ by
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (hne (hv ▸ x.2))
      exact (continuousAt_const.max (continuousAt_const.add
        (continuousAt_const.div continuous_norm.continuousAt this))).smul continuousAt_id
  exact ⟨{ toFun := fun x ↦ ⟨F x, (hFm x x.2).1⟩
           invFun := fun x ↦ ⟨G x, (hGm x x.2).1⟩
           left_inv := fun x ↦ Subtype.ext (hFm x x.2).2
           right_inv := fun x ↦ Subtype.ext (hGm x x.2).2
           continuous_toFun := (continuous_iff_continuousAt.2 fun x ↦
             (hFc x).comp continuous_subtype_val.continuousAt).subtype_mk _
           continuous_invFun := (continuous_iff_continuousAt.2 fun x ↦
             (hGc x).comp continuous_subtype_val.continuousAt).subtype_mk _ }⟩

end Canon

end
