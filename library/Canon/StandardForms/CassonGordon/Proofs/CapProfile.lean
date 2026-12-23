/-
The profile of the caps of a cut along a disc.
-/
import Canon.Bridge.Proofs.Waldhausen.DiscSystem

/-!
# The caps of the handle model as graphs

Read in a slab with its height scaled to `1`, the caps of the handle model are the graphs `±σ` of a
continuous positive function of the closed disc, equal to `1` on the circle: the model is not
negative outside them over the disc, and not positive between them or beside the disc.

## Main results

* `StandardForms.CassonGordon.exists_capProfile`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise

noncomputable section

namespace StandardForms.CassonGordon

/-- The exponential glue increases strictly from the origin on. -/
theorem strictMonoOn_expNegInvGlue : StrictMonoOn expNegInvGlue (Ici (0 : ℝ)) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rcases hx.eq_or_lt with rfl | hx
  · rw [expNegInvGlue.zero_of_nonpos le_rfl]
    exact expNegInvGlue.pos_of_pos hxy
  · have hy' := hx.trans hxy
    simp only [expNegInvGlue, not_le.2 hx, not_le.2 hy', if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hx hxy))

/-- An inverse of the glue on `[0, 1]`: nonpositive arguments stand below its values and larger
ones above. -/
theorem exists_inverse_glue :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 ((2 * Real.exp 1)⁻¹)) ∧
      ∀ b ∈ Icc (0 : ℝ) (2 * Real.exp 1)⁻¹, 0 ≤ φ b ∧ φ b < 1 ∧ (b = 0 → φ b = 0) ∧
        ∀ x, (expNegInvGlue x ≤ b ↔ x ≤ φ b) ∧ (0 < b → (b ≤ expNegInvGlue x ↔ φ b ≤ x)) := by
  set E := expNegInvGlue
  have hE1 : E 1 = (Real.exp 1)⁻¹ := by simp [E, expNegInvGlue, Real.exp_neg]
  have hle : (2 * Real.exp 1)⁻¹ < E 1 := by
    rw [hE1]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  have hc : ContinuousOn E (Icc 0 1) := (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
  have hsurj : Icc 0 (2 * Real.exp 1)⁻¹ ⊆ E '' Icc 0 1 := fun b hb =>
    intermediate_value_Icc zero_le_one hc
      ⟨(expNegInvGlue.zero_of_nonpos le_rfl).trans_le hb.1, hb.2.trans hle.le⟩
  have hi : InjOn E (Icc 0 1) := strictMonoOn_expNegInvGlue.injOn.mono fun x hx => hx.1
  refine ⟨invFunOn E (Icc 0 1),
    (continuousOn_invFunOn isCompact_Icc hc hi).mono hsurj, fun b hb => ?_⟩
  have hmem := invFunOn_mem (hsurj hb)
  have heq := invFunOn_eq (hsurj hb)
  set v := invFunOn E (Icc 0 1) b
  have h0 : b = 0 → v = 0 := fun hb0 => hi hmem (left_mem_Icc.2 zero_le_one)
    (heq.trans (hb0.trans (expNegInvGlue.zero_of_nonpos le_rfl).symm))
  refine ⟨hmem.1, hmem.2.lt_of_ne fun h1 => ?_, h0, fun x => ?_⟩
  · rw [h1] at heq
    exact (hb.2.trans_lt hle).ne heq.symm
  rcases le_total x 0 with hx | hx
  · have hEx : E x = 0 := expNegInvGlue.zero_of_nonpos hx
    refine ⟨⟨fun _ => hx.trans hmem.1, fun _ => hEx.trans_le hb.1⟩, fun hb0 => ?_⟩
    have hv : 0 < v := hmem.1.lt_of_ne fun hv => hb0.ne' (by
      rw [← heq, ← hv]
      exact expNegInvGlue.zero_of_nonpos le_rfl)
    exact ⟨fun h => absurd (h.trans_eq hEx) hb0.not_ge,
      fun h => absurd (h.trans hx) hv.not_ge⟩
  · exact ⟨by rw [← heq]; exact strictMonoOn_expNegInvGlue.le_iff_le hx hmem.1,
      fun _ => by rw [← heq]; exact strictMonoOn_expNegInvGlue.le_iff_le hmem.1 hx⟩

/-- **The profile of the caps.** -/
theorem exists_capProfile :
    ∃ σ : ℂ → ℝ, ContinuousOn σ (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, 0 < σ z ∧ σ z ≤ 1 ∧ (‖z‖ = 1 → σ z = 1)) ∧
      ∀ τ, 0 < τ → ∀ (z : ℂ) (u : ℝ),
        (0 ≤ handleModel τ (z, τ * u) ↔ ‖z‖ ≤ 1 ∧ σ z ≤ |u|) ∧
        (|u| ≤ 1 → (handleModel τ (z, τ * u) ≤ 0 ↔ 1 ≤ ‖z‖ ∨ |u| ≤ σ z)) := by
  obtain ⟨φ, hφc, hφ⟩ := exists_inverse_glue
  set k : ℝ := 2 * Real.exp 1
  have hk : 0 < k := by positivity
  set b : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) / k
  have hbI : ∀ z ∈ closedBall (0 : ℂ) 1, b z ∈ Icc 0 k⁻¹ := fun z hz => by
    have hz' := mem_closedBall_zero_iff.1 hz
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg z) hz'
    refine ⟨div_nonneg (by linarith) hk.le, ?_⟩
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z]) hk.le
  refine ⟨fun z => Real.sqrt (1 - φ (b z)), ?_, fun z hz => ?_, fun τ hτ z u => ?_⟩
  · exact (continuousOn_const.sub (hφc.comp
      ((continuous_const.sub (continuous_norm.pow 2)).div_const k).continuousOn hbI)).sqrt
  · obtain ⟨h0, h1, h2, -⟩ := hφ _ (hbI z hz)
    refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_one.2 (by linarith), fun hz1 => ?_⟩
    simp only [h2 (show b z = 0 by simp [b, hz1]), sub_zero, Real.sqrt_one]
  have hm : handleModel τ (z, τ * u) = k * (b z - expNegInvGlue (1 - u ^ 2)) := by
    simp only [handleModel, b, k]
    rw [mul_div_cancel_left₀ u hτ.ne']
    field_simp
  rw [hm, mul_nonneg_iff_of_pos_left hk, sub_nonneg, ← neg_nonneg, ← mul_neg,
    mul_nonneg_iff_of_pos_left hk, neg_nonneg, sub_nonpos]
  by_cases hz : ‖z‖ ≤ 1
  · obtain ⟨h0, h1, h2, h3⟩ := hφ _ (hbI z (mem_closedBall_zero_iff.2 hz))
    obtain ⟨hle, hge⟩ := h3 (1 - u ^ 2)
    refine ⟨?_, fun hu => ?_⟩
    · rw [hle, and_iff_right hz, Real.sqrt_le_left (abs_nonneg u), sq_abs]
      constructor <;> intro <;> linarith
    · rcases hz.eq_or_lt with hz1 | hz1
      · have hb0 : b z = 0 := by simp [b, hz1]
        exact iff_of_true (hb0.trans_le (expNegInvGlue.nonneg _)) (Or.inl hz1.ge)
      · have hb0 : 0 < b z := div_pos (by nlinarith [norm_nonneg z]) hk
        rw [or_iff_right hz1.not_ge, Real.le_sqrt (abs_nonneg u) (by linarith), sq_abs,
          hge hb0]
        constructor <;> intro <;> linarith
  · have hb : b z < 0 := div_neg_of_neg_of_pos (by nlinarith [not_le.1 hz]) hk
    refine ⟨iff_of_false (fun h => hb.not_ge ((expNegInvGlue.nonneg _).trans h)) fun h => hz h.1,
      fun _ => iff_of_true (hb.le.trans (expNegInvGlue.nonneg _)) (Or.inl (not_le.1 hz).le)⟩

end StandardForms.CassonGordon
