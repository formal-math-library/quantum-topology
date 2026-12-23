import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pushing the complement of a knot off the unit tube

The complement of the core of a tube is deformed, keeping the points outside the unit tube fixed,
into the complement of the open unit tube.

## Main results

* `Canon.exists_tubeStretch`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The complement of the core of a tube deforms into the complement of its open unit tube,
fixing the points of the circle `{z} × S¹` for every `z`. -/
theorem exists_tubeStretch {T : Circle × ℂ → X} (hT : IsOpenEmbedding T) {K : Set X}
    (hK : range (fun z : Circle => T (z, 0)) = K) :
    ∃ H : C(ℝ × ↥Kᶜ, X), (∀ p, H (0, p) = p) ∧
      (∀ p, H (1, p) ∉ T '' (univ ×ˢ ball 0 1)) ∧
      ∀ (s : ℝ) (p : ↥Kᶜ) (z : Circle) (w : ℂ), (p : X) = T (z, w) → ‖w‖ = 1 →
        H (s, p) = p := by
  let f : ℝ → Circle × ℂ → X := fun s q =>
    T (q.1, ((1 + s * (max 1 ‖q.2‖⁻¹ - 1) : ℝ) : ℂ) * q.2)
  let G : ℝ → X → X := fun s => Function.extend T (f s) id
  have hin : ∀ s q, G s (T q) = f s q := fun s q => hT.injective.extend_apply (f s) id q
  have hout : ∀ s p, p ∉ range T → G s p = p := fun s p hp =>
    Function.extend_apply' (f s) id p hp
  have hne : ∀ (p : ↥Kᶜ) q, T q = (p : X) → q.2 ≠ 0 := fun p q e h =>
    p.2 (hK.subset ⟨q.1, (congrArg T (show (q.1, (0 : ℂ)) = q from Prod.ext rfl h.symm)).trans e⟩)
  have hfix : ∀ s (q : Circle × ℂ), 1 ≤ ‖q.2‖ → f s q = T q := fun s q hq => by
    have : max 1 ‖q.2‖⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hq)
    simp [f, this]
  have hfar : ∀ s p, p ∉ T '' (univ ×ˢ closedBall 0 1) → G s p = p := fun s p hp => by
    by_cases hr : p ∈ range T
    · obtain ⟨q, rfl⟩ := hr
      rw [hin]
      refine hfix s q (le_of_lt ?_)
      by_contra h
      exact hp ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩, rfl⟩
    · exact hout s p hr
  have hclosed : IsClosed (T '' (univ ×ˢ closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hT.continuous).isClosed
  have hcont : Continuous fun u : ℝ × ↥Kᶜ => G u.1 u.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_
    by_cases hp : (p : X) ∈ T '' (univ ×ˢ closedBall 0 1)
    · obtain ⟨q, -, hq⟩ := hp
      have : Nonempty (Circle × ℂ) := ⟨q⟩
      let e := hT.toOpenPartialHomeomorph T
      have he : ∀ x ∈ range T, T (e.symm x) = x := fun x hx => e.right_inv (by simpa [e] using hx)
      have hep : e.symm p = q := hT.injective ((he _ ⟨q, hq⟩).trans hq.symm)
      have h2 : ContinuousAt (fun u : ℝ × ↥Kᶜ => (u.1, e.symm (u.2 : X))) (s, p) :=
        continuousAt_fst.prodMk ((e.continuousAt_symm (by simp [e, ← hq])).comp
          (continuous_subtype_val.comp continuous_snd).continuousAt)
      have hf : ContinuousAt (fun v : ℝ × Circle × ℂ => f v.1 v.2) (s, q) := by
        refine hT.continuous.continuousAt.comp (ContinuousAt.prodMk (by fun_prop) ?_)
        refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul (by fun_prop)
        exact continuousAt_const.add (continuousAt_fst.mul ((continuousAt_const.max
          ((continuous_snd.comp continuous_snd).norm.continuousAt.inv₀
            (norm_ne_zero_iff.2 (hne p q hq)))).sub continuousAt_const))
      refine (hf.comp_of_eq h2 (by rw [hep])).congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hT.isOpen_range.mem_nhds ⟨q, hq⟩)] with u hu
      show f u.1 (e.symm (u.2 : X)) = G u.1 u.2
      rw [← hin, he (u.2 : X) hu]
    · refine ((continuous_subtype_val.comp continuous_snd).continuousAt).congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds hp)] with u hu
      exact (hfar u.1 _ hu).symm
  refine ⟨⟨fun u => G u.1 u.2, hcont⟩, fun p => ?_, fun p => ?_, fun s p z w e hw => ?_⟩
  · show G 0 p = p
    by_cases hr : (p : X) ∈ range T
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hin]
      simp [f]
    · exact hout 0 _ hr
  · rintro ⟨q, ⟨-, hq⟩, e⟩
    change T q = G 1 p at e
    by_cases hr : (p : X) ∈ range T
    · obtain ⟨q', hq'⟩ := hr
      rw [← hq', hin] at e
      rw [hT.injective e] at hq
      have h0 : 0 < ‖q'.2‖ := norm_pos_iff.2 (hne p q' hq')
      rw [mem_ball_zero_iff, norm_mul, one_mul, add_sub_cancel, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at hq
      refine hq.not_ge ?_
      calc (1 : ℝ) = ‖q'.2‖⁻¹ * ‖q'.2‖ := (inv_mul_cancel₀ h0.ne').symm
        _ ≤ max 1 ‖q'.2‖⁻¹ * ‖q'.2‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le
    · exact hr ⟨q, e.trans (hout 1 _ hr)⟩
  · show G s p = p
    rw [e, hin]
    exact hfix s (z, w) hw.ge

end Canon

end
