/-
Tests for solutions at a tangential base point.
-/
import Canon.Published2.TangentialSolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for solutions at a tangential base point

Without a regular part the solution is `t ^ C`.  Two solutions agree near the base point.  In the
real numbers the solution for the residue `2` and the regular part `1` is `t² eᵗ`, and its double is
no solution at the tangential base point.
-/

namespace Published2.TangentialSolution.Sanity

open Filter Set Topology NormedSpace

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The solution of `G' = (C / t) G` is `t ^ C`. -/
theorem isTangentialSolution_pow (C : A) (b : ℝ) :
    IsTangentialSolution C 0 b fun t => exp (Real.log t • C) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  constructor
  · intro t ht
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) C (Real.log t)).scomp t
      (Real.hasDerivAt_log ht.1.ne')
    have e : (t⁻¹ • C + (0 : ℝ → A) t) * exp (Real.log t • C) =
        t⁻¹ • (C * exp (Real.log t • C)) := by simp
    rw [e]
    exact h
  · refine tendsto_const_nhds.congr fun t => ?_
    rw [← exp_add_of_commute, neg_smul, neg_add_cancel, exp_zero]
    exact ((Commute.refl C).smul_left _).smul_right _

/-- **Uniqueness.**  Two solutions at the tangential base point agree near `0`. -/
theorem eventuallyEq {C : A} {R : ℝ → A} {b : ℝ} (hb : 0 < b) {G H : ℝ → A}
    (hG : IsTangentialSolution C R b G) (hH : IsTangentialSolution C R b H) :
    G =ᶠ[𝓝[>] 0] H := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (G t) := by
    filter_upwards [hG.2.eventually (Units.isOpen.mem_nhds isUnit_one)] with t ht
    have h := (isUnit_exp (-Real.log t • C))
    exact (Units.isUnit_units_mul h.unit _).1 ht
  obtain ⟨c, hc, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hd : ∀ t ∈ Ioo 0 (min b c), HasDerivAt (fun t => Ring.inverse (G t) * H t) 0 t := by
    intro t ht
    obtain ⟨u, hu⟩ := h2 ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have ht' : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have h3 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
    rw [hu] at h3
    have h4 := (h3.comp_hasDerivAt t (hG.1 t ht')).mul (hH.1 t ht')
    have e : (-ContinuousLinearMap.mulLeftRight ℝ A ↑u⁻¹ ↑u⁻¹) ((t⁻¹ • C + R t) * G t) * H t +
        (Ring.inverse ∘ G) t * ((t⁻¹ • C + R t) * H t) = 0 := by
      rw [Function.comp_apply, ← hu, Ring.inverse_unit]
      simp [mul_assoc]
    rw [e] at h4
    exact h4
  have hε : 0 < min b c := lt_min hb hc
  obtain ⟨K, hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => (hd t ht).deriv
  have hGK : ∀ t ∈ Ioo 0 (min b c), H t = G t * K := fun t ht => by
    rw [← hK t ht, ← mul_assoc, Ring.mul_inverse_cancel _ (h2 ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩),
      one_mul]
  have hK1 : K = 1 := by
    have h5 := hG.2.mul_const K
    rw [one_mul] at h5
    refine tendsto_nhds_unique h5 (hH.2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [hGK t ht, mul_assoc]
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  rw [hGK t ht, hK1, mul_one]

/-- In the real numbers. -/
theorem isTangentialSolution_real :
    IsTangentialSolution (2 : ℝ) (fun _ => 1) 1 (fun t => t ^ 2 * Real.exp t) ∧
      ¬ IsTangentialSolution (2 : ℝ) (fun _ => 1) 1 (fun t => 2 * (t ^ 2 * Real.exp t)) := by
  have h : Tendsto (fun t : ℝ => exp (-Real.log t • (2 : ℝ)) * (t ^ 2 * Real.exp t)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
      have := Real.continuous_exp.tendsto 0
      rw [Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.exp_eq_exp_ℝ, smul_eq_mul, neg_mul, Real.exp_neg, mul_two, Real.exp_add,
      Real.exp_log ht, ← pow_two, inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')]
  refine ⟨⟨fun t ht => ?_, h⟩, fun h' => ?_⟩
  · refine ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    have := ht.1.ne'
    rw [smul_eq_mul]
    field_simp
    ring
  · have h3 := h.const_mul 2
    have h4 := tendsto_nhds_unique (h3.congr fun t => by ring) h'.2
    norm_num at h4

end Published2.TangentialSolution.Sanity
