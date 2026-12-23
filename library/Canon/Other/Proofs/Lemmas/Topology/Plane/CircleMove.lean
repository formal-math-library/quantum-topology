import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

/-!
# Moving the unit circle onto a small circle of the plane

A homeomorphism of the plane that is the identity outside a disc carries the unit circle onto a
given circle, smaller than it.

## Main results

* `Canon.exists_homeomorph_unitCircle_onto`: the homeomorphism.
-/

noncomputable section

open Set Metric Function Complex

namespace Canon

/-- The radial bump `y ↦ max 0 (1 - ‖y‖) • y` does not increase distances. -/
theorem norm_radialBump_sub_le (y z : ℂ) :
    ‖max 0 (1 - ‖y‖) • y - max 0 (1 - ‖z‖) • z‖ ≤ ‖y - z‖ := by
  wlog hyz : ‖z‖ ≤ ‖y‖ generalizing y z
  · rw [norm_sub_rev, norm_sub_rev y z]
    exact this z y (le_of_not_ge hyz)
  set a := max 0 (1 - ‖y‖) with ha
  set b := max 0 (1 - ‖z‖) with hb
  have hab : a ≤ b := max_le_max le_rfl (by linarith)
  have hdiff : b - a ≤ ‖y - z‖ := by
    have := norm_sub_norm_le y z
    rcases le_total (1 - ‖z‖) 0 with h | h
    · rw [hb, max_eq_left h] at *
      linarith [le_max_left 0 (1 - ‖y‖), norm_nonneg (y - z)]
    · rw [hb, max_eq_right h]
      linarith [le_max_right 0 (1 - ‖y‖)]
  calc ‖a • y - b • z‖ = ‖a • (y - z) + (a - b) • z‖ := by congr 1; module
    _ ≤ a * ‖y - z‖ + (b - a) * ‖z‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    _ ≤ ‖y - z‖ := by
      by_cases hz : 1 ≤ ‖z‖
      · have hb0 : b = 0 := max_eq_left (by linarith)
        have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) (le_max_left _ _)
        simp [hb0, ha0]
      · have hz' : a + ‖z‖ ≤ 1 := by
          rcases le_total (1 - ‖y‖) 0 with h | h
          · rw [ha, max_eq_left h]; linarith
          · rw [ha, max_eq_right h]; linarith
        nlinarith [norm_nonneg (y - z), norm_nonneg z, le_max_left 0 (1 - ‖y‖)]

/-- A homeomorphism of the plane, the identity outside a disc, carries the unit circle onto the
circle about `c` of radius `ρ`, for `ρ` less than one. -/
theorem exists_homeomorph_unitCircle_onto (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (h : ℂ ≃ₜ ℂ) (R : ℝ), 0 < R ∧ (∀ x, R ≤ ‖x‖ → h x = x) ∧
      h '' sphere 0 1 = sphere c ρ := by
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ 1 + ‖c‖ < ρ * R :=
    ⟨max 2 ((2 + ‖c‖) / ρ), by linarith [le_max_left 2 ((2 + ‖c‖) / ρ)], by
      have := mul_le_mul_of_nonneg_left (le_max_right 2 ((2 + ‖c‖) / ρ)) hρ.le
      rw [mul_div_cancel₀ _ hρ.ne'] at this
      linarith⟩
  have hR0 : 0 < R := zero_lt_one.trans hR1
  set a : ℂ := (R - 1)⁻¹ • c with ha
  set k : ℝ := (1 - ρ) * (R / (R - 1)) with hk
  have hd : 0 < R - 1 := sub_pos.2 hR1
  have hk0 : 0 ≤ k := by positivity
  have hak : k + ‖a‖ < 1 := by
    rw [ha, hk, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le), ← mul_div_assoc,
      ← div_eq_inv_mul, ← add_div, div_lt_one hd]
    nlinarith
  set q : NNReal := ⟨k + ‖a‖, add_nonneg hk0 (norm_nonneg _)⟩
  have hq : q < 1 := hak
  set g : ℂ → ℝ := fun y => max 0 (1 - ‖y‖)
  set f : ℂ → ℂ := fun y => y + (g y • a - k • (g y • y))
  have hf : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ q := by
    intro y _ z _
    have e : f y - f z - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (y - z) =
        (g y - g z) • a - k • (g y • y - g z • z) := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      module
    have hg : |g y - g z| ≤ ‖y - z‖ :=
      calc |g y - g z| ≤ max |0 - 0| |(1 - ‖y‖) - (1 - ‖z‖)| := abs_max_sub_max_le_max _ _ _ _
        _ ≤ ‖y - z‖ := max_le (by simp) (by
            rw [show (1 - ‖y‖) - (1 - ‖z‖) = ‖z‖ - ‖y‖ by ring, abs_sub_comm]
            exact abs_norm_sub_norm_le y z)
    rw [e]
    show _ ≤ (k + ‖a‖) * ‖y - z‖
    rw [add_mul, add_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left hg (norm_nonneg a)
    · rw [norm_smul, Real.norm_of_nonneg hk0]
      exact mul_le_mul_of_nonneg_left (norm_radialBump_sub_le y z) hk0
  let F : ℂ ≃ₜ ℂ := hf.toHomeomorph f (.inr (by simpa using hq))
  let S : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero R hR0.ne'
  have hS : ∀ x, (S.symm.trans (F.trans S)) x = R • f (R⁻¹ • x) := fun x => rfl
  refine ⟨S.symm.trans (F.trans S), R, hR0, fun x hx => ?_, ?_⟩
  · have h1 : 1 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← div_eq_inv_mul,
        le_div_iff₀ hR0, one_mul]
      exact hx
    rw [hS]
    show R • (R⁻¹ • x + (max 0 (1 - ‖R⁻¹ • x‖) • a - _)) = x
    rw [max_eq_left (sub_nonpos.2 h1), zero_smul, zero_sub]
    show R • (R⁻¹ • x + -(k • (max 0 (1 - ‖R⁻¹ • x‖) • R⁻¹ • x))) = x
    rw [max_eq_left (sub_nonpos.2 h1), zero_smul, smul_zero, neg_zero, add_zero,
      smul_inv_smul₀ hR0.ne']
  · have hval : ∀ x : ℂ, ‖x‖ = 1 → (S.symm.trans (F.trans S)) x = c + ρ • x := fun x hx => by
      have hg' : g (R⁻¹ • x) = (R - 1) / R := by
        simp only [g]
        rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hR0.le),
          max_eq_right (sub_nonneg.2 (inv_le_one_of_one_le₀ hR1.le))]
        field_simp
      rw [hS]
      show R • (R⁻¹ • x + (g (R⁻¹ • x) • a - k • (g (R⁻¹ • x) • (R⁻¹ • x)))) = _
      rw [hg', ha, hk]
      match_scalars <;> field_simp <;> ring
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx
      simp [hval x hx, hx, abs_of_pos hρ]
    · intro hy
      rw [mem_sphere_iff_norm] at hy
      refine ⟨ρ⁻¹ • (y - c), ?_, ?_⟩
      · simp [hy, abs_of_pos hρ, hρ.ne']
      · rw [hval _ (by simp [hy, abs_of_pos hρ, hρ.ne']), smul_inv_smul₀ hρ.ne']
        abel

end Canon
