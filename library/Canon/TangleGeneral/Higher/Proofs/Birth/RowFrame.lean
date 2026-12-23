import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.TangleGeneral.Higher.Proofs.Birth.RowEquiv

/-!
# The coordinates of birth data whose rows see the axis

Let data be a birth of indices `p` and `p + 1`, let the Hessian be positive on the nonzero vectors
whose rows up to `p` vanish and let the last of these rows rise with the cubic term along the
kernel.  Then the rows extend to coordinates with the signs of a birth along `p`.

## Main results

* `TangleGeneral.Higher.exists_rowEquiv_of_isBirth`: the coordinates and the axis vector.
-/

open Module CobordismGeneral
open scoped Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {n : ℕ}

/-- **The coordinates at a birth by its rows.** -/
theorem exists_rowEquiv_of_isBirth {J : CriticalData (n + 1)} (hJ : J.IsRegular) {p : Fin (n + 1)}
    (hb : J.IsBirth p) (R : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
    (hpos : ∀ u, u ≠ 0 → (∀ i, i ≤ p → R u i = 0) → 0 < J.hessian u u)
    (hrise : ∀ v, v ≠ 0 → (∀ w, J.hessian v w = 0) → 0 < R v p * J.cubic v) :
    ∃ (e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (u₀ : Fin (n + 1) → ℝ),
      (∀ i, i ≤ p → ∀ u, R u i = e u i) ∧
      (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → J.hessian (e.symm v) (e.symm v) < 0) ∧
      (∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < J.hessian (e.symm v) (e.symm v)) ∧
      e u₀ p = 1 ∧ (∀ w, J.hessian u₀ w = 0) ∧ 0 < J.cubic u₀ := by
  obtain ⟨-, P, v, -, hP, hPv, hv, hker, -⟩ := hb
  have hr := hrise v hv hker
  have hRv : R v p ≠ 0 := fun h0 ↦ by simp [h0] at hr
  let u₀ : Fin (n + 1) → ℝ := (R v p)⁻¹ • v
  have hRu₀ : R u₀ p = 1 := by simp [u₀, hRv]
  have hker₀ : ∀ w, J.hessian u₀ w = 0 := fun w ↦ by
    rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, hker, smul_zero]
  have hcub : 0 < J.cubic u₀ := by
    rw [hJ.cubic_smul, show (R v p)⁻¹ ^ 3 * J.cubic v =
      ((R v p)⁻¹ ^ 2) ^ 2 * (R v p * J.cubic v) by field_simp]
    exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero 2 (inv_ne_zero hRv))) hr
  have hvP : v ∉ LinearMap.range P := fun ⟨w, hw⟩ ↦ hv (by
    rw [← hw, hP.idempotent] at hPv
    rw [← hw, hPv])
  have hN : finrank ℝ (LinearMap.range P ⊔ (ℝ ∙ v) : Submodule ℝ (Fin (n + 1) → ℝ)) =
      (p : ℕ) + 1 := by
    have hd : LinearMap.range P ⊓ (ℝ ∙ v) = ⊥ := disjoint_iff.1
      (Submodule.disjoint_span_singleton' hv |>.2 hvP)
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P) (ℝ ∙ v)
    rw [hd, finrank_bot, add_zero, hP.finrank_range, finrank_span_singleton hv] at this
    exact this
  obtain ⟨e, hrow, hneg, hpos', he⟩ := exists_rowEquiv J.hessian R hN hRu₀
    (fun u hu hne ↦ by
      obtain ⟨_, ⟨w, rfl⟩, _, hc, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
      have hw : P w ≠ 0 := fun h0 ↦ hne (c * R v p) (by
        rw [h0, zero_add, smul_smul, mul_assoc, mul_inv_cancel₀ hRv, mul_one])
      have e : ∀ a z, J.hessian (a + c • v) z = J.hessian a z := fun a z ↦ by
        rw [hJ.hessian_eq, hJ.hessian_eq, add_dotProduct, smul_dotProduct, ← hJ.hessian_eq v, hker,
          smul_zero, add_zero]
      rw [e, hJ.symm, e]
      exact hP.neg w hw)
    hpos
  exact ⟨e, u₀, hrow, hneg, hpos', he, hker₀, hcub⟩

end TangleGeneral.Higher
