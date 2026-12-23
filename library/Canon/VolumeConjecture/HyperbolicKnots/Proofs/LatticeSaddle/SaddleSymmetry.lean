import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.SaddleAbove
import Mathlib.Topology.Instances.Matrix

/-!
# Saddles and affine involutions

A real affine involution `x ↦ P x + b` carries a saddle above a set of real points to another one.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.IsSaddleAbove.exists_comp`: the saddle of `ψ ∘ G`.
* `KashaevVolumeConjecture.LatticeSaddle.saddleForm_comp`: its saddle form.
-/

noncomputable section

open Set MeasureTheory Filter Topology Complex
open VolumeConjecture.Expansion
open scoped Matrix

namespace KashaevVolumeConjecture.LatticeSaddle

variable {n : ℕ} {ψ : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {B D : Set (Fin n → ℝ)}
  {y₀ y₁ x₀ : Fin n → ℝ} {c : ℝ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)

/-- A real affine map on complex points. -/
def affineMap (z : Fin n → ℂ) : Fin n → ℂ := P.map ofReal *ᵥ z + realVec b

/-- The affine map is continuous. -/
@[fun_prop]
theorem continuous_affineMap : Continuous (affineMap P b) :=
  (continuous_const.matrix_mulVec continuous_id).add continuous_const

/-- The affine map on the real and the imaginary parts. -/
theorem affineMap_complexPoint (x y : Fin n → ℝ) :
    affineMap P b (complexPoint x y) = complexPoint (P *ᵥ x + b) (P *ᵥ y) := by
  ext i
  simp only [affineMap, Pi.add_apply, complexPoint_apply, realVec, Matrix.mulVec, dotProduct,
    Matrix.map_apply, ofReal_add, ofReal_sum, ofReal_mul, Finset.sum_mul, mul_add,
    Finset.sum_add_distrib, mul_assoc]
  abel

/-- The affine map along a line. -/
theorem affineMap_add_smul (z v : Fin n → ℂ) (t : ℂ) :
    affineMap P b (z + t • v) = affineMap P b z + t • P.map ofReal *ᵥ v := by
  simp only [affineMap, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

/-- The second derivative of the composition with the affine map. -/
theorem saddleForm_comp (z v : Fin n → ℂ) : saddleForm (fun z => ψ (affineMap P b z)) z v =
    saddleForm ψ (affineMap P b z) (P.map ofReal *ᵥ v) := by
  simp only [saddleForm, affineMap_add_smul]

/-- The derivative of the affine map. -/
theorem hasFDerivAt_affineMap (z : Fin n → ℂ) :
    HasFDerivAt (affineMap P b) (LinearMap.toContinuousLinearMap (P.map ofReal).mulVecLin) z :=
  ((LinearMap.toContinuousLinearMap (P.map ofReal).mulVecLin).hasFDerivAt).add_const (realVec b)

/-- A constant may be added to the exponent. -/
theorem IsSaddleAbove.add_const (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) (a : ℂ) :
    IsSaddleAbove (fun z => ψ z + a) U B D y₀ y₁ x₀ c :=
  { h with
    differentiableOn := h.differentiableOn.add_const a
    fderiv_eq_zero := by rw [fderiv_add_const, h.fderiv_eq_zero]
    re_le := fun x hx => by
      rw [add_re, add_re]
      linarith [h.re_le x hx]
    re_lt_of_notMem := fun x hx hxD => by
      rw [add_re, add_re]
      linarith [h.re_lt_of_notMem x hx hxD]
    re_lt_of_mem_frontier := fun x hx s hs => by
      rw [add_re, add_re]
      linarith [h.re_lt_of_mem_frontier x hx s hs] }

/-- A constant does not change the second derivative. -/
theorem saddleForm_add_const (a : ℂ) (z v : Fin n → ℂ) :
    saddleForm (fun z => ψ z + a) z v = saddleForm ψ z v := by
  simp only [saddleForm, add_comm _ a, iteratedDeriv_const_add two_pos]

/-- **A saddle in other coordinates.** -/
theorem IsSaddleAbove.exists_comp (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) (hP : P * P = 1) :
    ∃ c', IsSaddleAbove (fun z => ψ (affineMap P b z)) (affineMap P b ⁻¹' U)
      ((fun x => P *ᵥ x + b) ⁻¹' B) ((fun x => P *ᵥ x + b) ⁻¹' D) (P *ᵥ y₀) (P *ᵥ y₁)
      (P *ᵥ (x₀ - b)) c' := by
  have hPP : ∀ x : Fin n → ℝ, P *ᵥ P *ᵥ x = x := fun x => by
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := fun x => P *ᵥ x + b
      invFun := fun x => P *ᵥ (x - b)
      left_inv := fun x => by simp [hPP]
      right_inv := fun x => by simp [hPP]
      continuous_toFun := (continuous_const.matrix_mulVec continuous_id).add continuous_const
      continuous_invFun := continuous_const.matrix_mulVec (continuous_id.sub continuous_const) }
  have hG : ∀ x y, affineMap P b (complexPoint x y) = complexPoint (e x) (P *ᵥ y) :=
    affineMap_complexPoint P b
  have hx₀ : e (P *ᵥ (x₀ - b)) = x₀ := e.apply_symm_apply x₀
  have hseg : ∀ s : ℝ, P *ᵥ (P *ᵥ y₀ + s • (P *ᵥ y₁ - P *ᵥ y₀)) = y₀ + s • (y₁ - y₀) := fun s => by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hPP]
  have hp₀ : affineMap P b (complexPoint (P *ᵥ (x₀ - b)) (P *ᵥ y₁)) = complexPoint x₀ y₁ := by
    rw [hG, hx₀, hPP]
  set K : ℝ := ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ + 1
  have hK : 0 < K := by positivity
  have hnorm : ∀ x, ‖x - P *ᵥ (x₀ - b)‖ ≤ K * ‖e x - x₀‖ := fun x => by
    have h1 : x - P *ᵥ (x₀ - b) = LinearMap.toContinuousLinearMap P.mulVecLin (e x - x₀) := by
      have h2 : LinearMap.toContinuousLinearMap P.mulVecLin (e x - x₀) = P *ᵥ (e x - x₀) := rfl
      have h3 : e x = P *ᵥ x + b := rfl
      rw [h2, h3, add_sub_assoc, Matrix.mulVec_add, hPP, ← neg_sub x₀ b, Matrix.mulVec_neg,
        sub_eq_add_neg]
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; linarith)
  have hint : e ⁻¹' interior D = interior ((fun x => P *ᵥ x + b) ⁻¹' D) := e.preimage_interior D
  have hfr : e ⁻¹' frontier D = frontier ((fun x => P *ᵥ x + b) ⁻¹' D) := e.preimage_frontier D
  refine ⟨c / K ^ 2, ?_⟩
  exact
    { isOpen := h.isOpen.preimage (continuous_affineMap P b)
      differentiableOn := h.differentiableOn.comp (fun z _ =>
        (hasFDerivAt_affineMap P b z).differentiableAt.differentiableWithinAt) fun z hz => hz
      isCompact_base := e.isCompact_preimage.2 h.isCompact_base
      isCompact := e.isCompact_preimage.2 h.isCompact
      subset := preimage_mono h.subset
      base_mem := fun x hx => by
        rw [mem_preimage, hG, hPP]
        exact h.base_mem _ hx
      mem := fun x hx s hs => by
        rw [mem_preimage, hG, hseg]
        exact h.mem _ hx s hs
      re_mem := by
        rw [← hint, mem_preimage, hx₀]
        exact h.re_mem
      fderiv_eq_zero := by
        have h1 := (h.differentiableOn.differentiableAt
          (h.isOpen.mem_nhds h.saddle_mem)).hasFDerivAt
        rw [h.fderiv_eq_zero, ← hp₀] at h1
        have h2 := (h1.comp _ (hasFDerivAt_affineMap P b _)).fderiv
        rwa [ContinuousLinearMap.zero_comp] at h2
      pos := by have := h.pos; positivity
      re_le := fun x hx => by
        rw [hp₀, hG, hPP]
        refine (h.re_le _ hx).trans (sub_le_sub_left ?_ _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ K]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2) h.pos.le
      re_lt_of_notMem := fun x hx hxD => by
        rw [hp₀, hG, hPP]
        exact h.re_lt_of_notMem _ hx fun hi => hxD (hint ▸ hi)
      re_lt_of_mem_frontier := fun x hx s hs => by
        rw [hp₀, hG, hseg]
        exact h.re_lt_of_mem_frontier _ (hfr ▸ hx : x ∈ e ⁻¹' frontier D) s hs }

/-- The integral of a Gaussian in other coordinates. -/
theorem integral_saddleForm_comp (hP : P * P = 1) (z : Fin n → ℂ) :
    ∫ u : Fin n → ℝ, cexp (saddleForm (fun z => ψ (affineMap P b z)) z (realVec u)) =
      ∫ u : Fin n → ℝ, cexp (saddleForm ψ (affineMap P b z) (realVec u)) := by
  have hdet : |P.det| = 1 := by
    have h := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact (abs_eq one_pos.le).2 (mul_self_eq_one_iff.1 h)
  have hreal : ∀ u : Fin n → ℝ, P.map ofReal *ᵥ realVec u = realVec (P *ᵥ u) := fun u => by
    ext i
    simp [realVec, Matrix.mulVec, dotProduct]
  simp only [saddleForm_comp, hreal]
  have hPP : ∀ u : Fin n → ℝ, P *ᵥ P *ᵥ u = u := fun u => by
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  have hm : Measurable fun u : Fin n → ℝ => P *ᵥ u :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := ⟨⟨fun u => P *ᵥ u, fun u => P *ᵥ u, hPP, hPP⟩, hm, hm⟩
  have he : MeasurePreserving e := by
    refine ⟨hm, ?_⟩
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := P)
      (abs_pos.1 (hdet ▸ one_pos))
    rwa [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact he.integral_comp' fun u => cexp (saddleForm ψ (affineMap P b z) (realVec u))

end KashaevVolumeConjecture.LatticeSaddle

end
