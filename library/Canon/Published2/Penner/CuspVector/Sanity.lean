import Canon.Published2.Penner.CuspVector
import Canon.Teichmuller.Decorated
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for the vectors of the horocycles at a cusp

The horocycle of the vector is the lift of the horocycle of length `h` at the cusp. A point of it
and its image under the generator of the stabiliser of the cusp are as far apart as the ends of a
horocyclic arc of length `h`. The vector does not change when the coordinate of the cusp is
translated. -/

namespace Published2.Penner.CuspVectorSanity

open Matrix UpperHalfPlane
open scoped MatrixGroups

/-- Isometries carry horocycles to horocycles. -/
theorem conePairing_smul (g : SL(2, ℝ)) (v : Fin 2 → ℝ) (z : ℍ) :
    conePairing ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (g • z) = conePairing v z := by
  have h0 : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h1 : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) :=
    coe_specialLinearGroup_apply g z
  have h2 : (g • z).im = z.im / Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    rw [SpecialLinearGroup.coeToGL_det, Units.val_one, abs_one, one_mul] at h
    exact h
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [det_fin_two] at h
    exact_mod_cast h
  have h3 : (((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 : ℂ) -
      ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 * ((g • z : ℍ) : ℂ) =
      (v 0 - v 1 * z) / ((g 1 0 : ℂ) * z + g 1 1) := by
    rw [h1, mulVec_fin_two, eq_div_iff h0, sub_mul, mul_assoc, div_mul_cancel₀ _ h0]
    push_cast [cons_val_zero, cons_val_one]
    linear_combination (v 0 - v 1 * z : ℂ) * hdet
  have h4 : Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) ≠ 0 := Complex.normSq_eq_zero.not.2 h0
  unfold conePairing
  rw [h3, h2, map_div₀, div_div_div_cancel_right₀ h4]

/-- The horocycle of the vector is the lift of the horocycle of length `h` in the decorated
Teichmüller space. -/
theorem horocycle_cuspVector (g : SL(2, ℝ)) {h : ℝ} (hh : 0 < h) :
    horocycle (cuspVector g h) = Teichmuller.liftedHorocycle g h := by
  have key : ∀ w : ℍ, g • w ∈ horocycle (cuspVector g h) ↔ w.im = 1 / h := fun w => by
    have hw := w.im_pos
    change conePairing _ _ = 1 ↔ _
    rw [cuspVector, conePairing_smul, conePairing]
    simp only [cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul, sub_zero,
      Complex.normSq_ofReal, div_mul_div_comm, Real.mul_self_sqrt hh.le, mul_one]
    rw [div_eq_one_iff_eq hw.ne', eq_comm]
  ext z
  constructor
  · intro hz
    refine ⟨g⁻¹ • z, (key _).1 ?_, smul_inv_smul g z⟩
    rwa [smul_inv_smul]
  · rintro ⟨w, hw, rfl⟩
    exact (key w).2 hw

/-- The horocycle closes up after the length `h`: in the coordinate `g` of the cusp the points `z`
and `z + 1` of the horocycle are at the distance `d` with `2 sinh (d / 2) = h`. -/
theorem two_mul_sinh_half_dist (g : SL(2, ℝ)) {h : ℝ} (hh : 0 < h) {z : ℍ}
    (hz : g • z ∈ horocycle (cuspVector g h)) :
    g • ((1 : ℝ) +ᵥ z) ∈ horocycle (cuspVector g h) ∧
      2 * Real.sinh (dist (g • z) (g • ((1 : ℝ) +ᵥ z)) / 2) = h := by
  rw [horocycle_cuspVector g hh] at hz ⊢
  obtain ⟨w, hw, h1⟩ := hz
  obtain rfl : w = z := smul_left_cancel g h1
  have hw' : w.im = 1 / h := hw
  refine ⟨⟨_, by rw [Set.mem_ofPred_eq, vadd_im, hw'], rfl⟩, ?_⟩
  rw [dist_smul, sinh_half_dist, vadd_im, hw', coe_vadd, dist_add_self_right, Real.sqrt_mul_self
    (by positivity), Complex.norm_real, norm_one]
  field_simp

/-- Translating the coordinate of the cusp does not change the vector. -/
theorem cuspVector_mul (g t : SL(2, ℝ)) (x h : ℝ)
    (ht : (t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1]) :
    cuspVector (g * t) h = cuspVector g h := by
  have h1 : (t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1 / √h, 0] = ![1 / √h, 0] := by
    rw [ht]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct]
  have h2 := congrArg (fun M => M *ᵥ ![1 / √h, 0]) (Matrix.SpecialLinearGroup.coe_mul g t)
  exact h2.trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ h1))

end Published2.Penner.CuspVectorSanity
