import Canon.Published2.ShearCocycle
import Canon.Published2.ShearMonodromy
import Canon.Teichmuller.IdealTriangle
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Tests for the holonomy cocycle of shear coordinates

* The side rotation has order three and preserves the standard ideal triangle.
* The gluing matrix of the sides `0` moves the standard triangle to the sheared one.
* The reverse gluing has the inverse matrix, up to sign.
* In a path through the triangles a left turn and a right turn contribute the matrices of
  `Published2.ShearMonodromy`.
-/

namespace Published2.ShearCocycle.Sanity

open scoped MatrixGroups UpperHalfPlane
open Teichmuller

/-- The side rotation has order three. -/
theorem sideRotation_pow_three : sideRotation ^ 3 = 1 := by
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_pow]
  change (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 3 = 1
  rw [pow_three, Matrix.one_fin_two]
  norm_num [Matrix.mul_fin_two]

/-- The side rotation preserves the standard ideal triangle. -/
theorem sideRotation_smul_mem_iff (z : ℍ) :
    sideRotation • z ∈ standardTriangle ↔ z ∈ standardTriangle := by
  have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  have hw : ((sideRotation • z : ℍ) : ℂ) = -1 - (z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (((-1 : ℝ) : ℂ) * z + ((-1 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = _
    have := z.ne_zero
    push_cast
    rw [one_mul, add_zero]
    field_simp
    ring
  have hre : (sideRotation • z : ℍ).re = -1 - z.re / Complex.normSq z := by
    rw [← UpperHalfPlane.coe_re, hw]
    simp [Complex.inv_re]
  have hsq : Complex.normSq (sideRotation • z : ℍ) + (sideRotation • z : ℍ).re =
      (1 + z.re) / Complex.normSq z := by
    rw [hre, hw, Complex.normSq_sub]
    simp [Complex.inv_re]
    field_simp
    ring
  change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  have h1 : -1 ≤ -1 - z.re / Complex.normSq z ↔ z.re ≤ 0 := by
    rw [le_sub_self_iff, div_le_iff₀ hz, zero_mul]
  have h2 : -1 - z.re / Complex.normSq z ≤ 0 ↔ 0 ≤ Complex.normSq z + z.re := by
    rw [sub_nonpos, le_div_iff₀ hz, neg_one_mul, neg_le_iff_add_nonneg']
  have h3 : 0 ≤ (1 + z.re) / Complex.normSq z ↔ -1 ≤ z.re := by
    rw [le_div_iff₀ hz, zero_mul, neg_le_iff_add_nonneg']
  rw [hsq, hre, h1, h2, h3]
  tauto

/-- The neighbour of the standard triangle across the side from `0` to `∞` is the sheared
triangle. -/
theorem gluingMatrix_smul_standardTriangle {F E : Type*} (side : F → Fin 3 → E)
    (x : E → {x : ℝ // 0 < x}) (f f' : F) :
    {w : ℍ | ∃ z ∈ standardTriangle, gluingMatrix side x (f, 0) (f', 0) • z = w} =
      shearedTriangle (x (side f 0)) := by
  -- the inversion in the unit circle preserves the standard triangle
  have hinv : ∀ z : ℍ, ∃ z' : ℍ, (z' : ℂ) = ((starRingEnd ℂ) (z : ℂ))⁻¹ ∧
      (z ∈ standardTriangle → z' ∈ standardTriangle) := fun z => by
    have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
    refine ⟨⟨((starRingEnd ℂ) (z : ℂ))⁻¹, ?_⟩, rfl, fun h => ?_⟩
    · rw [Complex.inv_im, Complex.conj_im, neg_neg, Complex.normSq_conj]
      exact div_pos z.im_pos hz
    · have hre : (((starRingEnd ℂ) (z : ℂ))⁻¹).re = z.re / Complex.normSq z := by
        rw [Complex.inv_re, Complex.normSq_conj, Complex.conj_re]
        rfl
      change -1 ≤ (((starRingEnd ℂ) (z : ℂ))⁻¹).re ∧ (((starRingEnd ℂ) (z : ℂ))⁻¹).re ≤ 0 ∧
        0 ≤ Complex.normSq ((starRingEnd ℂ) (z : ℂ))⁻¹ + (((starRingEnd ℂ) (z : ℂ))⁻¹).re
      rw [hre, map_inv₀, Complex.normSq_conj, ← one_div, ← add_div]
      refine ⟨?_, div_nonpos_of_nonpos_of_nonneg h.2.1 hz.le, div_nonneg ?_ hz.le⟩
      · rw [le_div_iff₀ hz]
        linarith [h.2.2]
      · linarith [h.1]
  have hg : ∀ z : ℍ, ((gluingMatrix side x (f, 0) (f', 0) • z : ℍ) : ℂ) =
      -((x (side f 0) : ℝ) * (z : ℂ)⁻¹) := fun z => by
    have h0 : gluingMatrix side x (f, 0) (f', 0) = UpperHalfPlane.shearMatrix (x (side f 0)) := by
      simp [gluingMatrix]
    have hx : √(x (side f 0) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (x (side f 0)).2).ne'
    have hx2 : ((x (side f 0) : ℝ) : ℂ) = √(x (side f 0) : ℝ) * √(x (side f 0) : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (x (side f 0)).2.le]
    have hx' : ((√(x (side f 0) : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have := z.ne_zero
    rw [h0, UpperHalfPlane.coe_specialLinearGroup_apply, hx2]
    change (((0 : ℝ) : ℂ) * z + ((-√(x (side f 0) : ℝ) : ℝ) : ℂ)) /
      ((((√(x (side f 0) : ℝ))⁻¹ : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = _
    push_cast
    rw [zero_mul, zero_add, add_zero]
    field_simp
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', h', h⟩ := hinv z
    exact ⟨z', h hz, by rw [hg, h', map_inv₀, Complex.conj_conj]⟩
  · rintro ⟨z, hz, hw⟩
    obtain ⟨z', h', h⟩ := hinv z
    exact ⟨z', h hz, UpperHalfPlane.ext (by rw [hg, h', hw, inv_inv])⟩

section Gluing

variable {F E : Type*} (side : F → Fin 3 → E) (x : E → {x : ℝ // 0 < x}) {s s' : F × Fin 3}

/-- The reverse gluing has the inverse matrix, up to sign. -/
theorem gluingMatrix_mul_reverse (h : side s.1 s.2 = side s'.1 s'.2) :
    gluingMatrix side x s s' * gluingMatrix side x s' s = -1 := by
  have hE : ∀ y : {x : ℝ // 0 < x}, UpperHalfPlane.shearMatrix y * UpperHalfPlane.shearMatrix y = -1 :=
    fun y => Subtype.ext (by
      have hy : √(y : ℝ) ≠ 0 := (Real.sqrt_pos.2 y.2).ne'
      change !![0, -√(y : ℝ); (√(y : ℝ))⁻¹, 0] * !![0, -√(y : ℝ); (√(y : ℝ))⁻¹, 0] =
        -(1 : Matrix (Fin 2) (Fin 2) ℝ)
      rw [Matrix.one_fin_two]
      simp [hy])
  rw [gluingMatrix, gluingMatrix, ← h]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (UpperHalfPlane.shearMatrix _), hE, neg_one_mul, mul_neg, mul_inv_cancel]

/-- A path that crosses an edge and turns left or right in the next triangle contributes the shear
matrix of the edge and the turn matrix, up to sign. -/
theorem gluingMatrix_mul_turn (left : Bool) (z : ℝˣ) (hz : 0 < (z : ℝ))
    (hx : (x (side s.1 s.2) : ℝ) = z ^ 2) :
    ((gluingMatrix side x s s' * sideRotation ^ (Surface.exitSide s'.2 left : ℕ) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = (bif left then 1 else -1 : ℝ) • ((sideRotation ^ (s.2 : ℕ) : SL(2, ℝ)) *
        (ShearMonodromy.shearMatrix z * ShearMonodromy.turnMatrix ℝ left)) := by
  have hR : ∀ b : Fin 3, (sideRotation ^ (b : ℕ))⁻¹ * sideRotation ^ (Surface.exitSide b left : ℕ) =
      bif left then sideRotation ^ 2 else sideRotation := fun b => by
    rw [inv_mul_eq_iff_eq_mul]
    have h3 := sideRotation_pow_three
    have h4 : sideRotation ^ 4 = sideRotation := by rw [pow_succ, h3, one_mul]
    cases left <;> fin_cases b
    · change sideRotation ^ 1 = sideRotation ^ 0 * sideRotation
      rw [pow_zero, one_mul, pow_one]
    · exact pow_succ _ 1
    · change sideRotation ^ 0 = sideRotation ^ 2 * sideRotation
      rw [← pow_succ, h3, pow_zero]
    · change sideRotation ^ 2 = sideRotation ^ 0 * sideRotation ^ 2
      rw [pow_zero, one_mul]
    · change sideRotation ^ 0 = sideRotation ^ 1 * sideRotation ^ 2
      rw [← pow_add, h3, pow_zero]
    · change sideRotation ^ 1 = sideRotation ^ 2 * sideRotation ^ 2
      rw [← pow_add, h4, pow_one]
  have hz' : √(x (side s.1 s.2) : ℝ) = z := by rw [hx, Real.sqrt_sq hz.le]
  have hE : ((UpperHalfPlane.shearMatrix (x (side s.1 s.2)) * (bif left then sideRotation ^ 2 else
      sideRotation) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = (bif left then 1 else -1 : ℝ) •
        (ShearMonodromy.shearMatrix z * ShearMonodromy.turnMatrix ℝ left) := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change !![0, -√(x (side s.1 s.2) : ℝ); (√(x (side s.1 s.2) : ℝ))⁻¹, 0] * _ = _
    rw [hz']
    cases left
    · change _ * !![-1, -1; 1, 0] = (-1 : ℝ) • (!![(z : ℝ), 0; 0, ((z⁻¹ : ℝˣ) : ℝ)] * !![1, 0; 1, 1])
      simp
    · rw [cond_true, Matrix.SpecialLinearGroup.coe_pow]
      change _ * !![-1, -1; 1, 0] ^ 2 =
        (1 : ℝ) • (!![(z : ℝ), 0; 0, ((z⁻¹ : ℝˣ) : ℝ)] * !![1, 1; 0, 1])
      rw [sq]
      simp
  rw [gluingMatrix, mul_assoc, hR, mul_assoc, Matrix.SpecialLinearGroup.coe_mul, hE, Matrix.mul_smul]

end Gluing

end Published2.ShearCocycle.Sanity
