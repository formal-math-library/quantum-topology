/-
Tests of the shrinking cylinder.
-/
import Canon.Lemmas.Published5.ShrinkingCylinder
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Published5.RicciSurgery.ShrinkingCylinder

/-!
# Tests for `Published5.RicciSurgery.shrinkingCylinder`
-/

namespace Published5.RicciSurgery.shrinkingCylinder

open scoped RealInnerProductSpace
open Riemannian

variable {s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- At the time `0` the shrinking cylinder is the cylinder. -/
theorem zero (y : EuclideanSpace ℝ (Fin 3)) :
    shrinkingCylinder 0 y = cylinder y := by
  ext u v
  rw [shrinkingCylinder_apply, zero_mul, add_zero, sub_zero, one_mul]
  rfl

/-- The shrinking cylinder does not become shorter, … -/
theorem radial (s : ℝ) (hy : y ≠ 0) : shrinkingCylinder s y y y = 2 := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [shrinkingCylinder_apply, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- … but its two-spheres shrink. -/
theorem tangential (s : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪y, v⟫ = 0) :
    shrinkingCylinder s y v v = (1 - s) * cylinder y v v := by
  rw [shrinkingCylinder_apply, ← zero, shrinkingCylinder_apply, hv]
  ring

/-- The shrinking cylinder has scalar curvature `1 / (1 - s)`. -/
theorem scal_eq (hs : s ≤ 0) (hy : y ≠ 0) :
    Coord.scal (shrinkingCylinder s) y = 1 / (1 - s) := by
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (E := EuclideanSpace ℝ (Fin 3)) (by simp) (v := fun _ => ‖y‖⁻¹ • y) (s := {0})
    ⟨fun i => by simp [norm_smul, h0], fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hb0 : b 0 = ‖y‖⁻¹ • y := hb 0 rfl
  have hyb (i : Fin 3) : ⟪y, b i⟫ = if i = 0 then ‖y‖ else 0 := by
    have h1 := OrthonormalBasis.inner_eq_ite b 0 i
    rw [hb0, real_inner_smul_left] at h1
    rw [← mul_right_inj' (inv_ne_zero h0), h1]
    simp [h0, eq_comm]
  rw [(isMetricOn_shrinkingCylinder hs).scal_eq_sum hy b.toBasis fun i j hij => ?_]
  · simp only [ricci_shrinkingCylinder hs hy, shrinkingCylinder_apply, b.coe_toBasis, hyb,
      b.inner_eq_one, Fin.sum_univ_three]
    have : 1 - s ≠ 0 := by linarith
    simp
    field_simp
    ring
  · rw [shrinkingCylinder_apply, b.coe_toBasis, b.inner_eq_zero hij, hyb, hyb]
    have : ¬ (i = 0 ∧ j = 0) := fun h => hij (h.1.trans h.2.symm)
    split_ifs <;> simp_all

/-- The shrinking cylinder moves by the Ricci flow. -/
theorem hasDerivAt (hs : s ≤ 0) (hy : y ≠ 0) (u v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r => shrinkingCylinder r y u v)
      (-2 * ricci (shrinkingCylinder s) y u v) s :=
  hasDerivAt_shrinkingCylinder hs hy u v

end Published5.RicciSurgery.shrinkingCylinder
