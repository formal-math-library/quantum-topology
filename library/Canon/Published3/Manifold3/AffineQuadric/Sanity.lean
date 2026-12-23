/-
Tests of the tubes in the affine quadric.
-/
import Canon.Published3.Manifold3.AffineQuadric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the tubes in the affine quadric
-/

namespace Published3

namespace QuadricTubeTests

open Complex

variable {ι : Type*} [Fintype ι] {r : ℝ}

/-- The tube in real coordinates. -/
theorem mem_quadricTube_iff {z : ι → ℂ} : z ∈ quadricTube ι r ↔
    ∑ i, (z i).re ^ 2 = 1 + ∑ i, (z i).im ^ 2 ∧ ∑ i, (z i).re * (z i).im = 0 ∧
      √(∑ i, (z i).im ^ 2) < r := by
  have hre : (∑ i, z i ^ 2).re = ∑ i, (z i).re ^ 2 - ∑ i, (z i).im ^ 2 := by
    simp [pow_two, Finset.sum_sub_distrib]
  have him : (∑ i, z i ^ 2).im = 2 * ∑ i, (z i).re * (z i).im := by
    simp only [pow_two, im_sum, mul_im, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∑ i, z i ^ 2 = 1 ↔
      ∑ i, (z i).re ^ 2 = 1 + ∑ i, (z i).im ^ 2 ∧ ∑ i, (z i).re * (z i).im = 0 := by
    rw [Complex.ext_iff, hre, him, one_re, one_im, sub_eq_iff_eq_add, mul_eq_zero,
      or_iff_right two_ne_zero]
  rw [← and_assoc, ← h]
  rfl

/-- The tube is the bundle of discs of radius `r` in the cotangent bundle of the sphere: the
covector `p` at the point `q` of the sphere corresponds to the point `√(1 + ‖p‖²) q + i p`. -/
theorem exists_homeomorph : ∃ e : {v : (ι → ℝ) × (ι → ℝ) // ∑ i, v.1 i ^ 2 = 1 ∧
    ∑ i, v.1 i * v.2 i = 0 ∧ √(∑ i, v.2 i ^ 2) < r} ≃ₜ quadricTube ι r,
    ∀ v i, (e v : ι → ℂ) i = √(1 + ∑ j, v.1.2 j ^ 2) * v.1.1 i + v.1.2 i * I := by
  have hp : ∀ p : ι → ℝ, 0 < 1 + ∑ j, p j ^ 2 := fun p =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨
    { toFun := fun v => ⟨fun i => √(1 + ∑ j, v.1.2 j ^ 2) * v.1.1 i + v.1.2 i * I,
        mem_quadricTube_iff.2 ?_⟩
      invFun := fun z => ⟨(fun i => (z.1 i).re / √(1 + ∑ j, (z.1 j).im ^ 2), fun i => (z.1 i).im), ?_⟩
      left_inv := fun v => ?_
      right_inv := fun z => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun v i => rfl⟩
  · obtain ⟨⟨q, p⟩, hq, hqp, hr⟩ := v
    simp only [add_re, mul_re, ofReal_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_mul, add_im, mul_im, zero_add, sub_self]
    refine ⟨?_, ?_, hr⟩
    · simp only [mul_pow, Real.sq_sqrt (hp p).le, ← Finset.mul_sum, hq, mul_one]
    · simp only [mul_assoc, ← Finset.mul_sum, hqp, mul_zero]
  · obtain ⟨z, hz⟩ := z
    obtain ⟨h₁, h₂, h₃⟩ := mem_quadricTube_iff.1 hz
    refine ⟨?_, ?_, h₃⟩
    · simp only [div_pow, Real.sq_sqrt (hp fun j => (z j).im).le, ← Finset.sum_div, h₁]
      exact div_self (hp fun j => (z j).im).ne'
    · simp only [div_mul_eq_mul_div, ← Finset.sum_div, h₂, zero_div]
  · obtain ⟨⟨q, p⟩, hq, hqp, hr⟩ := v
    have h := (Real.sqrt_pos.2 (hp p)).ne'
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [mul_div_cancel_left₀ _ h]
    · simp
  · obtain ⟨z, hz⟩ := z
    have h := (Real.sqrt_pos.2 (hp fun j => (z j).im)).ne'
    refine Subtype.ext (funext fun i => ?_)
    apply Complex.ext <;> simp [mul_div_cancel₀ _ h]
  · fun_prop
  · have h : ∀ z : quadricTube ι r, √(1 + ∑ j, (z.1 j).im ^ 2) ≠ 0 := fun z =>
      (Real.sqrt_pos.2 (hp fun j => (z.1 j).im)).ne'
    have hc : ∀ i, Continuous fun z : quadricTube ι r => z.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i =>
      (continuous_re.comp (hc i)).div (continuous_const.add (continuous_finsetSum _ fun j _ =>
        (continuous_im.comp (hc j)).pow 2)).sqrt h) (continuous_pi fun i =>
          continuous_im.comp (hc i))) _

/-- A real point of the quadric lies in every tube, and the point `(5/4, 3i/4, 0)` in the tube of
radius one, but not in that of radius `1/4`. -/
theorem quadricTube_values :
    ![1, 0, 0] ∈ quadricTube (Fin 3) (1 / 4) ∧ ![5 / 4, 3 / 4 * I, 0] ∈ quadricTube (Fin 3) 1 ∧
      ![5 / 4, 3 / 4 * I, 0] ∉ quadricTube (Fin 3) (1 / 4) := by
  have h : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h' : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_quadricTube_iff] <;>
    norm_num [Fin.sum_univ_succ, h, h']

/-- The point `(0, 0, 0)` does not lie on the quadric. -/
theorem zero_notMem : (0 : Fin 3 → ℂ) ∉ quadricTube (Fin 3) r := by
  simp [quadricTube]

end QuadricTubeTests

end Published3
