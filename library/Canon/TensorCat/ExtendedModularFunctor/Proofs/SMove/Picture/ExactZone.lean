/-
The height of the picture of the S-move near the centres of the two balls.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Height

/-!
# The height near the two centres

Within `9/64` of the centre in the coordinates of a solid torus the height of the picture is
affine in the square of the distance.

## Main results

* `BordismPresentation.ModularFunctor.solidPoint_zone`.
* `BordismPresentation.ModularFunctor.pictureHeight_solidPoint`,
  `pictureHeight_swapTori_solidPoint`.
-/

open scoped Manifold
open Real RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The angle over a point close to the middle of the cylinder. -/
theorem sq_solidAngle_le (p : ℝ × ℝ × ℝ) : solidAngle p ^ 2 ≤ 632 / 100 * p.2.2 ^ 2 := by
  have hb := bandWidth_mem.1
  have ha : Real.arsinh p.2.2 ^ 2 ≤ p.2.2 ^ 2 := by
    refine sq_le_sq.2 ?_
    conv_rhs => rw [← Real.sinh_arsinh p.2.2, Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have hk : (2 * π / bandWidth) ^ 2 ≤ 632 / 100 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_d4]
  rw [solidAngle, bandHeight, show 2 * π * (Real.arsinh p.2.2 / bandWidth) =
    2 * π / bandWidth * Real.arsinh p.2.2 by ring, mul_pow]
  exact mul_le_mul hk ha (sq_nonneg _) (by norm_num)

variable {p : ℝ × ℝ × ℝ}

theorem abs_solidAngle_lt_one (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (9 / 64) ^ 2) :
    |solidAngle p| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_solidAngle_le p, sq_nonneg p.1, sq_nonneg p.2.1]

/-- **Near the centre the logarithm of the distance is below `log (9/25)`.** -/
theorem solidPoint_zone (hp0 : p ≠ 0)
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (9 / 64) ^ 2) :
    (solidPoint p).1 0 ≠ 1 ∧ (solidPoint p).1 2 ≠ 1 ∧ pictureCoords (solidPoint p) ≠ 0 ∧
      logRadius (pictureCoords (solidPoint p)) ≤ Real.log (9 / 25) := by
  set a := solidAngle p with had
  set c := (solidScale p)⁻¹ with hcd
  have ha := sq_solidAngle_le p
  have ha1 := abs_solidAngle_lt_one hp
  rw [← had] at ha ha1
  have e0 : (solidPoint p).1 0 = c * p.1 := by simp [coe_solidPoint, solidDir, hcd]
  have e2 : (solidPoint p).1 2 = c * Real.cos a := by simp [coe_solidPoint, solidDir, hcd, had]
  have hS : 1 ≤ solidScale p := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg p.1])
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hS
  have hc0 : 0 < c := inv_pos.2 (solidScale_pos p)
  set r := p.1 ^ 2 + p.2.1 ^ 2 with hrd
  have hcl : 1 - r / 2 ≤ c := by
    have hS2 : solidScale p ^ 2 = 1 + r := by
      rw [solidScale, Real.sq_sqrt (by positivity), hrd]
      ring
    rw [hcd, le_inv_comm₀ (by nlinarith) (solidScale_pos p)]
    refine (pow_le_pow_iff_left₀ (solidScale_pos p).le (inv_nonneg.2 (by nlinarith))
      two_ne_zero).1 ?_
    rw [hS2, inv_pow, le_inv_comm₀ (by positivity) (by nlinarith),
      ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg r]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := a)
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha1
  have hx2 : 1 - c * Real.cos a ≤ r / 2 + a ^ 2 / 2 := by
    nlinarith [mul_le_mul hcl hcos (by linarith) hc0.le, sq_nonneg a, sq_nonneg p.1,
      sq_nonneg p.2.1]
  have hx0 : c * p.1 ≤ |p.1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self p.1) hc0.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) hc1)
  have hu : |p.1| ^ 2 = p.1 ^ 2 := sq_abs _
  have hne2 : c * Real.cos a ≠ 1 := fun e => by
    obtain ⟨hc, hca⟩ : c = 1 ∧ Real.cos a = 1 := by
      have := Real.cos_le_one a
      constructor <;> nlinarith
    have hr : r = 0 := by
      rw [hcd, inv_eq_one, solidScale, Real.sqrt_eq_one] at hc
      rw [hrd]
      linarith
    have hz : a = 0 := by
      refine (Real.cos_eq_one_iff_of_lt_of_lt ?_ ?_).1 hca <;>
        linarith [abs_lt.1 ha1, Real.pi_gt_three]
    rw [had, solidAngle, mul_eq_zero, bandHeight, div_eq_zero_iff, Real.arsinh_eq_zero_iff] at hz
    rcases hz with hz | hz | hz
    · linarith [Real.pi_pos]
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1)).1
        (hrd.symm.trans hr)
      exact hp0 (Prod.ext (sq_eq_zero_iff.1 h1) (Prod.ext (sq_eq_zero_iff.1 h2) hz))
    · exact bandWidth_pos.ne' hz
  have hne0 : c * p.1 ≠ 1 := by
    intro e
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hx := sqRadius_pictureCoords (x := solidPoint p) (by rwa [e0])
  rw [e0, e2] at hx
  have hd : 0 < 1 - c * p.1 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hv : pictureCoords (solidPoint p) ≠ 0 := fun e => hne2 (by
    rw [e, show sqRadius (0 : ℝ × ℝ × ℝ) = 0 by simp [sqRadius], eq_comm, div_eq_zero_iff] at hx
    rcases hx with hx | hx <;> linarith)
  refine ⟨by rwa [e0], by rwa [e2], hv, (logRadius_le_iff hv (by norm_num)).2 ?_⟩
  rw [hx, div_le_iff₀ hd]
  nlinarith [sq_nonneg (|p.1| - 1 / 80), sq_nonneg p.2.1]

/-- The gauge over a point close to the centre. -/
theorem spaceGauge_solidPoint_small
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (9 / 64) ^ 2) :
    spaceGauge (pictureCoords (solidPoint p)) = sqRadius p := by
  refine spaceGauge_pictureCoords_solidPoint ?_
  have h := abs_solidAngle_lt_one hp
  rw [solidAngle, abs_mul, abs_of_pos Real.two_pi_pos] at h
  nlinarith [Real.pi_gt_three, abs_nonneg (bandHeight p.2.2)]

/-- **The height near the centre of the first ball.** -/
theorem pictureHeight_solidPoint (hp0 : p ≠ 0)
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (9 / 64) ^ 2) :
    pictureHeight (pictureCoords (solidPoint p)) = -(1 / 4) + sqRadius p / 20 := by
  rw [pictureHeight_eq_spaceGauge (solidPoint_zone hp0 hp).2.2.2, spaceGauge_solidPoint_small hp]

/-- **The height near the centre of the second ball.** -/
theorem pictureHeight_swapTori_solidPoint (hp0 : p ≠ 0)
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (9 / 64) ^ 2) :
    pictureHeight (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint p))) =
      27 / 20 - sqRadius p / 20 := by
  obtain ⟨h0, h2, hv, hl⟩ := solidPoint_zone hp0 hp
  set y := Manifold.sphereEquiv swapTori (solidPoint p) with hy
  have e0 : y.1 0 ≠ 1 := by simpa [hy] using h2
  have e2 : y.1 2 ≠ 1 := by simpa [hy] using h0
  have e : flipSpace (pictureCoords y) = pictureCoords (solidPoint p) := by
    rw [flipSpace_pictureCoords e0 e2, hy, Equiv.symm_apply_apply]
  have hw : pictureCoords y ≠ 0 := fun e' => hv (by rw [← e, e']; simp [flipSpace])
  have hL := logRadius_flipSpace hw
  rw [e] at hL
  rw [pictureHeight_flipSpace hw
    (by linarith [log_marks.1, log_marks.2.1, log_marks.2.2, Real.log_two_gt_d9]), e,
    pictureHeight_solidPoint hp0 hp]
  ring

end BordismPresentation.ModularFunctor

end
