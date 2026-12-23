import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SlopePlace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A column of the cylinder over the sphere

The column of the chart at a cut sphere puts a point of space into the sphere times the interval:
in the direction of `columnPoint c z`, at the time `4 / (121/25 ‖columnPoint c z‖² + 4)`. A vertical
line in the middle plane goes into one point of the great circle, with the coordinate `slopePlace`.
The time of the middle plane `z 1 = 0` is a smooth function `levelTime` of the polar coordinate of
the point of the sphere, with values strictly between zero and one.

## Main definitions

* `Canon.RowSplit.columnPoint`, `Canon.RowSplit.lineTime`
* `Canon.RowSplit.levelTime`

## Main results

* `Canon.RowSplit.columnTime_eq_levelTime_iff`
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.RowSplit

open SpherePlane (axisPoint slopePlace strictMono_slopePlace coe_axisPoint_slopePlace
  sqrt_one_add_sq_pos)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of space in whose direction the column sends a point. -/
def columnPoint (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * z 0 * (26 / 25 - z 1 / 50), -(c * z 2), 26 / 25 - z 1 / 50]

lemma norm_sq_columnPoint (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖columnPoint c z‖ ^ 2 =
      (c * z 0 * (26 / 25 - z 1 / 50)) ^ 2 + (c * z 2) ^ 2 + (26 / 25 - z 1 / 50) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [columnPoint, Fin.sum_univ_three]

/-- A vertical line in the middle plane goes to one point of the great circle. -/
lemma inv_norm_smul_columnPoint (c y : ℝ) {t : ℝ} (ht : t < 52) :
    ‖columnPoint c !₂[y, t, 0]‖⁻¹ • columnPoint c !₂[y, t, 0] =
      (axisPoint (slopePlace (c * y)) : E3) := by
  have hw : 0 < 26 / 25 - t / 50 := by linarith
  have he : columnPoint c !₂[y, t, 0] = (26 / 25 - t / 50) • !₂[c * y, 0, 1] := by
    ext i
    fin_cases i <;> simp [columnPoint]
    ring
  have hn : ‖(!₂[c * y, 0, 1] : E3)‖ = √(1 + (c * y) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]
  rw [coe_axisPoint_slopePlace, he, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hw, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]

/-- Only the vertical line goes to its point of the great circle. -/
lemma eq_of_inv_norm_smul_columnPoint {c y : ℝ} (hc : c ≠ 0) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z 1 < 52)
    (h : ‖columnPoint c z‖⁻¹ • columnPoint c z = (axisPoint (slopePlace (c * y)) : E3)) :
    z 0 = y ∧ z 2 = 0 := by
  have hw : 0 < 26 / 25 - z 1 / 50 := by linarith
  have hn : 0 < ‖columnPoint c z‖ := by
    refine norm_pos_iff.2 fun e => hw.ne' ?_
    simpa [columnPoint] using congrArg (fun v : E3 => v 2) e
  have h2 : z 2 = 0 := by
    have := congrArg (fun v : E3 => v 1) h
    simp only [coe_axisPoint_slopePlace, PiLp.smul_apply, smul_eq_mul] at this
    simpa [hn.ne', hc, columnPoint] using
      (mul_eq_zero.1 (this.trans (by simp))).resolve_left (inv_ne_zero hn.ne')
  refine ⟨mul_left_cancel₀ hc (strictMono_slopePlace.injective (SpherePlane.axisPoint_injective
    (Subtype.ext ?_))), h2⟩
  rw [← inv_norm_smul_columnPoint c (z 0) hz, ← h,
    show (!₂[z 0, z 1, 0] : E3) = z by ext i; fin_cases i <;> simp [h2]]

/-- The polar coordinate, changed below one half so that it stays positive. -/
def liftCoord (Z : ℝ) : ℝ :=
  Z * smoothTransition (4 * Z - 1) + (1 - smoothTransition (4 * Z - 1)) / 2

lemma liftCoord_pos (Z : ℝ) : 0 < liftCoord Z := by
  rcases le_or_gt Z (1 / 4) with h | h
  · rw [liftCoord, smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have h0 := smoothTransition.nonneg (4 * Z - 1)
    have h1 := smoothTransition.le_one (4 * Z - 1)
    rw [liftCoord]
    nlinarith

/-- The time of the middle plane over a point of the sphere with polar coordinate `Z`. -/
def levelTime (Z : ℝ) : ℝ := 4 * liftCoord Z ^ 2 / (81796 / 15625 + 4 * liftCoord Z ^ 2)

lemma levelTime_eq {Z : ℝ} (hZ : 1 / 2 ≤ Z) :
    levelTime Z = 4 * Z ^ 2 / (81796 / 15625 + 4 * Z ^ 2) := by
  rw [levelTime, liftCoord, smoothTransition.one_of_one_le (by linarith)]
  ring_nf

lemma levelTime_mem (Z : ℝ) : levelTime Z ∈ Ioo (0 : ℝ) 1 := by
  have := liftCoord_pos Z
  refine ⟨by rw [levelTime]; positivity, ?_⟩
  rw [levelTime, div_lt_one (by positivity)]
  norm_num

lemma contDiff_levelTime : ContDiff ℝ ∞ levelTime := by
  have hs : ContDiff ℝ ∞ fun Z : ℝ => smoothTransition (4 * Z - 1) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have hl : ContDiff ℝ ∞ liftCoord :=
    (contDiff_id.mul hs).add ((contDiff_const.sub hs).div_const 2)
  refine (contDiff_const.mul (hl.pow 2)).div (contDiff_const.add (contDiff_const.mul (hl.pow 2)))
    fun Z => ?_
  have := liftCoord_pos Z
  positivity

/-- In the column exactly the middle plane is at the level. -/
lemma columnTime_eq_levelTime_iff {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 20))
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1) (h1 : |z 1| ≤ 2) :
    4 / (121 / 25 * ‖columnPoint c z‖ ^ 2 + 4) =
        levelTime ((‖columnPoint c z‖⁻¹ • columnPoint c z) 2) ↔ z 1 = 0 := by
  obtain ⟨hz1, hz1'⟩ := abs_le.1 h1
  set w := 26 / 25 - z 1 / 50 with hw
  have hw1 : 1 ≤ w := by linarith
  have hN2 : ‖columnPoint c z‖ ^ 2 = (c * z 0 * w) ^ 2 + (c * z 2) ^ 2 + w ^ 2 :=
    norm_sq_columnPoint c z
  set N := ‖columnPoint c z‖
  have hx : (c * z 0) ^ 2 ≤ 1 / 400 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num]
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 h0, hc.1, hc.2]
  have hy : (c * z 2) ^ 2 ≤ 1 / 400 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num]
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 h2, hc.1, hc.2]
  have hN0 : 0 < N := by
    have : 0 ≤ N := norm_nonneg _
    nlinarith [sq_nonneg (c * z 0 * w), sq_nonneg (c * z 2)]
  have hN : N ≤ 2 * w := by
    rw [mul_pow (c * z 0) w 2] at hN2
    nlinarith
  have hZ : (N⁻¹ • columnPoint c z) 2 = w / N := by
    simp [columnPoint, hw, div_eq_inv_mul]
  rw [hZ, levelTime_eq (by rw [le_div_iff₀ hN0]; linarith)]
  constructor
  · intro h
    field_simp at h
    have h2w : w ^ 2 = (26 / 25) ^ 2 := by
      have hN2' : 0 < N ^ 2 := by positivity
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2w with e | e <;> linarith
  · intro h
    rw [hw, h]
    field_simp
    ring

/-- The time along a vertical line in the middle plane. -/
def lineTime (c y t : ℝ) : ℝ :=
  4 / (121 / 25 * ((1 + (c * y) ^ 2) * (26 / 25 - t / 50) ^ 2) + 4)

lemma columnTime_line (c y t : ℝ) :
    4 / (121 / 25 * ‖columnPoint c !₂[y, t, 0]‖ ^ 2 + 4) = lineTime c y t := by
  rw [lineTime, norm_sq_columnPoint]
  simp
  ring

lemma lineTime_mem (c y t : ℝ) : lineTime c y t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by rw [lineTime]; positivity, ?_⟩
  rw [lineTime, div_le_one (by positivity)]
  nlinarith [show 0 ≤ (1 + (c * y) ^ 2) * (26 / 25 - t / 50) ^ 2 by positivity]

lemma contDiff_lineTime (c y : ℝ) : ContDiff ℝ ∞ (lineTime c y) :=
  contDiff_const.div (by fun_prop) fun t => by positivity

lemma deriv_lineTime_pos (c y : ℝ) {t : ℝ} (ht : t < 52) : 0 < deriv (lineTime c y) t := by
  have hw : 0 < 26 / 25 - t / 50 := by linarith
  have hd := ((((((hasDerivAt_id' t).div_const 50).const_sub (26 / 25)).fun_pow 2).const_mul
    (1 + (c * y) ^ 2)).const_mul (121 / 25)).add_const 4
  have h := (hasDerivAt_const t (4 : ℝ)).fun_div hd (by positivity)
  rw [show deriv (lineTime c y) t = _ from h.deriv]
  refine div_pos ?_ (by positivity)
  norm_num
  positivity

end Canon.RowSplit

end
