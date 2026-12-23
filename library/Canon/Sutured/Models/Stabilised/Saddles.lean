/-
The two zeros of the field of the stabilised ball.
-/
import Canon.Manifold.Models.ClosedBallInteriorChart
import Canon.Sutured.Diagram
import Canon.Sutured.Models.Stabilised.Field

/-!
# The zeros of the field of the stabilised ball

At `(0, 0, ± ε)`, with `ε` the scale, the quotient `(z ∓ 1) / (z ± 1)` of the vertical coordinate
of the model replaces it by one in which the field is linear.

## Main definitions

* `Sutured.Stabilised.lowerPoint`, `Sutured.Stabilised.upperPoint`: the two zeros.

## Main results

* `Sutured.Stabilised.isLowerSaddle_lowerPoint`, `Sutured.Stabilised.isUpperSaddle_upperPoint`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (contDiff_coord)

/-- The point of the axis with coordinate `σ` in the model. -/
def axisPoint (σ : ℝ) : Space := !₂[0, 0, σ * scale]

theorem norm_axisPoint (σ : ℝ) : ‖axisPoint σ‖ = |σ * scale| := by
  simp [axisPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

theorem norm_axisPoint_le {σ : ℝ} (hσ : σ ^ 2 = 1) : ‖axisPoint σ‖ ≤ 1 := by
  rw [norm_axisPoint, abs_mul, abs_of_pos scale_pos,
    show |σ| = 1 by rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp, one_mul]
  linarith [scale_le]

/-- The zero of index one. -/
def lowerPoint : ClosedBall 3 := ClosedBall.mk (axisPoint 1) (norm_axisPoint_le (by norm_num))

/-- The zero of index two. -/
def upperPoint : ClosedBall 3 := ClosedBall.mk (axisPoint (-1)) (norm_axisPoint_le (by norm_num))

/-- The points near `axisPoint σ`. -/
def zeroSource (σ : ℝ) : Set Space :=
  {u | axisSq (coord u) < 1 / 4 ∧ 1 / 2 < σ * coord u 2 ∧ σ * coord u 2 < 3 / 2}

/-- Coordinates near `axisPoint σ`. -/
def zeroCoord (σ : ℝ) (u : Space) : Space :=
  !₂[coord u 1 + 2, coord u 0, (coord u 2 - σ) / (coord u 2 + σ)]

/-- The inverse of `zeroCoord`. -/
def zeroCoordInv (σ : ℝ) (y : Space) : Space :=
  scale • !₂[y 1, y 0 - 2, σ * (1 + y 2) / (1 - y 2)]

/-- The values of `zeroCoord`. -/
def zeroTarget (σ : ℝ) : Set Space := {y | y 2 < 1} ∩ zeroCoordInv σ ⁻¹' zeroSource σ

theorem coord_zeroCoordInv (σ : ℝ) (y : Space) :
    coord (zeroCoordInv σ y) = !₂[y 1, y 0 - 2, σ * (1 + y 2) / (1 - y 2)] := by
  rw [coord, zeroCoordInv, inv_smul_smul₀ scale_pos.ne']

theorem sq_two_le_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    coord u 2 ^ 2 ≤ 9 / 4 := by
  have := hu.2
  nlinarith

theorem add_ne_zero_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    coord u 2 + σ ≠ 0 := fun h => by
  have h1 := hu.2.1
  have h2 : σ * (coord u 2 + σ) = 0 := by rw [h, mul_zero]
  nlinarith

theorem norm_sq_lt_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    ‖u‖ ^ 2 < 4 * scale ^ 2 := by
  have h1 := coord_radius u
  have h2 : axisSq (coord u) + coord u 2 ^ 2 < 4 := by linarith [hu.1, sq_two_le_of_mem hσ hu]
  rw [h1, div_lt_iff₀ (pow_pos scale_pos 2)] at h2
  exact h2

theorem ambientField_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    ambientField u = scale •
      !₂[coord u 0, -coord u 1, (coord u 2 ^ 2 - 1) / 2] := by
  have hz := sq_two_le_of_mem hσ hu
  have hr := hu.1
  rw [ambientField_of_small (by nlinarith [norm_sq_lt_of_mem hσ hu, twenty_five_mul_sq_scale_lt]),
    coreField, coreWeight_of_le (by linarith), vertical_of_le (by linarith) (by linarith),
    one_mul, one_mul]

theorem contDiffAt_zeroCoord {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    ContDiffAt ℝ ∞ (zeroCoord σ) u := by
  have hc : ∀ i, ContDiff ℝ ∞ fun v => coord v i := fun i => (contDiff_coord i).comp contDiff_coord'
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((hc 1).add contDiff_const).contDiffAt
  · exact (hc 0).contDiffAt
  · exact ((hc 2).sub contDiff_const).contDiffAt.div ((hc 2).add contDiff_const).contDiffAt
      (add_ne_zero_of_mem hσ hu)

theorem contDiffAt_zeroCoordInv (σ : ℝ) {y : Space} (hy : y 2 < 1) :
    ContDiffAt ℝ ∞ (zeroCoordInv σ) y := by
  refine (contDiffAt_piLp' 2 fun i => ?_).const_smul scale
  fin_cases i
  · exact (contDiff_coord 1).contDiffAt
  · exact ((contDiff_coord 0).sub contDiff_const).contDiffAt
  · exact (contDiff_const.mul (contDiff_const.add (contDiff_coord 2))).contDiffAt.div
      (contDiff_const.sub (contDiff_coord 2)).contDiffAt (by linarith [show y 2 < 1 from hy])

theorem zeroCoordInv_zeroCoord {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    zeroCoordInv σ (zeroCoord σ u) = u := by
  have h := add_ne_zero_of_mem hσ hu
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have h1 : 1 - (coord u 2 - σ) / (coord u 2 + σ) = 2 * σ / (coord u 2 + σ) := by
    field_simp
    ring
  have h2 : σ * (1 + (coord u 2 - σ) / (coord u 2 + σ)) /
      (1 - (coord u 2 - σ) / (coord u 2 + σ)) = coord u 2 := by
    rw [h1]
    field_simp
    ring
  have hs := scale_pos.ne'
  ext i
  fin_cases i <;> simp [zeroCoordInv, zeroCoord, h2] <;> simp [coord_apply] <;> field_simp

theorem zeroCoord_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {u : Space} (hu : u ∈ zeroSource σ) :
    zeroCoord σ u ∈ zeroTarget σ := by
  refine ⟨?_, by rw [mem_preimage, zeroCoordInv_zeroCoord hσ hu]; exact hu⟩
  show (zeroCoord σ u) 2 < 1
  simp only [zeroCoord, Matrix.cons_val]
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · rw [div_lt_one (by linarith [hu.2.1])]; linarith
  · rw [div_lt_one_of_neg (by linarith [hu.2.1])]; linarith

theorem zeroCoord_zeroCoordInv {σ : ℝ} (hσ : σ ^ 2 = 1) {y : Space} (hy : y ∈ zeroTarget σ) :
    zeroCoord σ (zeroCoordInv σ y) = y := by
  have h1 : 1 - y 2 ≠ 0 := by linarith [show y 2 < 1 from hy.1]
  have h3 : (σ * (1 + y 2) / (1 - y 2) - σ) / (σ * (1 + y 2) / (1 - y 2) + σ) = y 2 := by
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    field_simp
    ring
  ext i
  fin_cases i <;> simp [zeroCoord, coord_zeroCoordInv, h3]

/-- The coordinates near a zero. -/
def zeroHomeomorph (σ : ℝ) (hσ : σ ^ 2 = 1) : OpenPartialHomeomorph Space Space where
  toFun := zeroCoord σ
  invFun := zeroCoordInv σ
  source := zeroSource σ
  target := zeroTarget σ
  map_source' _ hu := zeroCoord_mem hσ hu
  map_target' _ hy := hy.2
  left_inv' _ hu := zeroCoordInv_zeroCoord hσ hu
  right_inv' _ hy := zeroCoord_zeroCoordInv hσ hy
  open_source := by
    have hc : ∀ i, Continuous fun v => coord v i := fun i =>
      ((contDiff_coord i).comp contDiff_coord').continuous
    exact (isOpen_lt (contDiff_axisSq.continuous.comp contDiff_coord'.continuous)
      continuous_const).inter ((isOpen_lt continuous_const (continuous_const.mul (hc 2))).inter
        (isOpen_lt (continuous_const.mul (hc 2)) continuous_const))
  open_target := by
    have hc : ∀ i, Continuous fun v => coord v i := fun i =>
      ((contDiff_coord i).comp contDiff_coord').continuous
    exact ContinuousOn.isOpen_inter_preimage
      (fun y hy => (contDiffAt_zeroCoordInv σ hy).continuousAt.continuousWithinAt)
      (isOpen_lt (contDiff_coord 2).continuous continuous_const)
      ((isOpen_lt (contDiff_axisSq.continuous.comp contDiff_coord'.continuous)
      continuous_const).inter ((isOpen_lt continuous_const (continuous_const.mul (hc 2))).inter
        (isOpen_lt (continuous_const.mul (hc 2)) continuous_const)))
  continuousOn_toFun _ hu := (contDiffAt_zeroCoord hσ hu).continuousAt.continuousWithinAt
  continuousOn_invFun _ hy := (contDiffAt_zeroCoordInv σ hy.1).continuousAt.continuousWithinAt

theorem hasDerivAt_zeroCoord {σ : ℝ} (hσ : σ ^ 2 = 1) {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (ambientField (c t)) t) (hx : c t ∈ zeroSource σ) :
    HasDerivAt (fun r => zeroCoord σ (c r))
      !₂[-(zeroCoord σ (c t) 0 - 2), zeroCoord σ (c t) 1, σ * zeroCoord σ (c t) 2] t := by
  have h : ∀ i, HasDerivAt (fun r => coord (c r) i)
      (!₂[coord (c t) 0, -coord (c t) 1, (coord (c t) 2 ^ 2 - 1) / 2] i) t := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.const_smul scale⁻¹)).congr_deriv (by
        rw [ambientField_of_mem hσ hx, inv_smul_smul₀ scale_pos.ne']; rfl)
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun r i => zeroCoord σ (c r) i) (hasDerivAt_pi.2 fun i => ?_)
  have hne := add_ne_zero_of_mem hσ hx
  fin_cases i
  · refine ((h 1).add_const 2).congr_deriv ?_
    simp [zeroCoord]
  · refine (h 0).congr_deriv ?_
    simp [zeroCoord]
  · refine (((h 2).sub_const σ).div ((h 2).add_const σ) hne).congr_deriv ?_
    simp [zeroCoord]
    field_simp
    linear_combination (2 * σ) * hσ

theorem axisPoint_mem {σ : ℝ} (hσ : σ ^ 2 = 1) : axisPoint σ ∈ zeroSource σ := by
  have h2 : σ * (σ * scale / scale) = 1 := by
    rw [mul_div_cancel_right₀ _ scale_pos.ne']; linear_combination hσ
  refine ⟨?_, ?_, ?_⟩ <;> simp [axisSq, coord_apply, axisPoint, h2] <;> norm_num

/-- Coordinates `A ∘ zeroCoord σ` give a zero of index `k` when `A` keeps the first coordinate
and turns the rates into the signs of that index. -/
theorem hasStandardZero_axisPoint {σ : ℝ} (hσ : σ ^ 2 = 1) (A : Space ≃L[ℝ] Space) (k : ℕ)
    (h0 : ∀ y, A y 0 = y 0)
    (hA : ∀ y : Space, A !₂[-y 0, y 1, σ * y 2] =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * A y i) :
    HasStandardZero field (ClosedBall.mk (axisPoint σ) (norm_axisPoint_le hσ)) k := by
  let e : OpenPartialHomeomorph Space Space :=
    (zeroHomeomorph σ hσ).trans A.toHomeomorph.toOpenPartialHomeomorph
  have hes : e.source = zeroSource σ := by simp [e, zeroHomeomorph]
  have hev : ∀ x, e x = A (zeroCoord σ x) := fun x => rfl
  obtain ⟨E, hE, hEs, hEv⟩ := ClosedBall.exists_interior_chart e
    (fun x hx => (A.contDiff.contDiffAt.comp x
      (contDiffAt_zeroCoord hσ (hes ▸ hx))).contDiffWithinAt)
    (fun y hy => by
      have hy' : A.symm y ∈ zeroTarget σ := hy.2
      exact ((contDiffAt_zeroCoordInv σ hy'.1).comp y A.symm.contDiff.contDiffAt).contDiffWithinAt)
    (fun x hx => by
      nlinarith [norm_sq_lt_of_mem hσ (hes ▸ hx), twenty_five_mul_sq_scale_lt, norm_nonneg x])
    (fun y hy => by
      have hy' : A.symm y ∈ zeroTarget σ := hy.2
      have h1 := hy'.2.1
      rw [coord_zeroCoordInv] at h1
      simp [axisSq] at h1
      rw [← A.apply_symm_apply y, h0]
      nlinarith [sq_nonneg (A.symm y 1)])
  set p := ClosedBall.mk (axisPoint σ) (norm_axisPoint_le hσ)
  have hp : p.val ∈ e.source := hes.symm ▸ axisPoint_mem hσ
  refine ⟨?_, E, hE, hEs.symm ▸ hp, fun q hq => ?_⟩
  · rw [ClosedBall.interior_eq]
    show ‖axisPoint σ‖ < 1
    nlinarith [norm_sq_lt_of_mem hσ (axisPoint_mem hσ), twenty_five_mul_sq_scale_lt,
      norm_nonneg (axisPoint σ)]
  have hq' : q.val ∈ e.source := by rw [hEs] at hq; exact hq
  have hqs : q.val ∈ zeroSource σ := hes ▸ hq'
  rw [hEv q hq, hEv p (hEs.symm ▸ hp)]
  have hG : ContDiffAt ℝ ∞ (fun x => A (zeroCoord σ x)) q.val :=
    A.contDiff.contDiffAt.comp q.val (contDiffAt_zeroCoord hσ hqs)
  have hloc : (fun r : ClosedBall 3 => (E r).1) =ᶠ[𝓝 q]
      (fun x => A (zeroCoord σ x)) ∘ ClosedBall.val := by
    filter_upwards [E.open_source.mem_nhds hq] with r hr
    exact hEv r hr
  have hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (fun r : ClosedBall 3 => (E r).1) q =
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (zeroCoord σ x)) q.val).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (ClosedBall.val : ClosedBall 3 → Space) q) :=
    hloc.mfderiv_eq.trans (mfderiv_comp q (hG.contMDiffAt.mdifferentiableAt (by simp))
      ((ClosedBall.contMDiff_val q).mdifferentiableAt (by simp)))
  refine (congrArg (fun L : TangentSpace (𝓡∂ 3) q →L[ℝ] Space => L (field q)) hd).trans ?_
  show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun x => A (zeroCoord σ x)) q.val
    (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Space) q (field q)) = _
  rw [mfderiv_eq_fderiv, mvfderiv_val_field]
  have hc : HasDerivAt (fun t : ℝ => q.val + t • ambientField q.val) (ambientField q.val) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ambientField q.val)).const_add q.val
  have h1 := hasDerivAt_zeroCoord hσ (c := fun t : ℝ => q.val + t • ambientField q.val) (t := 0)
    (by simpa using hc) (by simpa using hqs)
  have h3 := ((hG.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc
    (by simp)
  refine (h3.unique (A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)).trans ?_
  simp only [zero_smul, add_zero]
  have hpv : zeroCoord σ p.val = !₂[2, 0, 0] := by
    ext i
    fin_cases i <;> simp [p, zeroCoord, coord_apply, axisPoint, scale_pos.ne']
  rw [hev, hev, hpv]
  have h := hA (zeroCoord σ q.val - !₂[2, 0, 0])
  simp only [map_sub] at h
  simp only [PiLp.sub_apply] at h
  refine Eq.trans ?_ h
  refine congrArg A ?_
  ext i
  fin_cases i <;> simp

theorem level_axisPoint {σ : ℝ} (hσ : σ ^ 2 = 1) : level (axisPoint σ) = -(σ * scale) / 3 := by
  have hy : coord (axisPoint σ) = !₂[0, 0, σ] := by
    ext i
    fin_cases i <;> simp [coord_apply, axisPoint, scale_pos.ne']
  rw [level_of_le (by
    nlinarith [norm_sq_lt_of_mem hσ (axisPoint_mem hσ), twenty_five_mul_sq_scale_lt]), hy, bend]
  simp only [axisSq, saddleFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_pow (two_ne_zero), add_zero, sub_zero, zero_div, mul_zero]
  rw [nearWeight_of_le zero_le_one, dipIntegral_of_sq_le (by linarith)]
  linear_combination (scale * σ / 6) * hσ

theorem height_neg_of_level_neg {p : ClosedBall 3} (h : level p.val < 0) : height p < 0 := by
  refine div_neg_of_neg_of_pos ?_ (defects_pos p.norm_val_le)
  simp only [lowerDefect, upperDefect]
  linarith [bump_sub_sign.2 h]

theorem height_pos_of_level_pos {p : ClosedBall 3} (h : 0 < level p.val) : 0 < height p := by
  refine div_pos ?_ (defects_pos p.norm_val_le)
  simp only [lowerDefect, upperDefect]
  linarith [bump_sub_sign.1 h]

/-- `lowerPoint` is a zero of index one at negative height. -/
theorem isLowerSaddle_lowerPoint : IsLowerSaddle field height lowerPoint := by
  refine ⟨hasStandardZero_axisPoint (by norm_num) (ContinuousLinearEquiv.refl ℝ Space) 1
    (fun _ => rfl) fun y => ?_, height_neg_of_level_neg ?_⟩
  · ext i
    fin_cases i <;> simp
  · rw [lowerPoint, ClosedBall.val_mk, level_axisPoint (by norm_num)]
    linarith [scale_pos]

/-- `upperPoint` is a zero of index two at positive height. -/
theorem isUpperSaddle_upperPoint : IsUpperSaddle field height upperPoint := by
  refine ⟨hasStandardZero_axisPoint (by norm_num)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).toContinuousLinearEquiv 2
    (fun _ => by simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
      Equiv.swap_apply_def]) fun y => ?_, height_pos_of_level_pos ?_⟩
  · ext i
    fin_cases i <;>
      simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  · rw [upperPoint, ClosedBall.val_mk, level_axisPoint (by norm_num)]
    linarith [scale_pos]

end Sutured.Stabilised
