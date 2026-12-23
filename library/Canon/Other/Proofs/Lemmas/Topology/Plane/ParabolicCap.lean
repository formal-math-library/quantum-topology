import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The half disc as a cap under a parabola

The plane is embedded in a bounded part of itself so that the upper half of the unit disc becomes
the region between the segment from `-1` to `1` and the parabola `y = 1 - x²`, the diameter being
moved along itself.

## Main definitions

* `Canon.diameterMap`, `Canon.parabolaMap`.

## Main results

* `Canon.isOpenEmbedding_parabolaMap`, `Canon.norm_le_one_iff_parabolaMap`,
  `Canon.parabolaMap_ofReal`.
-/

noncomputable section

open Set Topology

namespace Canon

/-- An increasing map of the line onto a bounded interval fixing `-1`, `0` and `1`. -/
def diameterMap (x : ℝ) : ℝ := √2 / √(1 + x ^ 2) * x

/-- The function that is one on the two parabolas `|y| = 1 - x²` and is homogeneous. -/
def parabolaGauge (z : ℂ) : ℝ := (|z.im| + √(z.im ^ 2 + 4 * z.re ^ 2)) / 2

/-- The rays are stretched so that the round discs go to the regions between two parabolas. -/
def parabolaStretch (z : ℂ) : ℂ := (‖z‖ / parabolaGauge z) • z

/-- The plane embedded in a bounded part of itself, the upper half of the unit disc going to the
cap between the segment from `-1` to `1` and the parabola. -/
def parabolaMap (z : ℂ) : ℂ := parabolaStretch ((√2 / √(1 + ‖z‖ ^ 2)) • z)

theorem continuous_parabolaGauge : Continuous parabolaGauge := by
  unfold parabolaGauge; fun_prop

theorem parabolaGauge_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    parabolaGauge (a • z) = a * parabolaGauge z := by
  simp only [parabolaGauge, Complex.smul_im, Complex.smul_re, smul_eq_mul, abs_mul,
    abs_of_nonneg ha]
  rw [show (a * z.im) ^ 2 + 4 * (a * z.re) ^ 2 = a ^ 2 * (z.im ^ 2 + 4 * z.re ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

theorem abs_im_le_parabolaGauge (z : ℂ) : |z.im| ≤ parabolaGauge z := by
  have h : |z.im| ≤ √(z.im ^ 2 + 4 * z.re ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg z.re])
  unfold parabolaGauge; linarith

theorem abs_re_le_parabolaGauge (z : ℂ) : |z.re| ≤ parabolaGauge z := by
  have h : |2 * z.re| ≤ √(z.im ^ 2 + 4 * z.re ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg z.im])
  rw [abs_mul, abs_two] at h
  unfold parabolaGauge; linarith [abs_nonneg z.im]

theorem norm_le_two_mul_parabolaGauge (z : ℂ) : ‖z‖ ≤ 2 * parabolaGauge z := by
  linarith [Complex.norm_le_abs_re_add_abs_im z, abs_im_le_parabolaGauge z,
    abs_re_le_parabolaGauge z]

theorem parabolaGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < parabolaGauge z := by
  linarith [norm_pos_iff.2 hz, norm_le_two_mul_parabolaGauge z]

/-- The square equation of the gauge. -/
theorem parabolaGauge_sq (z : ℂ) : parabolaGauge z ^ 2 = |z.im| * parabolaGauge z + z.re ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ z.im ^ 2 + 4 * z.re ^ 2 by positivity)
  simp only [parabolaGauge]
  linear_combination h / 4 - sq_abs z.im / 4

theorem parabolaGauge_le_one_iff (z : ℂ) : parabolaGauge z ≤ 1 ↔ |z.im| + z.re ^ 2 ≤ 1 := by
  have h := parabolaGauge_sq z
  have hle := abs_im_le_parabolaGauge z
  constructor <;> intro h' <;> nlinarith [abs_nonneg z.im]

theorem parabolaGauge_eq_one_iff (z : ℂ) : parabolaGauge z = 1 ↔ |z.im| + z.re ^ 2 = 1 := by
  have h := parabolaGauge_sq z
  have hle := abs_im_le_parabolaGauge z
  constructor <;> intro h'
  · rw [h'] at h
    linarith
  · nlinarith [abs_nonneg z.im]

theorem parabolaGauge_parabolaStretch (z : ℂ) : parabolaGauge (parabolaStretch z) = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [parabolaStretch, parabolaGauge]
  rw [parabolaStretch, parabolaGauge_smul (div_nonneg (norm_nonneg _) (parabolaGauge_pos hz).le),
    div_mul_cancel₀ _ (parabolaGauge_pos hz).ne']

theorem norm_parabolaStretch_le (z : ℂ) : ‖parabolaStretch z‖ ≤ 2 * ‖z‖ :=
  (norm_le_two_mul_parabolaGauge _).trans_eq (by rw [parabolaGauge_parabolaStretch])

/-- The inverse of the stretch of the rays. -/
private def parabolaStretchInv (w : ℂ) : ℂ := (parabolaGauge w / ‖w‖) • w

private theorem norm_parabolaStretchInv (w : ℂ) :
    ‖parabolaStretchInv w‖ = parabolaGauge w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [parabolaStretchInv, parabolaGauge]
  rw [parabolaStretchInv, norm_smul, Real.norm_of_nonneg
    (div_nonneg (parabolaGauge_pos hw).le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- A stretch of rays by a nonnegative homogeneous factor of degree one is continuous. -/
private theorem continuous_smul_ray {a : ℂ → ℝ} (ha : ContinuousOn a {0}ᶜ) {C : ℝ}
    (hC : ∀ z, ‖a z • z‖ ≤ C * ‖z‖) : Continuous fun z => a z • z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, smul_zero]
    refine squeeze_zero_norm (fun z => hC z) ?_
    simpa using ((continuous_const (y := C)).fun_mul continuous_norm).tendsto (0 : ℂ)
  · exact (ha.continuousAt (isOpen_compl_singleton.mem_nhds hz)).smul continuousAt_id

/-- The stretch of the rays as a homeomorphism. -/
private def parabolaStretchHomeomorph : ℂ ≃ₜ ℂ where
  toFun := parabolaStretch
  invFun := parabolaStretchInv
  left_inv z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [parabolaStretch, parabolaStretchInv]
    have hpos := div_pos (norm_pos_iff.2 hz) (parabolaGauge_pos hz)
    rw [parabolaStretchInv, parabolaGauge_parabolaStretch]
    simp only [parabolaStretch, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul]
    rw [show ‖z‖ / (‖z‖ / parabolaGauge z * ‖z‖) * (‖z‖ / parabolaGauge z) = 1 by
      field_simp [(parabolaGauge_pos hz).ne', norm_ne_zero_iff.2 hz], one_smul]
  right_inv w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [parabolaStretch, parabolaStretchInv]
    have hpos := div_pos (parabolaGauge_pos hw) (norm_pos_iff.2 hw)
    rw [parabolaStretch, norm_parabolaStretchInv]
    simp only [parabolaStretchInv, parabolaGauge_smul hpos.le, smul_smul]
    rw [show parabolaGauge w / (parabolaGauge w / ‖w‖ * parabolaGauge w) *
        (parabolaGauge w / ‖w‖) = 1 by
      field_simp [(parabolaGauge_pos hw).ne', norm_ne_zero_iff.2 hw], one_smul]
  continuous_toFun := continuous_smul_ray (a := fun z => ‖z‖ / parabolaGauge z)
    (continuous_norm.continuousOn.div continuous_parabolaGauge.continuousOn
      fun z hz => (parabolaGauge_pos hz).ne') norm_parabolaStretch_le
  continuous_invFun := continuous_smul_ray (a := fun w => parabolaGauge w / ‖w‖) (C := 2)
    (continuous_parabolaGauge.continuousOn.div continuous_norm.continuousOn
      fun w hw => norm_ne_zero_iff.2 hw) fun w => by
      show ‖parabolaStretchInv w‖ ≤ _
      rw [norm_parabolaStretchInv, parabolaGauge]
      have h : √(w.im ^ 2 + 4 * w.re ^ 2) ≤ |w.im| + 2 * |w.re| :=
        Real.sqrt_le_iff.2 ⟨by positivity, by
          nlinarith [sq_abs w.im, sq_abs w.re, mul_nonneg (abs_nonneg w.im) (abs_nonneg w.re)]⟩
      linarith [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]

theorem contDiff_diameterMap : ContDiff ℝ ⊤ diameterMap :=
  (contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne').mul contDiff_id

theorem strictMono_diameterMap : StrictMono diameterMap := by
  intro a b hab
  have hA : (0 : ℝ) < √(1 + a ^ 2) := by positivity
  have hB : (0 : ℝ) < √(1 + b ^ 2) := by positivity
  have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
  have hb := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + b ^ 2 by positivity)
  have key : a * √(1 + b ^ 2) < b * √(1 + a ^ 2) := by
    rcases le_or_gt 0 a with h₁ | h₁
    · by_contra! h
      nlinarith [mul_self_le_mul_self (mul_nonneg (h₁.trans hab.le) hA.le) h]
    · rcases le_or_gt 0 b with h₂ | h₂
      · exact (mul_neg_of_neg_of_pos h₁ hB).trans_le (mul_nonneg h₂ hA.le)
      · by_contra! h
        nlinarith [mul_self_le_mul_self (mul_nonneg (neg_nonneg.2 h₁.le) hB.le)
          (show -a * √(1 + b ^ 2) ≤ -b * √(1 + a ^ 2) by linarith)]
  unfold diameterMap
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hA hB]
  nlinarith [mul_lt_mul_of_pos_left key (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))]

theorem diameterMap_one : diameterMap 1 = 1 := by
  norm_num [diameterMap]

theorem diameterMap_neg_one : diameterMap (-1) = -1 := by
  norm_num [diameterMap]

theorem abs_diameterMap_lt (x : ℝ) : |diameterMap x| < 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : (0 : ℝ) < √(1 + x ^ 2) := by positivity
  have hsq : diameterMap x ^ 2 < 4 := by
    rw [diameterMap, mul_pow, div_pow, h, h2, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [sq_nonneg x]
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

theorem isOpenEmbedding_parabolaMap : IsOpenEmbedding parabolaMap := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h : parabolaMap = parabolaStretchHomeomorph ∘ (fun z : ℂ => (√2 : ℝ) • z) ∘
      fun z => ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) z) := by
    funext z
    simp only [parabolaMap, Function.comp_apply, OpenPartialHomeomorph.univUnitBall_apply,
      smul_smul]
    rfl
  rw [h]
  exact parabolaStretchHomeomorph.isOpenEmbedding.comp ((Homeomorph.smulOfNeZero _
    h2).isOpenEmbedding.comp
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl))

theorem norm_parabolaMap_lt (z : ℂ) : ‖parabolaMap z‖ < 4 := by
  refine (norm_parabolaStretch_le _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := abs_diameterMap_lt ‖z‖
  rw [diameterMap, abs_of_nonneg (by positivity)] at this
  linarith

theorem parabolaMap_ofReal (x : ℝ) : parabolaMap x = diameterMap x := by
  have h : ((√2 / √(1 + ‖(x : ℂ)‖ ^ 2)) • (x : ℂ)) = (diameterMap x : ℂ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, diameterMap, Complex.real_smul]
    push_cast
    ring
  rw [parabolaMap, h, parabolaStretch]
  rcases eq_or_ne (diameterMap x) 0 with h0 | h0
  · simp [h0]
  rw [show parabolaGauge (diameterMap x : ℂ) = |diameterMap x| by
    simp [parabolaGauge, Real.sqrt_mul, Real.sqrt_sq_eq_abs, show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]]
  rw [Complex.norm_real, Real.norm_eq_abs, div_self (abs_ne_zero.2 h0), one_smul]

theorem parabolaMap_im_pos_iff (z : ℂ) : 0 < (parabolaMap z).im ↔ 0 < z.im := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [parabolaMap, parabolaStretch]
  have hs : (√2 / √(1 + ‖z‖ ^ 2)) • z ≠ 0 := smul_ne_zero (by positivity) hz
  simp only [parabolaMap, parabolaStretch, Complex.smul_im, smul_eq_mul]
  rw [mul_pos_iff_of_pos_left (div_pos (norm_pos_iff.2 hs) (parabolaGauge_pos hs)),
    mul_pos_iff_of_pos_left (by positivity)]

theorem parabolaMap_im_nonneg_iff (z : ℂ) : 0 ≤ (parabolaMap z).im ↔ 0 ≤ z.im := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [parabolaMap, parabolaStretch]
  have hs : (√2 / √(1 + ‖z‖ ^ 2)) • z ≠ 0 := smul_ne_zero (by positivity) hz
  simp only [parabolaMap, parabolaStretch, Complex.smul_im, smul_eq_mul]
  rw [mul_nonneg_iff_of_pos_left (div_pos (norm_pos_iff.2 hs) (parabolaGauge_pos hs)),
    mul_nonneg_iff_of_pos_left (by positivity)]

theorem parabolaGauge_parabolaMap (z : ℂ) :
    parabolaGauge (parabolaMap z) = diameterMap ‖z‖ := by
  rw [parabolaMap, parabolaGauge_parabolaStretch, norm_smul, Real.norm_of_nonneg (by positivity),
    diameterMap]

theorem norm_le_one_iff_parabolaMap {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ ≤ 1 ↔ (parabolaMap z).im + (parabolaMap z).re ^ 2 ≤ 1 := by
  rw [← abs_of_nonneg ((parabolaMap_im_nonneg_iff z).2 hz), ← parabolaGauge_le_one_iff,
    parabolaGauge_parabolaMap]
  nth_rw 2 [← diameterMap_one]
  exact strictMono_diameterMap.le_iff_le.symm

theorem norm_eq_one_iff_parabolaMap {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ = 1 ↔ (parabolaMap z).im + (parabolaMap z).re ^ 2 = 1 := by
  rw [← abs_of_nonneg ((parabolaMap_im_nonneg_iff z).2 hz), ← parabolaGauge_eq_one_iff,
    parabolaGauge_parabolaMap]
  nth_rw 2 [← diameterMap_one]
  exact strictMono_diameterMap.injective.eq_iff.symm

end Canon
