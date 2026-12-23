/-
The two circles on the surface of the stabilised ball.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Sutured.Models.Stabilised.Flow
import Canon.Sutured.Models.Stabilised.Surface

/-!
# The circles of the stabilised ball

The oval of the zero of index one is parametrised by the circle: the height runs between `0` and
`√3` with the real part, and the other coordinate is a multiple of the imaginary part.  The oval
of the other zero is its image under the symmetry.  They cross once, at the centre, transversally.

## Main definitions

* `Sutured.Stabilised.lowerCircle`, `Sutured.Stabilised.upperCircle`.

## Main results

* `Sutured.Stabilised.image_range_lowerCircle`, `Sutured.Stabilised.image_range_upperCircle`.
* `Sutured.Stabilised.transverse_circles`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (contDiff_coord)

attribute [local instance] finrank_real_complex_fact'

/-- The height in the model of the point of the oval with parameter `w`. -/
def ovalHeight (w : ℂ) : ℝ := Real.sqrt 3 * (1 + w.re) / 2

/-- The half width of the oval at the height `z`, up to the sine of the parameter. -/
def ovalWidth (z : ℝ) : ℝ :=
  Real.sqrt ((z + Real.sqrt 3) / (8 * (steepness + (z ^ 3 / 6 - z / 2))))

/-- The point of the oval with parameter `w`. -/
def ovalPoint (w : ℂ) : Space :=
  scale • !₂[w.im * ovalWidth (ovalHeight w), 0, ovalHeight w]

theorem sqrt_three : 0 < Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 ∧ Real.sqrt 3 ^ 2 = 3 :=
  ⟨by positivity, by rw [Real.sqrt_le_left] <;> norm_num, Real.sq_sqrt (by norm_num)⟩

theorem ovalHeight_mem (w : Circle) : ovalHeight w ∈ Icc 0 (Real.sqrt 3) := by
  have h := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))
  have h3 := sqrt_three.1
  unfold ovalHeight
  constructor <;> nlinarith

theorem ovalDenom_pos {z : ℝ} (hz : z ∈ Icc 0 (Real.sqrt 3)) :
    999 ≤ steepness + (z ^ 3 / 6 - z / 2) ∧ 0 < steepness + (z ^ 3 / 6 - z / 2) := by
  have h := thousand_le_steepness
  have h3 : z ≤ 2 := hz.2.trans sqrt_three.2.1
  constructor <;> nlinarith [pow_nonneg hz.1 3, hz.1]

theorem ovalWidth_pos {z : ℝ} (hz : z ∈ Icc 0 (Real.sqrt 3)) : 0 < ovalWidth z :=
  Real.sqrt_pos.2 (div_pos (by linarith [hz.1, sqrt_three.1])
    (by linarith [(ovalDenom_pos hz).2]))

theorem ovalWidth_sq {z : ℝ} (hz : z ∈ Icc 0 (Real.sqrt 3)) :
    ovalWidth z ^ 2 = (z + Real.sqrt 3) / (8 * (steepness + (z ^ 3 / 6 - z / 2))) :=
  Real.sq_sqrt (div_nonneg (by linarith [hz.1, sqrt_three.1])
    (by linarith [(ovalDenom_pos hz).2]))

theorem coord_ovalPoint (w : ℂ) :
    coord (ovalPoint w) = !₂[w.im * ovalWidth (ovalHeight w), 0, ovalHeight w] := by
  rw [coord, ovalPoint, inv_smul_smul₀ scale_pos.ne']

theorem im_sq_add_re_sq (w : Circle) : (w : ℂ).im ^ 2 + (w : ℂ).re ^ 2 = 1 := by
  rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring

/-- The points of the circle lie on the oval. -/
theorem ovalPoint_mem (w : Circle) : ovalPoint w ∈ lowerOval ∧ ‖ovalPoint w‖ ^ 2 ≤ 1 / 64 := by
  have hz := ovalHeight_mem w
  obtain ⟨hD, hD0⟩ := ovalDenom_pos hz
  obtain ⟨h30, h32, h3⟩ := sqrt_three
  have hn := im_sq_add_re_sq w
  set z := ovalHeight (w : ℂ)
  set x := (w : ℂ).im * ovalWidth z
  have hx : x ^ 2 * (steepness + (z ^ 3 / 6 - z / 2)) = -(z ^ 3 / 6 - z / 2) := by
    have he : (z + Real.sqrt 3) / (8 * (steepness + (z ^ 3 / 6 - z / 2))) *
        (steepness + (z ^ 3 / 6 - z / 2)) = (z + Real.sqrt 3) / 8 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by linarith) (by norm_num)]
      ring
    rw [mul_pow, ovalWidth_sq hz, mul_assoc, he]
    simp only [z, ovalHeight]
    linear_combination ((Real.sqrt 3 * (1 + (w : ℂ).re) / 2 + Real.sqrt 3) / 8) * hn +
      (Real.sqrt 3 * (1 + (w : ℂ).re) ^ 3 / 48) * h3
  have hxs : x ^ 2 ≤ 1 / 50 := by nlinarith [sq_nonneg x, pow_nonneg hz.1 3, hz.1, hz.2]
  have hc := coord_ovalPoint w
  have hsmall : ‖ovalPoint w‖ ^ 2 ≤ 1 / 64 := by
    have h := coord_radius (ovalPoint w)
    rw [hc] at h
    simp [axisSq] at h
    rw [eq_div_iff (pow_ne_zero 2 scale_pos.ne')] at h
    nlinarith [hz.1, hz.2, twenty_five_mul_sq_scale_lt, sq_nonneg scale]
  have hy : ovalPoint w 1 = 0 := by simp [ovalPoint]
  have hx0 : coord (ovalPoint w) 0 ^ 2 ≤ 1 := by
    rw [show coord (ovalPoint w) 0 = x by rw [hc]; rfl]
    linarith
  refine ⟨⟨hy, by rw [hc]; simpa using hz, hx0, ?_⟩, hsmall⟩
  rw [level_of_small (by linarith) hy, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, axisSq, Matrix.cons_val_one, ne_eq,
    two_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [nearWeight_of_le (by linarith), dipIntegral_of_sq_le (by nlinarith [hz.1, hz.2]), mul_eq_zero]
  right
  have h1 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have ht : steepness * (x ^ 2 / (1 + x ^ 2)) = -(z ^ 3 / 6 - z / 2) := by
    rw [← mul_div_assoc, div_eq_iff h1]
    linear_combination hx
  linarith

/-- The oval is the image of the circle. -/
theorem exists_ovalPoint_eq {u : Space} (hu : u ∈ lowerOval) : ∃ w : Circle, ovalPoint w = u := by
  obtain ⟨hy, hz, hx1, hl⟩ := hu
  obtain ⟨hD, hD0⟩ := ovalDenom_pos hz
  obtain ⟨h30, h32, h3⟩ := sqrt_three
  set z := coord u 2
  set x := coord u 0
  have hr : axisSq (coord u) = x ^ 2 := by simp [axisSq, coord_apply, hy, x]
  have hs : ‖u‖ ^ 2 ≤ 1 / 16 := by
    have h := coord_radius u
    rw [hr, eq_div_iff (pow_ne_zero 2 scale_pos.ne')] at h
    nlinarith [hz.1, hz.2, twenty_five_mul_sq_scale_lt, sq_nonneg scale]
  rw [level_of_small hs hy, hr, nearWeight_of_le hx1, dipIntegral_of_sq_le (by nlinarith [hz.1, hz.2]),
    mul_eq_zero, or_iff_right scale_pos.ne'] at hl
  have h1 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hx : x ^ 2 * (steepness + (z ^ 3 / 6 - z / 2)) = -(z ^ 3 / 6 - z / 2) := by
    have h' : steepness * x ^ 2 = -(z ^ 3 / 6 - z / 2) * (1 + x ^ 2) := by
      rw [← div_eq_iff h1, mul_div_assoc]
      linarith
    linear_combination h'
  have hX := ovalWidth_pos hz
  set c := 2 * z / Real.sqrt 3 - 1
  set s := x / ovalWidth z
  have hcs : s ^ 2 + c ^ 2 = 1 := by
    have e : x ^ 2 = -(z ^ 3 / 6 - z / 2) / (steepness + (z ^ 3 / 6 - z / 2)) := by
      rw [eq_div_iff hD0.ne']; exact hx
    have hz3 : z + Real.sqrt 3 ≠ 0 := by linarith [hz.1]
    have e2 : s ^ 2 = 4 * z * (Real.sqrt 3 - z) / 3 := by
      have hh : ∀ A B D : ℝ, D ≠ 0 → B ≠ 0 → A / D / (B / (8 * D)) = 8 * A / B := fun A B D h h' => by
        field_simp
      rw [div_pow, ovalWidth_sq hz, e, hh _ _ _ hD0.ne' hz3, div_eq_div_iff hz3 (by norm_num)]
      linear_combination (-4 * z) * h3
    have e3 : 2 * z / Real.sqrt 3 = 2 * z * Real.sqrt 3 / 3 := by
      field_simp
      linear_combination (-z) * h3
    rw [e2, show c = 2 * z * Real.sqrt 3 / 3 - 1 by simp only [c, e3]]
    linear_combination (4 * z ^ 2 / 9) * h3
  refine ⟨⟨⟨c, s⟩, ?_⟩, ?_⟩
  · show (⟨c, s⟩ : ℂ) ∈ Submonoid.unitSphere ℂ
    simp [Submonoid.unitSphere, Complex.norm_eq_sqrt_sq_add_sq]
    linarith
  · have hh : ovalHeight (⟨c, s⟩ : ℂ) = z := by
      simp only [ovalHeight, c]
      field_simp
      ring
    show ovalPoint (⟨c, s⟩ : ℂ) = u
    rw [ovalPoint, hh]
    ext i
    fin_cases i <;> simp [s, x, z, coord_apply, hy] <;>
      field_simp [hX.ne', scale_pos.ne', (show ovalWidth (u 2 / scale) ≠ 0 by
        simpa [z, coord_apply] using hX.ne')]

theorem contDiffAt_ovalPoint (w : Circle) : ContDiffAt ℝ ∞ ovalPoint (w : ℂ) := by
  have hh : ContDiff ℝ ∞ ovalHeight :=
    (contDiff_const.mul (contDiff_const.add Complex.reCLM.contDiff)).div_const 2
  have hz := ovalHeight_mem w
  refine (contDiffAt_piLp' 2 fun i => ?_).const_smul scale
  fin_cases i
  · refine Complex.imCLM.contDiff.contDiffAt.mul (ContDiffAt.sqrt ?_ ?_)
    · refine (hh.add contDiff_const).contDiffAt.div (contDiff_const.mul (contDiff_const.add
        (((hh.pow 3).div_const 6).sub (hh.div_const 2)))).contDiffAt ?_
      exact (mul_pos (by norm_num) (ovalDenom_pos hz).2).ne'
    · exact (div_pos (by linarith [hz.1, sqrt_three.1])
        (by linarith [(ovalDenom_pos hz).2])).ne'
  · exact contDiffAt_const
  · exact hh.contDiffAt

/-- The lower circle. -/
def lowerCircle (w : Circle) : Surface :=
  ⟨ovalPoint w, by
    simp only [Metric.mem_ball, dist_zero_right]
    nlinarith [(ovalPoint_mem w).2, norm_nonneg (ovalPoint w)], (ovalPoint_mem w).1.2.2.2⟩

/-- The upper circle. -/
def upperCircle (w : Circle) : Surface :=
  ⟨swapFlip (ovalPoint w), by
    simp only [Metric.mem_ball, dist_zero_right, norm_swapFlip]
    nlinarith [(ovalPoint_mem w).2, norm_nonneg (ovalPoint w)],
    by rw [level_swapFlip, (ovalPoint_mem w).1.2.2.2, neg_zero]⟩

theorem injective_ovalPoint : Function.Injective fun w : Circle => ovalPoint w := by
  intro w w' h
  have h' := congrArg coord h
  rw [coord_ovalPoint, coord_ovalPoint] at h'
  have h2 := congrArg (fun v : Space => v 2) h'
  have h0 := congrArg (fun v : Space => v 0) h'
  simp only [Matrix.cons_val, Matrix.cons_val_zero] at h2 h0
  rw [h2] at h0
  refine Circle.ext (Complex.ext ?_ (mul_right_cancel₀ (ovalWidth_pos (ovalHeight_mem w')).ne' h0))
  simpa [ovalHeight, sqrt_three.1.ne'] using h2

theorem contMDiff_ovalPoint :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ fun w : Circle => ovalPoint w := fun w =>
  (contDiffAt_ovalPoint w).comp_contMDiffAt (contMDiff_coe_sphere w)

theorem contMDiff_lowerCircle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ lowerCircle :=
  contMDiff_levelSurface exists_structure.choose_spec.2.2.2.2 contMDiff_ovalPoint

theorem contMDiff_upperCircle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ upperCircle :=
  contMDiff_levelSurface exists_structure.choose_spec.2.2.2.2
    (swapFlip.contDiff.comp_contMDiff contMDiff_ovalPoint)

/-- The velocity of the oval. -/
theorem hasDerivAt_ovalPoint (θ : ℝ) :
    ∃ v : Space, HasDerivAt (fun φ : ℝ => ovalPoint (Circle.exp φ)) v θ ∧ v 1 = 0 ∧ v ≠ 0 := by
  have hre : HasDerivAt (fun φ : ℝ => ovalHeight (Circle.exp φ))
      (Real.sqrt 3 * -Real.sin θ / 2) θ := by
    refine ((((Real.hasDerivAt_cos θ).const_add 1).const_mul (Real.sqrt 3)).div_const 2
      ).congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)
    simp [ovalHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hz := ovalHeight_mem (Circle.exp θ)
  have hW : DifferentiableAt ℝ ovalWidth (ovalHeight (Circle.exp θ)) := by
    unfold ovalWidth
    refine DifferentiableAt.sqrt (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_) ?_
    · exact (mul_pos (by norm_num) (ovalDenom_pos hz).2).ne'
    · exact (div_pos (by linarith [hz.1, sqrt_three.1])
        (by linarith [(ovalDenom_pos hz).2])).ne'
  have h0 := (Real.hasDerivAt_sin θ).mul (hW.hasDerivAt.comp θ hre)
  refine ⟨_, HasDerivAt.const_smul scale (Sutured.Test.hasDerivAt_euclidean (w := !₂[
      Real.cos θ * ovalWidth (ovalHeight (Circle.exp θ)) + Real.sin θ *
        (deriv ovalWidth (ovalHeight (Circle.exp θ)) * (Real.sqrt 3 * -Real.sin θ / 2)),
      0, Real.sqrt 3 * -Real.sin θ / 2]) fun i => ?_), by simp, fun h => ?_⟩
  · fin_cases i
    · refine h0.congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    · simpa using hasDerivAt_const θ (0 : ℝ)
    · simpa using hre
  · rw [smul_eq_zero, or_iff_right scale_pos.ne'] at h
    have h2 := congrArg (fun v : Space => v 2) h
    have h1 := congrArg (fun v : Space => v 0) h
    have hsin : Real.sin θ = 0 := by simpa [sqrt_three.1.ne'] using h2
    have hcos : Real.cos θ = 0 := by
      rw [hsin] at h1
      have h1' : Real.cos θ * ovalWidth (ovalHeight (Circle.exp θ)) = 0 := by simpa using h1
      exact (mul_eq_zero.1 h1').resolve_right (ovalWidth_pos hz).ne'
    have := Real.sin_sq_add_cos_sq θ
    simp [hsin, hcos] at this

/-- A curve in space of non-zero speed on the circle is an immersion into the surface. -/
theorem isSmoothEmbedding_of_val {c : Circle → Surface} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hinj : Function.Injective c)
    (hd : ∀ θ, ∃ v : Space, HasDerivAt (fun φ : ℝ => (c (Circle.exp φ) : Space)) v θ ∧ v ≠ 0) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hc hinj fun z => ?_
  obtain ⟨θ, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  refine injective_mfderiv_of_comp_circleExp (hc.mdifferentiableAt (by simp)) fun h0 => ?_
  obtain ⟨v, hv, hv0⟩ := hd θ
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) θ :=
    (hc.comp contMDiff_circleExp).mdifferentiableAt (by simp)
  have h := mfderiv_comp θ ((contMDiff_surface_val (c (Circle.exp θ))).mdifferentiableAt (by simp))
    hg
  have h' := congrArg (fun L => L (1 : ℝ)) h
  rw [show (Subtype.val : Surface → Space) ∘ (c ∘ Circle.exp) =
    fun φ : ℝ => (c (Circle.exp φ) : Space) from rfl, mfderiv_eq_fderiv, h0] at h'
  rw [hv.hasFDerivAt.fderiv] at h'
  refine hv0 ?_
  exact ((one_smul ℝ v).symm.trans h').trans
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (Subtype.val : Surface → Space) (c (Circle.exp θ))).map_zero

theorem isSmoothEmbedding_lowerCircle : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ lowerCircle :=
  isSmoothEmbedding_of_val contMDiff_lowerCircle
    (fun _ _ h => injective_ovalPoint (congrArg Subtype.val h)) fun θ => by
      obtain ⟨v, hv, -, hv0⟩ := hasDerivAt_ovalPoint θ
      exact ⟨v, hv, hv0⟩

theorem isSmoothEmbedding_upperCircle : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ upperCircle :=
  isSmoothEmbedding_of_val contMDiff_upperCircle
    (fun _ _ h => injective_ovalPoint
      (Function.LeftInverse.injective swapFlip_swapFlip (congrArg Subtype.val h))) fun θ => by
      obtain ⟨v, hv, -, hv0⟩ := hasDerivAt_ovalPoint θ
      exact ⟨swapFlip v, swapFlip.hasFDerivAt.comp_hasDerivAt θ hv, fun h => hv0 (by
        rw [← swapFlip_swapFlip v, h, map_zero])⟩

/-- The ascending disc cuts the surface in the lower circle. -/
theorem image_range_lowerCircle :
    inclusion '' range lowerCircle = {q | q ∈ range inclusion ∧ ∃ c : ℝ → ClosedBall 3,
      IsMIntegralCurveOn c field (Iic 0) ∧ c 0 = q ∧ Tendsto c atBot (𝓝 lowerPoint)} := by
  ext q
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨mem_range_self _, (exists_tendsto_lowerPoint_iff (inclusion (lowerCircle w)) (lowerCircle w).2.2).2
      (ovalPoint_mem w).1⟩
  · rintro ⟨⟨z, rfl⟩, hc⟩
    obtain ⟨w, hw⟩ := exists_ovalPoint_eq ((exists_tendsto_lowerPoint_iff (inclusion z) z.2.2).1 hc)
    exact ⟨z, ⟨w, Subtype.ext hw⟩, rfl⟩

/-- The descending disc cuts the surface in the upper circle. -/
theorem image_range_upperCircle :
    inclusion '' range upperCircle = {q | q ∈ range inclusion ∧ ∃ c : ℝ → ClosedBall 3,
      IsMIntegralCurveOn c field (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 upperPoint)} := by
  ext q
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨mem_range_self _, (exists_tendsto_upperPoint_iff (inclusion (upperCircle w)) (upperCircle w).2.2).2 ?_⟩
    show swapFlip (swapFlip (ovalPoint w)) ∈ lowerOval
    rw [swapFlip_swapFlip]
    exact (ovalPoint_mem w).1
  · rintro ⟨⟨z, rfl⟩, hc⟩
    obtain ⟨w, hw⟩ := exists_ovalPoint_eq ((exists_tendsto_upperPoint_iff (inclusion z) z.2.2).1 hc)
    refine ⟨z, ⟨w, Subtype.ext ?_⟩, rfl⟩
    show swapFlip (ovalPoint w) = z.1
    rw [hw]
    exact swapFlip_swapFlip _

/-- The circles meet only at the centre, with parameters `-1`. -/
theorem circles_eq {s t : Circle} (h : lowerCircle s = upperCircle t) :
    (s : ℂ) = -1 ∧ (t : ℂ) = -1 := by
  have h' : ovalPoint s = swapFlip (ovalPoint t) := congrArg Subtype.val h
  have h2 := congrArg (fun v : Space => v 2) h'
  simp [ovalPoint, swapFlip_apply] at h2
  have hs := (ovalHeight_mem s).1
  have ht := (ovalHeight_mem t).1
  have h2' : ovalHeight (s : ℂ) = -ovalHeight (t : ℂ) :=
    mul_left_cancel₀ scale_pos.ne' (by linarith)
  have key : ∀ w : Circle, ovalHeight (w : ℂ) = 0 → (w : ℂ) = -1 := fun w hw => by
    have hre : (w : ℂ).re = -1 := by
      have := (mul_eq_zero.1 ((div_eq_zero_iff.1 hw).resolve_right two_ne_zero)).resolve_left
        sqrt_three.1.ne'
      linarith
    have him : (w : ℂ).im ^ 2 = 0 := by
      have := im_sq_add_re_sq w
      rw [hre] at this
      linarith
    exact Complex.ext (by simp [hre]) (by simpa using pow_eq_zero_iff two_ne_zero |>.1 him)
  exact ⟨key s (by linarith), key t (by linarith)⟩

/-- The velocity in space of a curve of the surface. -/
theorem hasDerivAt_val_velocity {c : Circle → Surface} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (θ : ℝ) : HasDerivAt (fun φ : ℝ => (c (Circle.exp φ) : Space))
      (fderiv ℝ (fun z => ((chartAt ℂ (c (Circle.exp θ))).symm z).1)
        (chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ)))
        (HeegaardFloer.velocity c (Circle.exp θ))) θ := by
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) :=
    (hc.of_le (by simp)).comp contMDiff_circleExp
  have hv := HeegaardFloer.CurveFamily.hasDerivAt_velocity hc1 θ
  set x := c (Circle.exp θ)
  have hs : DifferentiableAt ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) := by
    have h := ((contMDiff_surface_val x).mdifferentiableAt (by simp))
    rw [mdifferentiableAt_iff] at h
    have h2 := h.2
    simp only [mfld_simps, differentiableWithinAt_univ] at h2
    exact h2
  refine (hs.hasFDerivAt.comp_hasDerivAt θ hv).congr_of_eventuallyEq ?_
  filter_upwards [hc1.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with φ hφ
  show (c (Circle.exp φ) : Space) = _
  rw [Function.comp_apply, (chartAt ℂ x).left_inv hφ]

/-- The circles cross transversally. -/
theorem transverse_circles {s t : Circle} (h : lowerCircle s = upperCircle t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity lowerCircle s) *
      HeegaardFloer.velocity upperCircle t).im ≠ 0 := by
  obtain ⟨hs, ht⟩ := circles_eq h
  have hπ : (Circle.exp Real.pi : ℂ) = -1 := by simp [Circle.coe_exp]
  obtain rfl : s = Circle.exp Real.pi := Circle.ext (hs.trans hπ.symm)
  obtain rfl : t = Circle.exp Real.pi := Circle.ext (ht.trans hπ.symm)
  have e1 := hasDerivAt_val_velocity contMDiff_lowerCircle Real.pi
  have e2 := hasDerivAt_val_velocity contMDiff_upperCircle Real.pi
  rw [← h] at e2
  obtain ⟨v, hv, hv1, hv0⟩ := hasDerivAt_ovalPoint Real.pi
  set D := fderiv ℝ (fun z => ((chartAt ℂ (lowerCircle (Circle.exp Real.pi))).symm z).1)
    (chartAt ℂ (lowerCircle (Circle.exp Real.pi)) (lowerCircle (Circle.exp Real.pi)))
  set a := HeegaardFloer.velocity lowerCircle (Circle.exp Real.pi)
  set b := HeegaardFloer.velocity upperCircle (Circle.exp Real.pi)
  have ha : D a = v := e1.unique hv
  have hb : D b = swapFlip v := e2.unique (swapFlip.hasFDerivAt.comp_hasDerivAt Real.pi hv)
  have hv2 : v 2 = 0 := by
    refine ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      Real.pi hv).unique ((hasDerivAt_const_mul_neg_sin).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun φ => by
      simp [ovalPoint, ovalHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hv0' : v 0 ≠ 0 := fun h0 => hv0 (by ext i; fin_cases i <;> simp [h0, hv1, hv2])
  intro him
  have ha0 : a ≠ 0 := fun h0 => hv0 (by rw [← ha, h0, map_zero])
  have hn : (0 : ℝ) < Complex.normSq a := Complex.normSq_pos.2 ha0
  have hba : b = (((starRingEnd ℂ) a * b).re / Complex.normSq a) • a := by
    rw [Complex.real_smul, Complex.ofReal_div,
      show (((starRingEnd ℂ) a * b).re : ℂ) = (starRingEnd ℂ) a * b from
        Complex.ext (by simp) (by rw [Complex.ofReal_im, him]),
      Complex.normSq_eq_conj_mul_self]
    have : (starRingEnd ℂ) a ≠ 0 := by simpa using ha0
    field_simp
  have h1 : swapFlip v = (((starRingEnd ℂ) a * b).re / Complex.normSq a) • v := by
    rw [← hb, ← ha, ← map_smul, ← hba]
  have h2 := congrArg (fun w : Space => w 1) h1
  simp [swapFlip_apply, hv1] at h2
  exact hv0' h2
where
  hasDerivAt_const_mul_neg_sin :
      HasDerivAt (fun φ : ℝ => scale * (Real.sqrt 3 * (1 + Real.cos φ) / 2)) 0 Real.pi := by
    refine (((((Real.hasDerivAt_cos Real.pi).const_add 1).const_mul (Real.sqrt 3)).div_const
      2).const_mul scale).congr_deriv ?_
    simp

end Sutured.Stabilised
