import Canon.Other.Proofs.Lemmas.Skein.Encircling.ChartPiece
import Canon.Other.Proofs.Lemmas.Skein.Encircling.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Encircling.LoopPath

/-!
# A chart at the crossing of a round loop with a lifted strand

The loop lies in the plane of the first and third axes and the strand has been lifted to just below
it. In polar coordinates of that plane, with the angle squashed and the radius sheared, the loop is
the upper strand of the model crossing and the lifted strand the lower one, and the vertical vector
becomes the radial one.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- The point with polar coordinates `ρ` and `t` of the plane of the first and third axes, with
the angle taken clockwise. -/
def polarPt (ρ t : ℝ) : ℝ × ℝ := (ρ * cos t, -(ρ * sin t))

lemma polarPt_add_two_pi (ρ t : ℝ) : polarPt ρ (t + 2 * π) = polarPt ρ t := by
  simp [polarPt]

lemma circlePt_eq (r t : ℝ) : circlePt r t = graphPt (polarPt r t) 0 := rfl

lemma polarPt_inj {ρ ρ' t t' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : polarPt ρ t = polarPt ρ' t') : ρ = ρ' ∧ cos t = cos t' ∧ sin t = sin t' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [polarPt] at h1 h2
  have h2' : ρ * sin t = ρ' * sin t' := neg_inj.1 h2
  have e : ρ = ρ' := by
    refine (pow_left_inj₀ hρ.le hρ'.le two_ne_zero).1 ?_
    linear_combination (ρ * cos t + ρ' * cos t') * h1 + (ρ * sin t + ρ' * sin t') * h2' -
      ρ ^ 2 * sin_sq_add_cos_sq t + ρ' ^ 2 * sin_sq_add_cos_sq t'
  subst e
  exact ⟨rfl, mul_left_cancel₀ hρ.ne' h1, mul_left_cancel₀ hρ.ne' h2'⟩

/-- The angle of the chart at the crossing. -/
def chartAngle (a : ℝ) : ℝ := 4 * π * loopWidth * Torus.squash a

/-- The distance from the axis of the loop in the chart at the crossing. -/
def chartRadius (p : Space) : ℝ := 3 / 4 + crossingHeight (p 2 - bend (p 0 ^ 2))

/-- The chart at the crossing of the loop with the lifted strand. -/
def loopChart (p : Space) : Space :=
  graphPt (polarPt (chartRadius p) (chartAngle (p 0))) (loopWidth * p 1)

lemma abs_chartAngle_lt (a : ℝ) : |chartAngle a| < π / 2 := by
  have h := Torus.squash_abs_lt a
  rw [chartAngle, abs_mul, abs_of_pos (by have := loopWidth_pos; positivity), loopWidth]
  nlinarith [pi_pos, abs_nonneg (Torus.squash a)]

lemma chartRadius_mem (p : Space) : chartRadius p ∈ Ioo (11 / 20 : ℝ) (19 / 20) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_crossingHeight_lt (p 2 - bend (p 0 ^ 2)))
  rw [chartRadius]
  constructor <;> linarith

lemma chartRadius_pos (p : Space) : 0 < chartRadius p := by linarith [(chartRadius_mem p).1]

lemma contDiff_chartRadius : ContDiff ℝ ∞ chartRadius :=
  contDiff_const.add (contDiff_crossingHeight.comp
    ((by fun_prop : ContDiff ℝ ∞ fun p : Space => p 2).sub
      (contDiff_bend.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space => p 0 ^ 2))))

lemma contDiff_loopChart : ContDiff ℝ ∞ loopChart := by
  have hθ : ContDiff ℝ ∞ fun p : Space => chartAngle (p 0) :=
    contDiff_const.mul (Torus.contDiff_squash.comp (by fun_prop))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_chartRadius.mul hθ.cos, contDiff_const.mul (by fun_prop),
    (contDiff_chartRadius.mul hθ.sin).neg]

lemma injective_loopChart : Injective loopChart := fun p q h => by
  have h1 : loopWidth * p 1 = loopWidth * q 1 := congrArg (fun p : Space => p 1) h
  obtain ⟨hr, -, hs⟩ := polarPt_inj (chartRadius_pos p) (chartRadius_pos q)
    (Prod.ext (congrArg (fun p : Space => p 0) h) (congrArg (fun p : Space => p 2) h))
  have hmem : ∀ a, chartAngle a ∈ Icc (-(π / 2)) (π / 2) := fun a =>
    abs_le.1 (abs_chartAngle_lt a).le
  have h0 : p 0 = q 0 := Torus.squash_injective
    (mul_left_cancel₀ (by have := loopWidth_pos; positivity) (injOn_sin (hmem _) (hmem _) hs))
  have h2 := crossingHeight_injective (add_left_cancel hr)
  ext i
  fin_cases i
  exacts [h0, mul_left_cancel₀ loopWidth_pos.ne' h1, by simpa [h0] using h2]

lemma image_loopChart_subset : loopChart '' modelBox ⊆ modelBox := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r1, r2⟩ := chartRadius_mem p
  have key : ∀ c : ℝ, |c| ≤ 1 → |chartRadius p * c| < 1 := fun c hc => by
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [abs_nonneg c]
  refine graphPt_mem_modelBox.2 ⟨key _ (abs_cos_le_one _), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos loopWidth_pos, loopWidth]
    linarith [hp 1]
  · show |-(_ * _)| < 1
    rw [abs_neg]
    exact key _ (abs_sin_le_one _)

/-- The radial speed of the chart along a line. -/
lemma hasDerivAt_chartRadius_line (p v : Space) :
    HasDerivAt (fun s : ℝ => chartRadius (p + s • v))
      (deriv Torus.squash (15 * (p 2 - bend (p 0 ^ 2))) *
        (v 2 - deriv bend (p 0 ^ 2) * (2 * p 0 * v 0))) 0 := by
  have hc : ∀ i, HasDerivAt (fun s : ℝ => (p + s • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hb := (contDiff_bend.differentiable (by simp) (p 0 ^ 2)).hasDerivAt.comp_of_eq (0 : ℝ)
    ((hc 0).fun_pow 2) (by simp)
  have h := ((hasDerivAt_crossingHeight (p 2 - bend (p 0 ^ 2))).comp_of_eq (0 : ℝ)
    ((hc 2).sub hb) (by simp)).const_add (3 / 4 : ℝ)
  exact h.congr_deriv (by simp)

/-- The derivative of the chart along a line. -/
lemma fderiv_loopChart (p v : Space) {a b : ℝ}
    (ha : HasDerivAt (fun s : ℝ => chartRadius (p + s • v)) a 0)
    (hb : b = 4 * π * loopWidth * (deriv Torus.squash (p 0) * v 0)) :
    fderiv ℝ loopChart p v = graphPt (a * cos (chartAngle (p 0)) -
      chartRadius p * (sin (chartAngle (p 0)) * b),
      -(a * sin (chartAngle (p 0)) + chartRadius p * (cos (chartAngle (p 0)) * b)))
      (loopWidth * v 1) := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd := (contDiff_loopChart.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have hc : ∀ i, HasDerivAt (fun s : ℝ => (p + s • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hθ : HasDerivAt (fun s : ℝ => chartAngle ((p + s • v) 0)) b 0 :=
    (((Torus.contDiff_squash.differentiable (by simp) (p 0)).hasDerivAt.comp_of_eq (0 : ℝ) (hc 0)
      (by simp)).const_mul (4 * π * loopWidth)).congr_deriv hb.symm
  refine hd.unique (LineKink.hasDerivAt_of_coords fun j => ?_)
  fin_cases j
  · exact (ha.mul hθ.cos).congr_deriv (by simp; ring)
  · exact ((hc 1).const_mul loopWidth).congr_deriv (by simp)
  · exact (ha.mul hθ.sin).neg.congr_deriv (by simp)

/-- On the planes of the models the vertical vector becomes the radial one. -/
lemma fderiv_loopChart_vertical {p : Space} (hp : |p 2 - bend (p 0 ^ 2)| < 1 / 15) :
    fderiv ℝ loopChart p vertical = graphPt (polarPt 1 (chartAngle (p 0))) 0 := by
  rw [fderiv_loopChart p vertical (hasDerivAt_chartRadius_line p vertical) rfl,
    Torus.deriv_squash_eq_one (x := 15 * (p 2 - bend (p 0 ^ 2)))
      (by rw [abs_mul]; norm_num; linarith)]
  simp [vertical, polarPt]

lemma isPositiveEmbedding_loopChart : IsPositiveEmbedding (standardOrientation 3) loopChart := by
  refine isPositiveEmbedding_of_isOrientationPreserving contDiff_loopChart.contMDiff
    injective_loopChart fun p => (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hf := fun v => fderiv_loopChart p v (hasDerivAt_chartRadius_line p v) rfl
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, hf, b]
  have h := mul_pos (mul_pos (mul_pos loopWidth_pos (chartRadius_pos p))
    (mul_pos (mul_pos (mul_pos four_pos pi_pos) loopWidth_pos) (Torus.deriv_squash_pos (p 0))))
    (Torus.deriv_squash_pos (15 * (p 2 - bend (p 0 ^ 2))))
  linear_combination h - (loopWidth * chartRadius p * (4 * π * loopWidth *
    deriv Torus.squash (p 0)) * deriv Torus.squash (15 * (p 2 - bend (p 0 ^ 2)))) *
    (sin_sq_add_cos_sq (chartAngle (p 0)))

/-- A framed point of a model in the chart, by its polar coordinates. -/
lemma chart_apply {p : Space} {h : ℝ} (hp : p ∈ modelBox) (hh : p 2 - bend (p 0 ^ 2) = h)
    (h15 : |h| < 1 / 15) :
    (loopChart p, fderiv ℝ loopChart p vertical) =
      (graphPt (polarPt (3 / 4 + h) (4 * π * loopWidth * p 0)) (loopWidth * p 1),
        graphPt (polarPt 1 (4 * π * loopWidth * p 0)) 0) := by
  rw [fderiv_loopChart_vertical (hh ▸ h15), loopChart, chartRadius, hh,
    crossingHeight_eq_self h15.le, chartAngle, Torus.squash_eq_self (hp 0).le]

/-- Points near the crossing lie in the image of the cube. -/
lemma mem_loopBox {r t y : ℝ} (hr : |r - 3 / 4| ≤ 1 / 15) (ht : |t| < 4 * π * loopWidth)
    (hy : |y| < loopWidth) : graphPt (polarPt r t) y ∈ loopChart '' modelBox := by
  have hπ : (0 : ℝ) < 4 * π * loopWidth := by have := loopWidth_pos; positivity
  have ha : |t / (4 * π * loopWidth)| < 1 := by rwa [abs_div, abs_of_pos hπ, div_lt_one hπ]
  have hw : |y / loopWidth| < 1 := by
    rwa [abs_div, abs_of_pos loopWidth_pos, div_lt_one loopWidth_pos]
  refine ⟨!₂[t / (4 * π * loopWidth), y / loopWidth,
    r - 3 / 4 + bend ((t / (4 * π * loopWidth)) ^ 2)], fun i => ?_, ?_⟩
  · fin_cases i
    · exact ha
    · exact hw
    · show |_ + _| < 1
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_of_nonneg (bend_nonneg _)]
      linarith [bend_le ((t / (4 * π * loopWidth)) ^ 2)]
  · simp [loopChart, chartRadius, chartAngle, crossingHeight_eq_self hr,
      Torus.squash_eq_self ha.le, mul_div_cancel₀ _ hπ.ne', mul_div_cancel₀ _ loopWidth_pos.ne']

/-- A point of the image of the cube has a small angle and a small height. -/
lemma exists_of_mem_loopBox {p : Space} (hp : p ∈ loopChart '' modelBox) :
    ∃ r t y, 0 < r ∧ |t| < 4 * π * loopWidth ∧ |y| < loopWidth ∧ p = graphPt (polarPt r t) y := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨_, _, _, chartRadius_pos q, ?_, ?_, rfl⟩
  · rw [chartAngle, Torus.squash_eq_self (hq 0).le, abs_mul,
      abs_of_pos (by have := loopWidth_pos; positivity)]
    exact mul_lt_of_lt_one_right (by have := loopWidth_pos; positivity) (hq 0)
  · rw [abs_mul, abs_of_pos loopWidth_pos]
    exact mul_lt_of_lt_one_right loopWidth_pos (hq 1)

end Canon.Skein.Encircling
