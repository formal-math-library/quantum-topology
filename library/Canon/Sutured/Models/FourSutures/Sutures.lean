/-
The solid torus with four longitudinal sutures.
-/
import Canon.Sutured.Models.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The solid torus with four longitudinal sutures

The boundary of the solid torus `S¹ × D²` carries four sutures, the longitudes over `(±1, 0)` and
`(0, ±1)`.  Between them `R₊` is made of the two annuli over the first and the third quadrant and
`R₋` of the two over the others, so that `2 w₀ w₁` is at least `1/√2` on `R₊` and at most `-1/√2` on
`R₋`.

## Main definitions

* `Sutured.FourSutures.sutures`: the sutured structure on the solid torus.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (immersion ambientMap derivEquiv scale scale_pos scale_sq orientation
  contMDiff_discVal hasDerivAt_coords derivEquiv_velocity isPositiveFrame_of_det_pos
  isOutwardPointing_iff re_sq_add_im_sq strictMono_height height_one height_neg_one)

attribute [local instance] finrank_real_complex_fact'

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### The arcs of the circle -/

/-- The first coordinate of the point of the circle under the suture `i`. -/
def footX (i : Fin 4) : ℝ := ![1, 0, -1, 0] i

/-- The second coordinate of the point of the circle under the suture `i`. -/
def footY (i : Fin 4) : ℝ := ![0, 1, 0, -1] i

/-- The direction of the suture `i`. -/
def sense (i : Fin 4) : ℝ := footX i ^ 2 - footY i ^ 2

theorem foot_sq (i : Fin 4) : footX i ^ 2 + footY i ^ 2 = 1 := by
  fin_cases i <;> simp [footX, footY]

theorem footX_mul_footY (i : Fin 4) : footX i * footY i = 0 := by
  fin_cases i <;> simp [footX, footY]

theorem sense_sq (i : Fin 4) : sense i ^ 2 = 1 := by
  fin_cases i <;> simp [sense, footX, footY]

/-- The circle parameter of a suture, reversed over `(0, ±1)`. -/
def turn (i : Fin 4) (z : Circle) : Circle := if i = 0 ∨ i = 2 then z else z⁻¹

theorem turn_turn (i : Fin 4) (z : Circle) : turn i (turn i z) = z := by
  unfold turn; split_ifs <;> simp

theorem coe_turn (i : Fin 4) (z : Circle) :
    ((turn i z : Circle) : ℂ).re = (z : ℂ).re ∧
      ((turn i z : Circle) : ℂ).im = sense i * (z : ℂ).im := by
  fin_cases i <;> simp [turn, sense, footX, footY]

/-- Half of the angle whose tangent is `t`. -/
def halfAngle (t : ℝ) : ℝ := Real.arctan t / 2

theorem hasDerivAt_halfAngle (t : ℝ) : HasDerivAt halfAngle (scale t ^ 2 / 2) t := by
  refine ((Real.hasDerivAt_arctan t).div_const 2).congr_deriv ?_
  have h := scale_sq t
  have : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem cos_sq_sub_sin_sq_halfAngle (t : ℝ) :
    Real.cos (halfAngle t) ^ 2 - Real.sin (halfAngle t) ^ 2 = scale t := by
  rw [← Real.cos_two_mul', halfAngle, mul_div_cancel₀ _ two_ne_zero, Real.cos_arctan, scale,
    one_div]

theorem sin_mul_cos_halfAngle (t : ℝ) :
    2 * (Real.cos (halfAngle t) * Real.sin (halfAngle t)) = t * scale t := by
  rw [mul_comm (Real.cos _), ← mul_assoc, ← Real.sin_two_mul, halfAngle,
    mul_div_cancel₀ _ two_ne_zero, Real.sin_arctan, scale, div_eq_mul_inv]

theorem cos_halfAngle_pos (t : ℝ) : 0 < Real.cos (halfAngle t) := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  exact Real.cos_pos_of_mem_Ioo ⟨by unfold halfAngle; linarith [Real.pi_pos],
    by unfold halfAngle; linarith [Real.pi_pos]⟩

/-- The point of the circle at the parameter `t` of the band `i`.  Each arc runs from `R₋` at
negative `t` to `R₊` at positive `t`, as a collar of a suture must; since the quadrants alternate,
the arcs over `(±1, 0)` run counterclockwise and those over `(0, ±1)` clockwise. -/
def armPoint (i : Fin 4) (t : ℝ) : E2 :=
  !₂[footX i * Real.cos (halfAngle t) + footY i * Real.sin (halfAngle t),
    footY i * Real.cos (halfAngle t) + footX i * Real.sin (halfAngle t)]

theorem norm_armPoint (i : Fin 4) (t : ℝ) : ‖armPoint i t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [armPoint, Fin.sum_univ_two]
  linear_combination (foot_sq i) +
    (footX i ^ 2 + footY i ^ 2) * (Real.cos_sq_add_sin_sq (halfAngle t)) +
    4 * Real.cos (halfAngle t) * Real.sin (halfAngle t) * footX_mul_footY i

/-- The function of the disc that is large on `R₊` and small on `R₋`. -/
def saddle (w : E2) : ℝ := 2 * (w 0 * w 1)

theorem saddle_armPoint (i : Fin 4) (t : ℝ) : saddle (armPoint i t) = t * scale t := by
  rw [← sin_mul_cos_halfAngle]
  simp [saddle, armPoint]
  linear_combination (Real.cos (halfAngle t) * Real.sin (halfAngle t)) * foot_sq i +
    (Real.cos (halfAngle t) ^ 2 + Real.sin (halfAngle t) ^ 2) * footX_mul_footY i

theorem sense_mul_armPoint (i : Fin 4) (t : ℝ) :
    sense i * (armPoint i t 0 ^ 2 - armPoint i t 1 ^ 2) = scale t := by
  have h : (footX i ^ 2 - footY i ^ 2) ^ 2 = 1 := sense_sq i
  rw [← cos_sq_sub_sin_sq_halfAngle]
  simp [armPoint, sense]
  linear_combination (Real.cos (halfAngle t) ^ 2 - Real.sin (halfAngle t) ^ 2) * h

theorem contDiff_armPoint (i : Fin 4) : ContDiff ℝ ∞ (armPoint i) := by
  have h : ContDiff ℝ ∞ halfAngle := Real.contDiff_arctan.div_const 2
  have hc := Real.contDiff_cos.comp h
  have hs := Real.contDiff_sin.comp h
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_const.mul hc).add (contDiff_const.mul hs)
  · exact (contDiff_const.mul hc).add (contDiff_const.mul hs)

/-- The parametrisation of a band. -/
def band (i : Fin 4) (q : Circle × ℝ) : SolidTorus :=
  SolidTorus.mk (turn i q.1) (ClosedBall.mk (armPoint i q.2) (norm_armPoint i q.2).le)

theorem disc_band (i : Fin 4) (q : Circle × ℝ) :
    (SolidTorus.disc (band i q)).val = armPoint i q.2 := rfl

theorem contMDiff_band (i : Fin 4) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (band i) := by
  refine SolidTorus.contMDiff_mk ?_ ?_
  · by_cases h : i = 0 ∨ i = 2
    · simpa [turn, h] using contMDiff_fst
    · simp only [turn, h, if_false]
      exact (contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst
  · exact ClosedBall.contMDiff_mk ((contDiff_armPoint i).comp_contMDiff contMDiff_snd)
      fun q => (norm_armPoint i q.2).le

/-- The coordinate along the foot of the band is large on it. -/
theorem half_lt_sq (i : Fin 4) (t : ℝ) :
    0 < footX i * armPoint i t 0 + footY i * armPoint i t 1 ∧
      1 / 2 < (footX i * armPoint i t 0 + footY i * armPoint i t 1) ^ 2 := by
  have e : footX i * armPoint i t 0 + footY i * armPoint i t 1 = Real.cos (halfAngle t) := by
    simp [armPoint]
    linear_combination Real.cos (halfAngle t) * foot_sq i +
      2 * Real.sin (halfAngle t) * footX_mul_footY i
  rw [e]
  refine ⟨cos_halfAngle_pos t, ?_⟩
  have h1 := cos_sq_sub_sin_sq_halfAngle t
  have h2 := Real.cos_sq_add_sin_sq (halfAngle t)
  linarith [scale_pos t]

theorem isEmbedding_band (i : Fin 4) : Topology.IsEmbedding (band i) := by
  let D : Set SolidTorus :=
    {p | (SolidTorus.disc p).val 0 ^ 2 - (SolidTorus.disc p).val 1 ^ 2 ≠ 0}
  have hs : sense i ≠ 0 := fun h => by simpa [h] using sense_sq i
  have hmem : ∀ q, band i q ∈ D := fun q h => by
    have := sense_mul_armPoint i q.2
    rw [← disc_band i q, h, mul_zero] at this
    exact (scale_pos q.2).ne this
  let g : D → Circle × ℝ := fun p => (turn i (SolidTorus.angle p.1),
    sense i * (saddle (SolidTorus.disc p.1).val /
      ((SolidTorus.disc p.1).val 0 ^ 2 - (SolidTorus.disc p.1).val 1 ^ 2)))
  have hg : Continuous g := by
    have hc : ∀ j, Continuous fun p : D => (SolidTorus.disc p.1).val j := fun j =>
      (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous.comp
        (contMDiff_discVal.continuous.comp continuous_subtype_val)
    refine Continuous.prodMk ?_ (continuous_const.mul ((continuous_const.mul
      ((hc 0).mul (hc 1))).div (((hc 0).pow 2).sub ((hc 1).pow 2)) fun p => p.2))
    have hA := SolidTorus.contMDiff_angle.continuous.comp (continuous_subtype_val (p := (· ∈ D)))
    by_cases h : i = 0 ∨ i = 2
    · simp only [turn, h, if_true]; exact hA
    · simp only [turn, h, if_false]; exact hA.inv
  have hcr : Continuous (Set.codRestrict (band i) D hmem) :=
    (contMDiff_band i).continuous.subtype_mk _
  refine Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp hcr hg ?_)
  convert Topology.IsEmbedding.id (X := Circle × ℝ) using 1
  funext q
  refine Prod.ext (turn_turn i q.1) ?_
  show sense i * (saddle (armPoint i q.2) / (armPoint i q.2 0 ^ 2 - armPoint i q.2 1 ^ 2)) = q.2
  have e := sense_mul_armPoint i q.2
  have hd : armPoint i q.2 0 ^ 2 - armPoint i q.2 1 ^ 2 = sense i * scale q.2 := by
    rw [← e]
    linear_combination (-(armPoint i q.2 0 ^ 2 - armPoint i q.2 1 ^ 2)) * sense_sq i
  rw [saddle_armPoint, hd]
  have := (scale_pos q.2).ne'
  field_simp

/-! ### The sutured structure -/

/-- The part of the boundary where the function `saddle` is at least `1/√2` (`σ = 1`) or at most
`-1/√2` (`σ = -1`). -/
def strip (σ : ℝ) : Set SolidTorus :=
  {p | ‖(SolidTorus.disc p).val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ σ * saddle (SolidTorus.disc p).val}

theorem continuous_saddle : Continuous saddle := by
  have hc : ∀ j, Continuous fun w : E2 => w j := fun j =>
    (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous
  exact continuous_const.mul ((hc 0).mul (hc 1))

theorem isClosed_strip (σ : ℝ) : IsClosed (strip σ) :=
  (isClosed_eq contMDiff_discVal.continuous.norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul
      (continuous_saddle.comp contMDiff_discVal.continuous)))

theorem band_mem_strip_one (i : Fin 4) (q : Circle × ℝ) : band i q ∈ strip 1 ↔ 1 ≤ q.2 := by
  have : band i q ∈ strip 1 ↔ (Real.sqrt 2)⁻¹ ≤ q.2 * scale q.2 := by
    simp [strip, disc_band, norm_armPoint, saddle_armPoint]
  rw [this, ← height_one]
  exact strictMono_height.le_iff_le

theorem band_mem_strip_neg (i : Fin 4) (q : Circle × ℝ) :
    band i q ∈ strip (-1) ↔ q.2 ≤ -1 := by
  have : band i q ∈ strip (-1) ↔ q.2 * scale q.2 ≤ -(Real.sqrt 2)⁻¹ := by
    simp [strip, disc_band, norm_armPoint, saddle_armPoint, le_neg]
  rw [this, ← height_neg_one]
  exact strictMono_height.le_iff_le

/-- A boundary point between the strips lies on a band. -/
theorem exists_band_eq {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1)
    (h : |saddle (SolidTorus.disc p).val| ≤ (Real.sqrt 2)⁻¹) :
    ∃ i q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ band i q = p := by
  set w := (SolidTorus.disc p).val with hw
  have hs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
    simpa [Fin.sum_univ_two] using hp
  have h2 : saddle w ^ 2 ≤ 1 / 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- the band whose foot is nearest
  obtain ⟨i, hi, hi2⟩ : ∃ i, 0 < footX i * w 0 + footY i * w 1 ∧
      (footY i * w 0 + footX i * w 1) ^ 2 < 1 / 2 := by
    have h3 : (w 0 ^ 2 - w 1 ^ 2) ^ 2 ≠ 0 := fun h0 => by
      unfold saddle at h2
      nlinarith
    have h4 : w 0 ^ 2 ≠ w 1 ^ 2 := fun e => h3 (by rw [e]; ring)
    rcases h4.lt_or_gt with e | e
    · have h0 : w 1 ≠ 0 := fun h0 => by rw [h0] at e; nlinarith [sq_nonneg (w 0)]
      rcases h0.lt_or_gt with e' | e'
      · exact ⟨3, by simp [footX, footY, e'], by simp [footX, footY]; linarith⟩
      · exact ⟨1, by simp [footX, footY, e'], by simp [footX, footY]; linarith⟩
    · have h0 : w 0 ≠ 0 := fun h0 => by rw [h0] at e; nlinarith [sq_nonneg (w 1)]
      rcases h0.lt_or_gt with e' | e'
      · exact ⟨2, by simp [footX, footY, e'], by simp [footX, footY]; linarith⟩
      · exact ⟨0, by simp [footX, footY, e'], by simp [footX, footY]; linarith⟩
  set x := footX i * w 0 + footY i * w 1 with hx
  set y := footY i * w 0 + footX i * w 1 with hy
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    rw [hx, hy]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * foot_sq i + hs + 4 * w 0 * w 1 * footX_mul_footY i
  have hy1 : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  have hcos : Real.cos (Real.arcsin y) = x := by
    rw [Real.cos_arcsin, show 1 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq hi.le]
  have hbd : Real.arcsin y ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    have hc : Real.cos (Real.pi / 4) < Real.cos |Real.arcsin y| := by
      rw [Real.cos_abs, hcos, Real.cos_pi_div_four]
      refine lt_of_pow_lt_pow_left₀ 2 hi.le ?_
      rw [div_pow, Real.sq_sqrt zero_le_two]
      linarith
    have h5 : |Real.arcsin y| < Real.pi / 4 := by
      by_contra h6
      refine absurd hc (not_lt.2
        (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (not_lt.1 h6)))
      exact (abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩).trans
        (by linarith [Real.pi_pos])
    exact abs_lt.1 h5
  set t := Real.tan (2 * Real.arcsin y) with ht
  have hhalf : halfAngle t = Real.arcsin y := by
    rw [halfAngle, ht, Real.arctan_tan (by linarith [hbd.1]) (by linarith [hbd.2])]
    ring
  have harm : armPoint i t = w := by
    ext j
    fin_cases j
    · show footX i * Real.cos (halfAngle t) + footY i * Real.sin (halfAngle t) = w 0
      rw [hhalf, hcos, Real.sin_arcsin hy1.1 hy1.2, hx, hy]
      linear_combination w 0 * foot_sq i + 2 * w 1 * footX_mul_footY i
    · show footY i * Real.cos (halfAngle t) + footX i * Real.sin (halfAngle t) = w 1
      rw [hhalf, hcos, Real.sin_arcsin hy1.1 hy1.2, hx, hy]
      linear_combination w 1 * foot_sq i + 2 * w 0 * footX_mul_footY i
  refine ⟨i, (turn i (SolidTorus.angle p), t), ?_,
    SolidTorus.ext (turn_turn i _) (ClosedBall.ext harm)⟩
  rw [← harm, saddle_armPoint, abs_le, ← height_one, ← neg_one_mul] at h
  have h7 : (-1 : ℝ) * (1 * scale 1) = (-1) * scale (-1) := by
    rw [height_one, height_neg_one, neg_one_mul]
  rw [h7] at h
  exact ⟨strictMono_height.le_iff_le.1 h.1, strictMono_height.le_iff_le.1 h.2⟩

/-- The point of a band in `ℝ³`. -/
theorem immersion_band (i : Fin 4) (q : Circle × ℝ) :
    immersion (band i q) = !₂[(2 + armPoint i q.2 0) * (q.1 : ℂ).re,
      (2 + armPoint i q.2 0) * (sense i * (q.1 : ℂ).im), armPoint i q.2 1] := by
  show ambientMap (((turn i q.1 : Circle) : ℂ), armPoint i q.2) = _
  rw [ambientMap, (coe_turn i q.1).1, (coe_turn i q.1).2]

/-- The velocity of the arc. -/
theorem hasDerivAt_armPoint (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => armPoint i s 0) (-(scale t ^ 2 / 2 * (sense i * armPoint i t 1))) t ∧
      HasDerivAt (fun s => armPoint i s 1) (scale t ^ 2 / 2 * (sense i * armPoint i t 0)) t := by
  have h := hasDerivAt_halfAngle t
  have h1 : footX i ^ 3 = footX i := by fin_cases i <;> norm_num [footX]
  have h2 : footY i ^ 3 = footY i := by fin_cases i <;> norm_num [footY]
  have h3 := footX_mul_footY i
  constructor
  · refine ((h.cos.const_mul (footX i)).add (h.sin.const_mul (footY i))).congr_deriv ?_
    simp [armPoint, sense]
    linear_combination (scale t ^ 2 / 2) * (Real.sin (halfAngle t) * h1 -
      Real.cos (halfAngle t) * h2 +
        (footX i * Real.cos (halfAngle t) - footY i * Real.sin (halfAngle t)) * h3)
  · refine ((h.cos.const_mul (footY i)).add (h.sin.const_mul (footX i))).congr_deriv ?_
    simp [armPoint, sense]
    linear_combination (scale t ^ 2 / 2) * (-Real.cos (halfAngle t) * h1 +
      Real.sin (halfAngle t) * h2 +
        (footY i * Real.cos (halfAngle t) - footX i * Real.sin (halfAngle t)) * h3)

/-- The velocity of a band across it, in `ℝ³`. -/
theorem derivEquiv_band_vertical (i : Fin 4) (z : Circle) (t : ℝ) :
    derivEquiv (band i (z, t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)) =
      (scale t ^ 2 / 2) • !₂[-(sense i * armPoint i t 1 * (z : ℂ).re),
        -(armPoint i t 1 * (z : ℂ).im), sense i * armPoint i t 0] := by
  refine derivEquiv_velocity (c := fun s => band i (z, s))
    (((contMDiff_band i).comp (contMDiff_const.prodMk contMDiff_id)) t |>.mdifferentiableAt
      (by simp)) (hasDerivAt_coords fun j => ?_)
  obtain ⟨h0, h1⟩ := hasDerivAt_armPoint i t
  simp only [Function.comp_apply, immersion_band]
  fin_cases j
  · refine ((h0.const_add 2).mul_const (z : ℂ).re).congr_deriv ?_
    simp
    ring
  · refine ((h0.const_add 2).mul_const (sense i * (z : ℂ).im)).congr_deriv ?_
    simp
    linear_combination (scale t ^ 2 / 2 * armPoint i t 1 * (z : ℂ).im) * sense_sq i
  · refine h1.congr_deriv ?_
    simp

/-- The velocity of a band along it, in `ℝ³`. -/
theorem derivEquiv_band_horizontal (i : Fin 4) (z : Circle) (t : ℝ) :
    derivEquiv (band i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      (2 + armPoint i t 0) • !₂[-(z : ℂ).im, sense i * (z : ℂ).re, 0] := by
  have key := derivEquiv_velocity (c := fun s => band i (z * Circle.exp s, t)) (s₀ := 0)
    (w := (2 + armPoint i t 0) • !₂[-(z : ℂ).im, sense i * (z : ℂ).re, 0])
    ((((contMDiff_band i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)) (hasDerivAt_coords fun j => ?_)
  · simp only [Circle.exp_zero, mul_one] at key
    exact key
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by simpa using Real.hasDerivAt_sin 0
  simp only [Function.comp_apply, immersion_band]
  fin_cases j <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im]
  · refine (((hc.const_mul (z : ℂ).re).sub (hs.const_mul (z : ℂ).im)).const_mul _).congr_deriv ?_
    ring
  · refine ((((hs.const_mul (z : ℂ).re).add (hc.const_mul (z : ℂ).im)).const_mul
      (sense i)).const_mul _).congr_deriv ?_
    ring
  · exact hasDerivAt_const _ _

/-- The frame of a band is positive. -/
theorem positive_band (i : Fin 4) (z : Circle) (t : ℝ) (ν : TangentSpace (𝓡∂ 3) (band i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (band i (z, t)) ν) :
    IsPositiveFrame orientation (band i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos ?_
  have hN := (isOutwardPointing_iff (by rw [disc_band]; exact norm_armPoint i t) ν).1 hν
  have e := coe_turn i z
  rw [disc_band, show SolidTorus.angle (band i (z, t)) = turn i z from rfl, e.1, e.2] at hN
  set u := derivEquiv (band i (z, t)) ν with hu
  have hvw : (fun j => derivEquiv (band i (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)] j)) =
      ![u, (2 + armPoint i t 0) • !₂[-(z : ℂ).im, sense i * (z : ℂ).re, 0],
        (scale t ^ 2 / 2) • !₂[-(sense i * armPoint i t 1 * (z : ℂ).re),
          -(armPoint i t 1 * (z : ℂ).im), sense i * armPoint i t 0]] := by
    funext j
    fin_cases j
    exacts [hu.symm, derivEquiv_band_horizontal i z t, derivEquiv_band_vertical i z t]
  rw [hvw, SingularInstanton.det_basisFun_three]
  simp
  have hpos : 0 < (2 + armPoint i t 0) * (scale t ^ 2 / 2) := by
    have h1 : |armPoint i t 0| ≤ 1 :=
      ((PiLp.norm_apply_le (armPoint i t) 0).trans_eq (norm_armPoint i t))
    have := scale_pos t
    have := (abs_le.1 h1).1
    exact mul_pos (by linarith) (by positivity)
  refine lt_of_lt_of_eq (mul_pos hpos hN) ?_
  linear_combination (-((2 + armPoint i t 0) * (scale t ^ 2 / 2))) *
    (((z : ℂ).re * u 0 * armPoint i t 0 + armPoint i t 1 * u 2 * (z : ℂ).re ^ 2) * sense_sq i +
      armPoint i t 1 * u 2 * re_sq_add_im_sq z)

/-- The solid torus with the longitudes over `(±1, 0)` and `(0, ±1)` as sutures. -/
def sutures : SuturedManifold orientation where
  numAnnuli := 4
  collar i := ⟨band i, contMDiff_band i⟩
  collar_isEmbedding := isEmbedding_band
  collar_subset i := by
    rintro _ ⟨q, rfl⟩
    rw [SolidTorus.boundary_eq]
    exact norm_armPoint i q.2
  collar_disjoint i j hij := by
    show Disjoint (range (band i)) (range (band j))
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', he⟩
    have h : armPoint j q'.2 = armPoint i q.2 := congrArg (fun p => (SolidTorus.disc p).val) he
    obtain ⟨h1, h2⟩ := half_lt_sq i q.2
    obtain ⟨h3, h4⟩ := half_lt_sq j q'.2
    have h5 : armPoint i q.2 0 ^ 2 + armPoint i q.2 1 ^ 2 = 1 := by
      have := norm_armPoint i q.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa [Fin.sum_univ_two] using this
    rw [h] at h3 h4
    generalize armPoint i q.2 = w at h1 h2 h3 h4 h5
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (simp [footX, footY] at h1 h2 h3 h4; linarith)
  tori := ∅
  rPlus := strip 1
  rMinus := strip (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_strip _
  isClosed_rMinus := isClosed_strip _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [SolidTorus.boundary_eq]
    ext x
    constructor
    · intro hx
      by_cases h : |saddle (SolidTorus.disc x).val| < (Real.sqrt 2)⁻¹
      · obtain ⟨i, q, hq, rfl⟩ := exists_band_eq hx h.le
        rw [disc_band, saddle_armPoint] at h
        refine Or.inr (mem_iUnion.2
          ⟨i, q, ⟨hq.1.lt_of_ne fun e => ?_, hq.2.lt_of_ne fun e => ?_⟩, rfl⟩)
        · rw [← e, height_neg_one, abs_neg, abs_of_pos (by positivity)] at h
          exact lt_irrefl _ h
        · rw [e, height_one, abs_of_pos (by positivity)] at h
          exact lt_irrefl _ h
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ⟨hx, by simpa using h'⟩, Or.inr ⟨hx, by simpa using h'⟩]
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact norm_armPoint i q.2]
  mem_rPlus_iff := band_mem_strip_one
  mem_rMinus_iff := band_mem_strip_neg
  positive := positive_band

end Sutured.FourSutures
