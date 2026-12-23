/-
The solid torus with two concentric sutures.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.BoundaryEuler
import Canon.Sutured.Models.SolidTorus

/-!
# The solid torus with two concentric sutures

The plane covers the boundary torus of the solid torus, and two circles about the origin become
two concentric sutures.  `R₊` is the annulus between them, and `R₋` is made of the disc inside and
of the torus without a disc outside, so that each suture meets its own piece of `R₋`.

## Main definitions

* `Sutured.SolidTorusExample.concentric`: the sutured structure.

## Main results

* `Sutured.SolidTorusExample.isBalanced_concentric`: it is balanced.
-/

open scoped Manifold ContDiff
open Set Function Topology Manifold Manifold3

noncomputable section

namespace Sutured.SolidTorusExample

attribute [local instance] finrank_real_complex_fact'

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### The plane over the boundary torus -/

/-- A point of the unit circle has norm one. -/
theorem norm_cos_sin (y : ℝ) : ‖(!₂[Real.cos y, Real.sin y] : E2)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two]

/-- The point of the boundary torus with given angles. -/
def torusPoint (q : ℝ × ℝ) : SolidTorus :=
  SolidTorus.mk (Circle.exp q.1)
    (ClosedBall.mk !₂[Real.cos q.2, Real.sin q.2] (norm_cos_sin q.2).le)

/-- The disc coordinate of the point. -/
theorem disc_torusPoint (q : ℝ × ℝ) :
    (SolidTorus.disc (torusPoint q)).val = !₂[Real.cos q.2, Real.sin q.2] := rfl

/-- The point depends smoothly on the angles. -/
theorem contMDiff_torusPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ torusPoint := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[Real.cos q.2, Real.sin q.2] : E2) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [Real.contDiff_cos.comp contDiff_snd, Real.contDiff_sin.comp contDiff_snd]
  exact SolidTorus.contMDiff_mk (contMDiff_circleExp.comp contDiff_fst.contMDiff)
    (ClosedBall.contMDiff_mk h.contMDiff fun q => (norm_cos_sin q.2).le)

/-- Points with the same image have the same angles. -/
theorem exp_eq_of_torusPoint_eq {q q' : ℝ × ℝ} (h : torusPoint q = torusPoint q') :
    Circle.exp q.1 = Circle.exp q'.1 ∧ Circle.exp q.2 = Circle.exp q'.2 := by
  have h1 := congrArg (fun p => (SolidTorus.disc p).val 0) h
  have h2 := congrArg (fun p => (SolidTorus.disc p).val 1) h
  simp [torusPoint] at h1 h2
  refine ⟨congrArg SolidTorus.angle h, Circle.ext (Complex.ext ?_ ?_)⟩
  · simpa [Complex.exp_ofReal_mul_I_re] using h1
  · simpa [Complex.exp_ofReal_mul_I_im] using h2

/-- The velocity in space of a curve of angles with velocity `e` at `q`. -/
def angleVelocity (q e : ℝ × ℝ) : E3 :=
  !₂[-(Real.sin q.2 * e.2 * Real.cos q.1) - (2 + Real.cos q.2) * (Real.sin q.1 * e.1),
    -(Real.sin q.2 * e.2 * Real.sin q.1) + (2 + Real.cos q.2) * (Real.cos q.1 * e.1),
    Real.cos q.2 * e.2]

/-- The velocity in space of a curve of angles. -/
theorem derivEquiv_torusPoint {c : ℝ → ℝ × ℝ} {e : ℝ × ℝ} {s₀ : ℝ} (hc : HasDerivAt c e s₀) :
    derivEquiv (torusPoint (c s₀))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => torusPoint (c s)) s₀ (1 : ℝ)) =
      angleVelocity (c s₀) e := by
  refine derivEquiv_velocity (c := fun s => torusPoint (c s))
    (((contMDiff_torusPoint _).mdifferentiableAt (by simp)).comp s₀
      hc.differentiableAt.mdifferentiableAt) (hasDerivAt_coords fun j => ?_)
  have hx : HasDerivAt (fun s => (c s).1) e.1 s₀ := hc.fst
  have hy : HasDerivAt (fun s => (c s).2) e.2 s₀ := hc.snd
  fin_cases j <;> simp [immersion, ambientMap, torusPoint, angleVelocity,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · refine ((hy.cos.const_add 2).mul hx.cos).congr_deriv ?_
    ring
  · refine ((hy.cos.const_add 2).mul hx.sin).congr_deriv ?_
    ring
  · exact hy.sin

/-- Two velocities of positive determinant make a positive frame with the outward vectors. -/
theorem isPositiveFrame_torusPoint {q e e' : ℝ × ℝ} {v w : TangentSpace (𝓡∂ 3) (torusPoint q)}
    (hv : derivEquiv (torusPoint q) v = angleVelocity q e)
    (hw : derivEquiv (torusPoint q) w = angleVelocity q e') (hpos : 0 < e.1 * e'.2 - e.2 * e'.1)
    {ν : TangentSpace (𝓡∂ 3) (torusPoint q)}
    (hν : IsOutwardPointing (𝓡∂ 3) (torusPoint q) ν) :
    IsPositiveFrame orientation (torusPoint q) ![ν, v, w] := by
  refine isPositiveFrame_of_det_pos ?_
  have hN := (isOutwardPointing_iff (by rw [disc_torusPoint]; exact norm_cos_sin q.2) ν).1 hν
  have h1 := Real.sin_sq_add_cos_sq q.1
  have h2 : 0 < 2 + Real.cos q.2 := by linarith [Real.neg_one_le_cos q.2]
  set u := derivEquiv (torusPoint q) ν with hu
  have hvw : (fun j => derivEquiv (torusPoint q) (![ν, v, w] j)) =
      ![u, angleVelocity q e, angleVelocity q e'] := by
    funext j
    fin_cases j
    exacts [hu.symm, hv, hw]
  rw [hvw, SingularInstanton.det_basisFun_three]
  simp [torusPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hN
  simp [angleVelocity]
  rw [← sub_pos]
  refine lt_of_lt_of_eq (mul_pos (mul_pos h2 hpos) hN) ?_
  linear_combination
    (-((2 + Real.cos q.2) * (e.1 * e'.2 - e.2 * e'.1) * Real.sin q.2 * u 2)) * h1

/-! ### Polar coordinates -/

/-- The distance of the angles of a point from the origin. -/
def spread (p : SolidTorus) : ℝ :=
  √(Real.arccos (SolidTorus.angle p : ℂ).re ^ 2 + Real.arccos ((SolidTorus.disc p).val 0) ^ 2)

/-- The distance is continuous. -/
theorem continuous_spread : Continuous spread := by
  have h1 : Continuous fun p : SolidTorus => (SolidTorus.angle p : ℂ).re :=
    Complex.continuous_re.comp contMDiff_angleCoe.continuous
  have h2 : Continuous fun p : SolidTorus => (SolidTorus.disc p).val 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp contMDiff_discVal.continuous
  exact (((Real.continuous_arccos.comp h1).pow 2).add
    ((Real.continuous_arccos.comp h2).pow 2)).sqrt

/-- The distance of a point with small angles. -/
theorem spread_torusPoint {q : ℝ × ℝ} (h1 : |q.1| ≤ Real.pi) (h2 : |q.2| ≤ Real.pi) :
    spread (torusPoint q) = √(q.1 ^ 2 + q.2 ^ 2) := by
  have h : ∀ x : ℝ, |x| ≤ Real.pi → Real.arccos (Real.cos x) ^ 2 = x ^ 2 := fun x hx => by
    rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg x) hx, sq_abs]
  simp [spread, torusPoint, Complex.exp_ofReal_mul_I_re, h _ h1, h _ h2]

/-- Polar coordinates on the boundary torus: the point over the vector of the plane of angles that
has the length `r` and the direction of a point of the circle. -/
def ring (q : Circle × ℝ) : SolidTorus :=
  torusPoint (q.2 * (q.1 : ℂ).re, q.2 * (q.1 : ℂ).im)

/-- Polar coordinates are smooth. -/
theorem contMDiff_ring : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ ring := by
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun q : Circle × ℝ => (q.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hr : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : Circle × ℝ => q.2 := contMDiff_snd
  exact contMDiff_torusPoint.comp ((hr.mul (Complex.reCLM.contDiff.comp_contMDiff h)).prodMk_space
    (hr.mul (Complex.imCLM.contDiff.comp_contMDiff h)))

/-- The coordinates of a point at a small distance are small. -/
theorem abs_mul_le {q : Circle × ℝ} (h0 : 0 ≤ q.2) :
    |q.2 * (q.1 : ℂ).re| ≤ q.2 ∧ |q.2 * (q.1 : ℂ).im| ≤ q.2 := by
  have h1 := Complex.abs_re_le_norm (q.1 : ℂ)
  have h2 := Complex.abs_im_le_norm (q.1 : ℂ)
  rw [Circle.norm_coe] at h1 h2
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  exact ⟨mul_le_of_le_one_right h0 h1, mul_le_of_le_one_right h0 h2⟩

/-- The distance in polar coordinates. -/
theorem spread_ring {q : Circle × ℝ} (h0 : 0 ≤ q.2) (h1 : q.2 ≤ Real.pi) :
    spread (ring q) = q.2 := by
  obtain ⟨hx, hy⟩ := abs_mul_le h0
  rw [ring, spread_torusPoint (hx.trans h1) (hy.trans h1), ← Real.sqrt_sq h0]
  congr 1
  rw [Real.sqrt_sq h0]
  linear_combination q.2 ^ 2 * re_sq_add_im_sq q.1

/-- Polar coordinates are unique below the distance `π`. -/
theorem injOn_ring : InjOn ring {q | 0 < q.2 ∧ q.2 < Real.pi} := by
  rintro ⟨z, r⟩ ⟨hr, hr'⟩ ⟨w, s⟩ ⟨hs, hs'⟩ h
  have hrs := congrArg spread h
  rw [spread_ring hr.le hr'.le, spread_ring hs.le hs'.le] at hrs
  obtain rfl : r = s := hrs
  have harg : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r → Circle.exp x = Circle.exp y → x = y :=
    fun x y hx hy he => by
    have hx' := abs_le.1 hx
    have hy' := abs_le.1 hy
    have hr'' : r < Real.pi := hr'
    rw [← Circle.arg_exp (show -Real.pi < x by linarith) (by linarith), he,
      Circle.arg_exp (by linarith) (by linarith)]
  obtain ⟨h1, h2⟩ := exp_eq_of_torusPoint_eq h
  have hz := abs_mul_le (q := (z, r)) hr.le
  have hw := abs_mul_le (q := (w, r)) hr.le
  have hr0 : r ≠ 0 := hr.ne'
  exact Prod.ext (Circle.ext (Complex.ext (mul_left_cancel₀ hr0 (harg _ _ hz.1 hw.1 h1))
    (mul_left_cancel₀ hr0 (harg _ _ hz.2 hw.2 h2)))) rfl

/-- The point of the circle with given coordinates. -/
def circlePoint (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith)⟩

/-- A point of the boundary away from the origin has polar coordinates. -/
theorem exists_ring_eq {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1) (h : spread p ≠ 0) :
    ∃ z, ring (z, spread p) = p := by
  have hv : (SolidTorus.disc p).val 0 ^ 2 + (SolidTorus.disc p).val 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
    simpa [Fin.sum_univ_two] using hp
  set q : ℝ × ℝ := (Complex.arg (SolidTorus.angle p), Complex.arg (circlePoint _ _ hv))
  have hq : torusPoint q = p := by
    have he := Circle.exp_arg (circlePoint _ _ hv)
    refine SolidTorus.ext (Circle.exp_arg _) (ClosedBall.ext ?_)
    rw [disc_torusPoint]
    ext i
    fin_cases i
    · exact (Complex.exp_ofReal_mul_I_re q.2).symm.trans
        (congrArg (fun z : Circle => (z : ℂ).re) he)
    · exact (Complex.exp_ofReal_mul_I_im q.2).symm.trans
        (congrArg (fun z : Circle => (z : ℂ).im) he)
  have hs : spread p = √(q.1 ^ 2 + q.2 ^ 2) := by
    rw [← hq, spread_torusPoint (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)]
  have hs2 : q.1 ^ 2 + q.2 ^ 2 = spread p ^ 2 := by
    rw [hs, Real.sq_sqrt (by positivity)]
  refine ⟨circlePoint (q.1 / spread p) (q.2 / spread p) ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hs2, div_self (pow_ne_zero 2 h)]
  · exact (congrArg torusPoint (Prod.ext (mul_div_cancel₀ _ h) (mul_div_cancel₀ _ h))).trans hq

/-- The points of the boundary between two distances. -/
def annulus (a b : ℝ) : Set SolidTorus :=
  {p | ‖(SolidTorus.disc p).val‖ = 1 ∧ spread p ∈ Icc a b}

/-- Polar coordinates run through the points between two distances. -/
theorem image_ring {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ring '' {q | q.2 ∈ Icc a b} = annulus a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨norm_cos_sin _, ?_⟩
    rw [spread_ring (ha.le.trans hq.1) (hq.2.trans hb.le)]
    exact hq
  · rintro ⟨hp, h⟩
    obtain ⟨z, hz⟩ := exists_ring_eq hp (ha.trans_le h.1).ne'
    exact ⟨(z, spread p), h, hz⟩

/-- Between two distances polar coordinates are an embedding. -/
theorem isClosedEmbedding_ring {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    IsClosedEmbedding fun q : Circle × Icc a b => ring (q.1, q.2) := by
  refine (contMDiff_ring.continuous.comp (by fun_prop)).isClosedEmbedding fun q q' h => ?_
  have h' : ((q.1, (q.2 : ℝ)) : Circle × ℝ) = (q'.1, (q'.2 : ℝ)) :=
    injOn_ring ⟨ha.trans_le q.2.2.1, q.2.2.2.trans_lt hb⟩
      ⟨ha.trans_le q'.2.2.1, q'.2.2.2.trans_lt hb⟩ h
  exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2)

/-! ### The sutured structure -/

/-- The height at a parameter lies between `-1` and `1`. -/
theorem abs_height_lt_one (t : ℝ) : |t * scale t| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [scale_sq t, pow_pos (scale_pos t) 2]

/-- The distance from the origin at the parameter `t` of an annulus. -/
def distanceAt (i : Fin 2) (t : ℝ) : ℝ := 1 + side i * (1 / 2 - t * scale t / 4)

/-- The height is smooth in the parameter. -/
theorem contDiff_height : ContDiff ℝ ∞ fun t : ℝ => t * scale t :=
  contDiff_euclidean.1 (contDiff_sidePoint 0) 1

/-- The distance is smooth in the parameter. -/
theorem contDiff_distanceAt (i : Fin 2) : ContDiff ℝ ∞ (distanceAt i) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_height.div_const 4)))

/-- The height is recovered from the distance. -/
theorem level_eq (i : Fin 2) (t : ℝ) : 2 - 4 * |distanceAt i t - 1| = t * scale t := by
  have h := abs_lt.1 (abs_height_lt_one t)
  have h1 : |side i| = 1 := by fin_cases i <;> simp [side]
  rw [distanceAt, add_sub_cancel_left, abs_mul, h1, one_mul, abs_of_pos (by linarith)]
  ring

/-- The distance is between `1 / 4` and `7 / 4`. -/
theorem distanceAt_mem (i : Fin 2) (t : ℝ) : distanceAt i t ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
  have h := abs_lt.1 (abs_height_lt_one t)
  unfold distanceAt
  fin_cases i <;> simp [side] <;> constructor <;> linarith

/-- The sign of a point of the boundary, which is positive near the distance one. -/
def level (p : SolidTorus) : ℝ := 2 - 4 * |spread p - 1|

/-- The parametrisation of an annulus. -/
def ringBand (i : Fin 2) (q : Circle × ℝ) : SolidTorus := ring (turn i q.1, distanceAt i q.2)

/-- The distance on an annulus. -/
theorem spread_ringBand (i : Fin 2) (q : Circle × ℝ) :
    spread (ringBand i q) = distanceAt i q.2 := by
  have h := distanceAt_mem i q.2
  exact spread_ring (by linarith [h.1]) (by linarith [h.2, Real.two_le_pi])

/-- The sign on an annulus. -/
theorem level_ringBand (i : Fin 2) (q : Circle × ℝ) :
    level (ringBand i q) = q.2 * scale q.2 := by
  rw [level, spread_ringBand, level_eq]

/-- The parametrisation is smooth. -/
theorem contMDiff_ringBand (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (ringBand i) := by
  refine contMDiff_ring.comp
    (ContMDiff.prodMk ?_ ((contDiff_distanceAt i).comp_contMDiff contMDiff_snd))
  by_cases h : i = 0
  · simpa [turn, h] using contMDiff_fst
  · simp [turn, h]
    exact (contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst

/-- The parametrisation is an embedding. -/
theorem isEmbedding_ringBand (i : Fin 2) : IsEmbedding (ringBand i) := by
  have h1 : IsEmbedding (turn i) := by
    by_cases h : i = 0
    · convert IsEmbedding.id (X := Circle) using 1
      funext z
      simp [turn, h]
    · convert (Homeomorph.inv Circle).isEmbedding using 1
      funext z
      simp [turn, h]
  have h2 : IsEmbedding fun t : ℝ =>
      (⟨distanceAt i t, distanceAt_mem i t⟩ : Icc (1 / 4 : ℝ) (7 / 4)) := by
    have h3 : IsEmbedding fun t : ℝ => t * scale t :=
      strictMono_height.isEmbedding_of_ordConnected
        (isPreconnected_range contDiff_height.continuous).ordConnected
    have h4 : IsEmbedding (distanceAt i) := by
      refine IsEmbedding.of_comp (contDiff_distanceAt i).continuous
        (g := fun r => 2 - 4 * |r - 1|) (by fun_prop) ?_
      convert h3 using 1
      funext t
      exact level_eq i t
    exact IsEmbedding.of_comp ((contDiff_distanceAt i).continuous.subtype_mk _)
      continuous_subtype_val h4
  exact (isClosedEmbedding_ring (by norm_num) (by linarith [Real.two_le_pi])).isEmbedding.comp
    (h1.prodMap h2)

/-- The velocities of an annulus make a positive frame with the outward vectors. -/
theorem positive_ringBand (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (ringBand i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (ringBand i (z, t)) ν) :
    IsPositiveFrame orientation (ringBand i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => ringBand i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => ringBand i (z, s)) t (1 : ℝ)] := by
  have hturn : ∀ w : Circle, ((turn i w : Circle) : ℂ).re = (w : ℂ).re ∧
      ((turn i w : Circle) : ℂ).im = side i * (w : ℂ).im := fun w => by
    fin_cases i <;> simp [turn, side]
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hre : HasDerivAt (fun s : ℝ => ((z * Circle.exp s : Circle) : ℂ).re) (-(z : ℂ).im) 0 := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re]
    refine ((hc.const_mul (z : ℂ).re).sub (hs.const_mul (z : ℂ).im)).congr_deriv ?_
    ring
  have him : HasDerivAt (fun s : ℝ => ((z * Circle.exp s : Circle) : ℂ).im) (z : ℂ).re 0 := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_im]
    refine ((hs.const_mul (z : ℂ).re).add (hc.const_mul (z : ℂ).im)).congr_deriv ?_
    ring
  have hd : HasDerivAt (distanceAt i) (-(side i * scale t ^ 3 / 4)) t := by
    refine ((((((hasDerivAt_id t).mul (hasDerivAt_scale t)).div_const 4).const_sub
      (1 / 2)).const_mul (side i)).const_add 1).congr_deriv ?_
    simp only [id_eq, one_mul]
    linear_combination side i * scale t / 4 * scale_sq t
  have key := derivEquiv_torusPoint (s₀ := 0)
    (c := fun s => (distanceAt i t * ((turn i (z * Circle.exp s) : Circle) : ℂ).re,
      distanceAt i t * ((turn i (z * Circle.exp s) : Circle) : ℂ).im))
    (e := (distanceAt i t * -(z : ℂ).im, distanceAt i t * (side i * (z : ℂ).re))) (by
      simp only [hturn]
      exact (hre.const_mul _).prodMk ((him.const_mul _).const_mul _))
  have key' := derivEquiv_torusPoint (s₀ := t)
    (c := fun s => (distanceAt i s * ((turn i z : Circle) : ℂ).re,
      distanceAt i s * ((turn i z : Circle) : ℂ).im))
    ((hd.mul_const _).prodMk (hd.mul_const _))
  simp only [Circle.exp_zero, mul_one] at key
  refine isPositiveFrame_torusPoint key key' ?_ hν
  have h : 0 < distanceAt i t * scale t ^ 3 / 4 :=
    div_pos (mul_pos (by linarith [(distanceAt_mem i t).1]) (pow_pos (scale_pos t) 3)) (by norm_num)
  refine h.trans_eq ?_
  rw [(hturn z).1, (hturn z).2]
  linear_combination (-(distanceAt i t * scale t ^ 3 / 4)) * re_sq_add_im_sq z -
    distanceAt i t * scale t ^ 3 / 4 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * side_sq i

/-- The part of the boundary where the sign is large (`σ = 1`) or small (`σ = -1`). -/
def ringSide (σ : ℝ) : Set SolidTorus :=
  {p | ‖(SolidTorus.disc p).val‖ = 1 ∧ (√2)⁻¹ ≤ σ * level p}

/-- The parts are closed. -/
theorem isClosed_ringSide (σ : ℝ) : IsClosed (ringSide σ) :=
  (isClosed_eq contMDiff_discVal.continuous.norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub
      (continuous_const.mul (continuous_spread.sub continuous_const).abs))))

/-- An annulus lies in the boundary. -/
theorem norm_disc_ringBand (i : Fin 2) (q : Circle × ℝ) :
    ‖(SolidTorus.disc (ringBand i q)).val‖ = 1 :=
  norm_cos_sin _

/-- A point of the boundary between the two parts lies on an annulus. -/
theorem exists_ringBand_eq {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1)
    (h : |level p| < (√2)⁻¹) : ∃ i q, q.2 ∈ Ioo (-1 : ℝ) 1 ∧ ringBand i q = p := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [← height_neg_one] at h1
  rw [← height_one] at h2
  obtain ⟨t, -, ht : t * scale t = level p⟩ := intermediate_value_Icc
    (show (-1 : ℝ) ≤ 1 by norm_num) contDiff_height.continuous.continuousOn ⟨h1.le, h2.le⟩
  obtain ⟨i, hi⟩ : ∃ i, side i * |spread p - 1| = spread p - 1 := by
    rcases le_total 1 (spread p) with h' | h'
    · exact ⟨0, by rw [side, if_pos rfl, one_mul, abs_of_nonneg (sub_nonneg.2 h')]⟩
    · exact ⟨1, by rw [side, if_neg (by decide), abs_of_nonpos (sub_nonpos.2 h')]; ring⟩
  have hd : distanceAt i t = spread p := by
    rw [distanceAt, ht, level]
    linear_combination hi
  obtain ⟨z, hz⟩ := exists_ring_eq hp (by linarith [(distanceAt_mem i t).1])
  refine ⟨i, (turn i z, t), ⟨strictMono_height.lt_iff_lt.1 (h1.trans_eq ht.symm),
    strictMono_height.lt_iff_lt.1 (ht.trans_lt h2)⟩, ?_⟩
  rw [← hz, ringBand, hd]
  congr 2
  by_cases h' : i = 0 <;> simp [turn, h']

/-- The solid torus with two concentric sutures. -/
def concentric : SuturedManifold orientation where
  numAnnuli := 2
  collar i := ⟨ringBand i, contMDiff_ringBand i⟩
  collar_isEmbedding := isEmbedding_ringBand
  collar_subset i := by
    rintro _ ⟨q, rfl⟩
    rw [SolidTorus.boundary_eq]
    exact norm_disc_ringBand i q
  collar_disjoint i j hij := by
    show Disjoint (range (ringBand i)) (range (ringBand j))
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', he⟩
    have h := congrArg spread he
    rw [spread_ringBand, spread_ringBand, distanceAt, distanceAt] at h
    have h1 := abs_lt.1 (abs_height_lt_one q.2)
    have h2 := abs_lt.1 (abs_height_lt_one q'.2)
    fin_cases i <;> fin_cases j <;> simp [side] at h hij <;> linarith
  tori := ∅
  rPlus := ringSide 1
  rMinus := ringSide (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_ringSide _
  isClosed_rMinus := isClosed_ringSide _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (√2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [SolidTorus.boundary_eq]
    ext x
    constructor
    · intro hx
      by_cases h : |level x| < (√2)⁻¹
      · obtain ⟨i, q, hq, rfl⟩ := exists_ringBand_eq hx h
        exact Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ⟨hx, by simpa using h'⟩, Or.inr ⟨hx, by simpa using h'⟩]
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact norm_disc_ringBand i q]
  mem_rPlus_iff i q := by
    have h : ringBand i q ∈ ringSide 1 ↔ (√2)⁻¹ ≤ q.2 * scale q.2 := by
      simp [ringSide, norm_disc_ringBand, level_ringBand]
    refine h.trans ?_
    rw [← height_one]
    exact strictMono_height.le_iff_le
  mem_rMinus_iff i q := by
    have h : ringBand i q ∈ ringSide (-1) ↔ q.2 * scale q.2 ≤ -(√2)⁻¹ := by
      simp [ringSide, norm_disc_ringBand, level_ringBand, le_neg]
    refine h.trans ?_
    rw [← height_neg_one]
    exact strictMono_height.le_iff_le
  positive := positive_ringBand

/-- The boundary of the solid torus is a torus. -/
theorem exists_isClosedEmbedding_torus :
    ∃ f : Circle × Circle → SolidTorus, IsClosedEmbedding f ∧
      range f = (𝓡∂ 3).boundary SolidTorus := by
  have hn : ∀ w : Circle, ‖(!₂[(w : ℂ).re, (w : ℂ).im] : E2)‖ = 1 := fun w => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Fin.sum_univ_two] using re_sq_add_im_sq w
  let f : Circle × Circle → SolidTorus := fun q => SolidTorus.mk q.1 (ClosedBall.mk _ (hn q.2).le)
  have hc : Continuous fun w : Circle => (!₂[(w : ℂ).re, (w : ℂ).im] : E2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Complex.continuous_re.comp continuous_subtype_val,
      Complex.continuous_im.comp continuous_subtype_val]
  have hf : Continuous f := SolidTorus.ofProd.continuous.comp (continuous_fst.prodMk
    (ClosedBall.isEmbedding_val.continuous_iff.2 (hc.comp continuous_snd)))
  refine ⟨f, hf.isClosedEmbedding fun q q' h => ?_, ?_⟩
  · have h0 := congrArg (fun p => (SolidTorus.disc p).val 0) h
    have h1 := congrArg (fun p => (SolidTorus.disc p).val 1) h
    simp [f] at h0 h1
    exact Prod.ext (congrArg SolidTorus.angle h) (Circle.ext (Complex.ext h0 h1))
  · rw [SolidTorus.boundary_eq]
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, rfl⟩
      exact hn q.2
    · have hv : (SolidTorus.disc p).val 0 ^ 2 + (SolidTorus.disc p).val 1 ^ 2 = 1 := by
        have hp' : ‖(SolidTorus.disc p).val‖ = 1 := hp
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp'
        simpa [Fin.sum_univ_two] using hp'
      refine ⟨(SolidTorus.angle p, circlePoint _ _ hv), SolidTorus.ext rfl (ClosedBall.ext ?_)⟩
      ext i
      fin_cases i <;> rfl

/-- The part `R₊` is the annulus between two distances. -/
theorem ringSide_one : ringSide 1 = annulus (1 / 2 + (√2)⁻¹ / 4) (3 / 2 - (√2)⁻¹ / 4) := by
  ext p
  refine and_congr_right fun _ => ?_
  rw [one_mul, level, mem_Icc]
  constructor
  · intro h
    have := abs_le.1 (show |spread p - 1| ≤ 1 / 2 - (√2)⁻¹ / 4 by linarith)
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩
    have := abs_le.2 (show -(1 / 2 - (√2)⁻¹ / 4) ≤ spread p - 1 ∧
      spread p - 1 ≤ 1 / 2 - (√2)⁻¹ / 4 by constructor <;> linarith)
    linarith

/-- The part `R₊` is homeomorphic to the product of the circle and an interval. -/
theorem exists_homeomorph_rPlus : ∃ a b : ℝ, a ≤ b ∧
    Nonempty (Circle × Icc a b ≃ₜ concentric.rPlus) := by
  have h0 : 0 < (√2)⁻¹ := by positivity
  have h1 : (√2)⁻¹ < 1 := height_one ▸ (abs_lt.1 (abs_height_lt_one 1)).2
  have ha : 0 < 1 / 2 + (√2)⁻¹ / 4 := by positivity
  have hb : 3 / 2 - (√2)⁻¹ / 4 < Real.pi := by linarith [Real.two_le_pi]
  refine ⟨_, _, by linarith, ⟨(isClosedEmbedding_ring ha hb).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ?_)⟩⟩
  show _ = ringSide 1
  rw [ringSide_one, ← image_ring ha hb]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q.1, q.2), q.2.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, ⟨q.2, hq⟩), rfl⟩

/-- Its part `R₊` is connected. -/
theorem isConnected_rPlus_concentric : IsConnected concentric.rPlus := by
  obtain ⟨a, b, hab, ⟨e⟩⟩ := exists_homeomorph_rPlus
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.1 (isConnected_Icc hab)
  exact isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous)

/-- The solid torus with two concentric sutures is balanced. -/
theorem isBalanced_concentric : concentric.IsBalanced := by
  obtain ⟨f, hf, hr⟩ := exists_isClosedEmbedding_torus
  have hpre : IsPreconnected ((𝓡∂ 3).boundary SolidTorus) :=
    hr ▸ isPreconnected_range hf.continuous
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact SolidTorus.boundary_nonempty
  · obtain ⟨a, b, hab, ⟨e⟩⟩ := exists_homeomorph_rPlus
    have : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.2 hab⟩
    have h1 : AlgebraicTopology.eulerCharacteristic concentric.rPlus = 0 := by
      rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]
      exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
        AlgebraicTopology.isHomologyFinite_of_contractibleSpace).2
    have h2 : AlgebraicTopology.eulerCharacteristic ((𝓡∂ 3).boundary SolidTorus) = 0 := by
      obtain ⟨g, -⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
        (AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
      rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))]
      exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
        (g.of_homeomorph (Homeomorph.prodPUnit Circle))).2
    have h3 := concentric.eulerCharacteristic_boundary rfl
    rw [h1, h2, zero_add] at h3
    exact h1.trans h3
  · have hm : concentric.collar (0 : Fin 2) (1, 0) ∈ (𝓡∂ 3).boundary SolidTorus :=
      concentric.collar_subset (0 : Fin 2) (mem_range_self _)
    exact ⟨_, hpre.subset_connectedComponentIn hx subset_rfl hm,
      mem_iUnion.2 ⟨(0 : Fin 2), _, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- The piece of `R₋` at an annulus. -/
def piece (i : Fin 2) : Set SolidTorus := {p | p ∈ ringSide (-1) ∧ 0 ≤ side i * (spread p - 1)}

/-- The pieces are closed. -/
theorem isClosed_piece (i : Fin 2) : IsClosed (piece i) :=
  (isClosed_ringSide _).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_spread.sub continuous_const)))

/-- The two pieces are disjoint. -/
theorem pairwise_disjoint_piece : Pairwise (Disjoint on piece) := fun i j hij => by
  refine disjoint_left.2 ?_
  rintro p ⟨hp, h1⟩ ⟨-, h2⟩
  have h0 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hs : spread p - 1 = 0 := by
    fin_cases i <;> fin_cases j <;> simp [side] at h1 h2 hij <;> linarith
  have := hp.2
  rw [level, hs, abs_zero] at this
  linarith

/-- The part `R₋` is made of the two pieces. -/
theorem rMinus_concentric : concentric.rMinus = ⋃ i, piece i := by
  ext p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases le_total 1 (spread p) with h' | h'
    · exact mem_iUnion.2 ⟨0, h, by simpa [side] using h'⟩
    · exact mem_iUnion.2 ⟨1, h, by simpa [side] using h'⟩
  · obtain ⟨i, hi, -⟩ := mem_iUnion.1 h
    exact hi

/-- Every annulus meets its own piece. -/
theorem collar_mem_piece (i : Fin 2) (z : Circle) : concentric.collar i (z, -1) ∈ piece i := by
  refine ⟨(concentric.mem_rMinus_iff i (z, -1)).2 le_rfl, ?_⟩
  show 0 ≤ side i * (spread (ringBand i (z, -1)) - 1)
  have h := abs_lt.1 (abs_height_lt_one (-1))
  rw [spread_ringBand, distanceAt, add_sub_cancel_left, ← mul_assoc, ← sq, side_sq, one_mul]
  linarith

end Sutured.SolidTorusExample
