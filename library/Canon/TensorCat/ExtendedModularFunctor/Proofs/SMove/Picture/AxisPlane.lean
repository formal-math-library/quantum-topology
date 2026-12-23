/-
The plane through the axes of the two solid tori in the picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Model

/-!
# The plane of the axes

A point `(a, 0, e)` of the cylinder goes to the sphere to the point whose picture coordinates are
`exp (arsinh a + i θ) - 1` in the plane of the page, `θ` the angle of the height `e`; the exchange
of the tori takes it to a positive multiple of the same vector.  Along a curve in this plane the
slope of the stereographic direction and the growth of the length are read from two expressions in
the velocities.

## Main definitions

* `BordismPresentation.ModularFunctor.axisY`, `axisZ`: the two coordinates.
* `BordismPresentation.ModularFunctor.pageSlope`: the direction read from the ray `Y = Z > 0`.

## Main results

* `BordismPresentation.ModularFunctor.solidPoint_axis_coords`, `swap_axis_coords`.
* `BordismPresentation.ModularFunctor.hasDerivAt_pageSlope`, `hasDerivAt_pageSlope_axis`,
  `hasDerivAt_log_axis`.
* `BordismPresentation.ModularFunctor.axisTurn_pos`.
-/

open Set RibbonGraphB
open scoped ContDiff Real

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The angle of the height `e` in the solid torus. -/
def axisAngle (e : ℝ) : ℝ :=
  2 * π * bandHeight e

/-- The length of the factor of a point at the distance `a` from the axis. -/
def axisFactor (a : ℝ) : ℝ :=
  a + √(1 + a ^ 2)

/-- The first coordinate in the page of a point of the plane of the axes. -/
def axisY (p : ℝ × ℝ) : ℝ :=
  axisFactor p.1 * Real.cos (axisAngle p.2) - 1

/-- The second coordinate in the page of a point of the plane of the axes. -/
def axisZ (p : ℝ × ℝ) : ℝ :=
  axisFactor p.1 * Real.sin (axisAngle p.2)

/-- The stereographic slope of a direction of the page, from the ray `Y = Z > 0`. -/
def pageSlope (Y Z : ℝ) : ℝ :=
  (Z - Y) / (√2 * √(Y ^ 2 + Z ^ 2) - (Y + Z))

theorem axisAngle_sqrt_three : axisAngle √3 = π := by
  rw [axisAngle, bandHeight_sqrt_three]
  ring

theorem axisFactor_pos (a : ℝ) : 0 < axisFactor a := by
  have h : |a| < √(1 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  rw [axisFactor]
  linarith [neg_abs_le a]

theorem sqrt_sub_eq_inv_axisFactor (a : ℝ) : √(1 + a ^ 2) - a = (axisFactor a)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [axisFactor]
  linear_combination Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)

theorem solidScale_axis (a e : ℝ) : solidScale (a, 0, e) = √(1 + a ^ 2) := by
  simp [solidScale]

/-- **The coordinates of a point of the axes**, seen from the point `(1, 0, 0, 0)`. -/
theorem solidPoint_axis_coords (a e : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x = solidPoint (a, 0, e)) :
    -(x 1 / (1 - x 0)) = 0 ∧ x 2 / (1 - x 0) - 1 = axisY (a, e) ∧
      x 3 / (1 - x 0) = axisZ (a, e) := by
  subst hx
  have hs : √(1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hq : √(1 + a ^ 2) - a = (axisFactor a)⁻¹ := sqrt_sub_eq_inv_axisFactor a
  have h0 : 1 - (√(1 + a ^ 2))⁻¹ * a = (√(1 + a ^ 2))⁻¹ * (axisFactor a)⁻¹ := by
    rw [← hq]
    field_simp
  simp only [coe_solidPoint, PiLp.smul_apply, smul_eq_mul, solidDir, solidScale_axis, axisY, axisZ,
    axisAngle, solidAngle]
  simp [h0]
  field_simp
  simp

/-- **The coordinates of the exchanged point.** -/
theorem swap_axis_coords (a e : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x = swapTori (solidPoint (a, 0, e) : EuclideanSpace ℝ (Fin 4)))
    (h : 0 < axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) :
    x 3 / (1 - x 0) = 0 ∧
      x 2 / (1 - x 0) - 1 = 2 / (axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) * axisY (a, e) ∧
      -(x 1 / (1 - x 0)) = 2 / (axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) * axisZ (a, e) := by
  subst hx
  set s := √(1 + a ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  set q := axisFactor a
  have hq : 0 < q := axisFactor_pos a
  set θ := axisAngle e
  have hn : axisY (a, e) ^ 2 + axisZ (a, e) ^ 2 = 2 * q * (s - Real.cos θ) := by
    show (q * Real.cos θ - 1) ^ 2 + (q * Real.sin θ) ^ 2 = _
    have hsq : q * (s - a) = 1 := by
      rw [sqrt_sub_eq_inv_axisFactor, mul_inv_cancel₀ hq.ne']
    have hqs : q = a + s := rfl
    linear_combination q ^ 2 * Real.sin_sq_add_cos_sq θ - hsq + (q : ℝ) * hqs
  rw [hn] at h ⊢
  have hd : 0 < s - Real.cos θ := pos_of_mul_pos_right h (by positivity)
  have h0 : 1 - s⁻¹ * Real.cos θ = s⁻¹ * (s - Real.cos θ) := by
    field_simp
  simp only [coe_solidPoint, swapTori_apply, PiLp.smul_apply, smul_eq_mul, solidDir,
    solidScale_axis, solidAngle, ← axisAngle.eq_def]
  have hsq : q * (s - a) = 1 := by
    rw [sqrt_sub_eq_inv_axisFactor, mul_inv_cancel₀ hq.ne']
  simp [axisY, axisZ]
  simp only [show √(1 + a ^ 2) = s from rfl, show axisFactor a = q from rfl,
    show axisAngle e = θ from rfl, h0]
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination -hsq
  · field_simp

theorem pageSlope_smul {c : ℝ} (hc : 0 < c) (Y Z : ℝ) :
    pageSlope (c * Y) (c * Z) = pageSlope Y Z := by
  have e : √((c * Y) ^ 2 + (c * Z) ^ 2) = c * √(Y ^ 2 + Z ^ 2) := by
    rw [show (c * Y) ^ 2 + (c * Z) ^ 2 = c ^ 2 * (Y ^ 2 + Z ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [pageSlope, pageSlope, e, show c * Z - c * Y = c * (Z - Y) by ring,
    show √2 * (c * √(Y ^ 2 + Z ^ 2)) - (c * Y + c * Z) =
      c * (√2 * √(Y ^ 2 + Z ^ 2) - (Y + Z)) by ring, mul_div_mul_left _ _ hc.ne']

/-- Off the ray `Y = Z ≥ 0` the denominator of the slope is positive. -/
theorem pageSlope_den_pos {Y Z : ℝ} (h : Y < 0 ∨ Z < 0 ∨ Y ≠ Z) :
    0 < √2 * √(Y ^ 2 + Z ^ 2) - (Y + Z) := by
  rw [← Real.sqrt_mul zero_le_two, sub_pos]
  by_cases hs : Y + Z < 0
  · exact hs.trans_le (Real.sqrt_nonneg _)
  · refine (Real.lt_sqrt (not_lt.1 hs)).2 ?_
    have : Y ≠ Z := by
      rcases h with h | h | h
      · intro e; linarith
      · intro e; linarith
      · exact h
    have := sq_pos_of_ne_zero (sub_ne_zero.2 this)
    nlinarith

/-- **The slope falls with the angle**: its derivative along a curve is a positive multiple of
`Z Y' - Y Z'`. -/
theorem hasDerivAt_pageSlope {Y Z : ℝ → ℝ} {Y' Z' t : ℝ} (hY : HasDerivAt Y Y' t)
    (hZ : HasDerivAt Z Z' t) (h : Y t < 0 ∨ Z t < 0 ∨ Y t ≠ Z t) :
    ∃ k > (0 : ℝ), HasDerivAt (fun s => pageSlope (Y s) (Z s))
      (k * (Z t * Y' - Y t * Z')) t := by
  have hD := pageSlope_den_pos h
  set y := Y t
  set z := Z t
  have hn : 0 < √(y ^ 2 + z ^ 2) := by
    refine Real.sqrt_pos.2 ((add_nonneg (sq_nonneg y) (sq_nonneg z)).lt_of_ne' fun e => ?_)
    have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg y, sq_nonneg z])
    have hz : z = 0 := (pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg y, sq_nonneg z])
    simp [hy, hz] at hD
  set n := √(y ^ 2 + z ^ 2)
  set D := √2 * n - (y + z)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn2 : n ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨√2 / (n * D), div_pos (by positivity) (mul_pos hn hD), ?_⟩
  have hsum : HasDerivAt (fun s => Y s ^ 2 + Z s ^ 2) (2 * y * Y' + 2 * z * Z') t := by
    refine ((hY.pow 2).add (hZ.pow 2)).congr_deriv ?_
    simp [y, z]
  have hne : Y t ^ 2 + Z t ^ 2 ≠ 0 := fun e => by
    simp [n, y, z, e] at hn
  refine ((hZ.sub hY).div (((hsum.sqrt hne).const_mul √2).sub (hY.add hZ)) hD.ne').congr_deriv ?_
  show ((Z' - Y') * D - (z - y) * (√2 * ((2 * y * Y' + 2 * z * Z') / (2 * n)) - (Y' + Z'))) /
    D ^ 2 = √2 / (n * D) * (z * Y' - y * Z')
  field_simp
  simp only [D]
  linear_combination (√2 * (Z' - Y')) * hn2 + (n * (y * Z' - z * Y')) * h2

variable {a e : ℝ → ℝ} {a' e' t : ℝ}

theorem hasDerivAt_axisFactor (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => axisFactor (a s)) (axisFactor (a t) * (a' / √(1 + a t ^ 2))) t := by
  have h1 : (1 : ℝ) + a t ^ 2 ≠ 0 := by positivity
  refine (ha.add (((ha.pow 2).const_add 1).sqrt h1)).congr_deriv ?_
  have hs := Real.sqrt_pos.2 (show 0 < 1 + a t ^ 2 by positivity)
  simp only [axisFactor, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem hasDerivAt_axisAngle (he : HasDerivAt e e' t) :
    HasDerivAt (fun s => axisAngle (e s)) (2 * π / bandWidth * (e' / √(1 + e t ^ 2))) t := by
  refine ((he.arsinh.div_const bandWidth).const_mul (2 * π)).congr_deriv ?_
  rw [smul_eq_mul]
  ring

/-- The expression for the fall of the angle. -/
def axisTurn (p v : ℝ × ℝ) : ℝ :=
  Real.sin (axisAngle p.2) * (v.1 / √(1 + p.1 ^ 2)) -
    (axisFactor p.1 - Real.cos (axisAngle p.2)) * (2 * π / bandWidth * (v.2 / √(1 + p.2 ^ 2)))

/-- The expression for the growth of the length. -/
def axisGrowth (p v : ℝ × ℝ) : ℝ :=
  (axisFactor p.1 - Real.cos (axisAngle p.2)) * (v.1 / √(1 + p.1 ^ 2)) +
    Real.sin (axisAngle p.2) * (2 * π / bandWidth * (v.2 / √(1 + p.2 ^ 2)))

/-- **The slope along a curve in the plane of the axes.** -/
theorem hasDerivAt_pageSlope_axis (ha : HasDerivAt a a' t) (he : HasDerivAt e e' t)
    (h : axisY (a t, e t) < 0 ∨ axisZ (a t, e t) < 0 ∨ axisY (a t, e t) ≠ axisZ (a t, e t)) :
    ∃ k > (0 : ℝ), HasDerivAt (fun s => pageSlope (axisY (a s, e s)) (axisZ (a s, e s)))
      (k * axisTurn (a t, e t) (a', e')) t := by
  have hq := hasDerivAt_axisFactor ha
  have hθ := hasDerivAt_axisAngle he
  obtain ⟨k, hk, hd⟩ := hasDerivAt_pageSlope ((hq.mul hθ.cos).sub_const 1) (hq.mul hθ.sin) h
  refine ⟨k * axisFactor (a t), mul_pos hk (axisFactor_pos _), hd.congr_deriv ?_⟩
  simp only [axisTurn, Pi.mul_apply]
  linear_combination (-(k * axisFactor (a t) ^ 2 * (2 * π / bandWidth * (e' / √(1 + e t ^ 2))))) *
    Real.sin_sq_add_cos_sq (axisAngle (e t))

/-- **The logarithm of the length along a curve in the plane of the axes.** -/
theorem hasDerivAt_log_axis (ha : HasDerivAt a a' t) (he : HasDerivAt e e' t)
    (h : 0 < axisY (a t, e t) ^ 2 + axisZ (a t, e t) ^ 2) :
    ∃ k > (0 : ℝ), HasDerivAt
      (fun s => Real.log √(axisY (a s, e s) ^ 2 + axisZ (a s, e s) ^ 2))
      (k * axisGrowth (a t, e t) (a', e')) t := by
  have hq := hasDerivAt_axisFactor ha
  have hθ := hasDerivAt_axisAngle he
  have hs := Real.sqrt_pos.2 h
  refine ⟨axisFactor (a t) / (axisY (a t, e t) ^ 2 + axisZ (a t, e t) ^ 2),
    div_pos (axisFactor_pos _) h,
    ((((hq.mul hθ.cos).sub_const 1).pow 2 |>.add ((hq.mul hθ.sin).pow 2)).sqrt h.ne' |>.log
      hs.ne').congr_deriv ?_⟩
  rw [div_mul_eq_mul_div]
  simp only [axisY, axisZ] at h hs ⊢
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.pow_apply,
    Pi.mul_apply]
  set n2 := (axisFactor (a t) * Real.cos (axisAngle (e t)) - 1) ^ 2 +
    (axisFactor (a t) * Real.sin (axisAngle (e t))) ^ 2
  rw [axisGrowth, div_div, show 2 * √n2 * √n2 = 2 * n2 by
    rw [mul_assoc, Real.mul_self_sqrt h.le]]
  field_simp
  linear_combination (axisFactor (a t) ^ 2 * a' * √(1 + e t ^ 2)) *
    Real.sin_sq_add_cos_sq (axisAngle (e t))

theorem two_le_bandWidth : 2 ≤ bandWidth := by
  have h3 : √3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3' : (173 : ℝ) / 100 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h : bandRadius ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1), bandRadius]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have := Real.log_le_log bandRadius_pos h
  rw [Real.log_exp] at this
  rw [bandWidth]
  linarith

theorem abs_axisAngle_le (e : ℝ) : |axisAngle e| ≤ π * |e| := by
  have hb := two_le_bandWidth
  have ha : |Real.arsinh e| ≤ |e| := by
    have h := Real.sinh_arsinh |e|
    have h0 : 0 ≤ Real.arsinh |e| := Real.arsinh_nonneg_iff.2 (abs_nonneg e)
    have := Real.self_le_sinh_iff.2 h0
    have e' : |Real.arsinh e| = Real.arsinh |e| := by
      rcases abs_choice e with he | he
      · rw [he] at h0 ⊢
        exact abs_of_nonneg h0
      · rw [he, Real.arsinh_neg] at h0 ⊢
        exact abs_of_nonpos (by linarith)
    rw [e']
    linarith
  rw [axisAngle, bandHeight, abs_mul, abs_div, abs_of_pos Real.two_pi_pos,
    abs_of_pos bandWidth_pos, ← mul_div_assoc, div_le_iff₀ bandWidth_pos]
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hb (mul_nonneg Real.pi_pos.le (abs_nonneg e)),
    mul_le_mul_of_nonneg_left ha Real.two_pi_pos.le]

/-- **The angle falls around the centre**: along the negative rotation of a point near the
centre it falls. -/
theorem axisTurn_pos {a e : ℝ} (ha : |a| ≤ 1 / 12) (he : |e| ≤ 1 / 12) (h : a ≠ 0 ∨ e ≠ 0) :
    0 < axisTurn (a, e) (e, -a) := by
  set θ := axisAngle e with hθdef
  set s := √(1 + a ^ 2)
  set s' := √(1 + e ^ 2)
  set L := 2 * π / bandWidth with hL
  have hs : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
  have hs2 : s ≤ 1 + a ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a * a)]⟩
  have hs' : 1 ≤ s' := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg e])
  have hL0 : 0 < L := div_pos Real.two_pi_pos bandWidth_pos
  have hπ : 0 < π := Real.pi_pos
  have hL1 : L ≤ π := by
    rw [hL, div_le_iff₀ bandWidth_pos]
    nlinarith [two_le_bandWidth]
  have hθ := abs_axisAngle_le e
  rw [← hθdef] at hθ
  have hθ1 : |θ| ≤ π / 2 := hθ.trans (by nlinarith [abs_nonneg e])
  have hsgn : e * Real.sin θ = |e| * |Real.sin θ| := by
    rcases le_total 0 e with h0 | h0
    · have : 0 ≤ θ := by
        rw [hθdef, axisAngle, bandHeight]
        exact mul_nonneg Real.two_pi_pos.le
          (div_nonneg (Real.arsinh_nonneg_iff.2 h0) bandWidth_pos.le)
      rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi this
        (by linarith [(abs_le.1 hθ1).2]))]
    · have : θ ≤ 0 := by
        rw [hθdef, axisAngle, bandHeight]
        exact mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le
          (div_nonpos_of_nonpos_of_nonneg (Real.arsinh_nonpos_iff.2 h0) bandWidth_pos.le)
      rw [abs_of_nonpos h0, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le this
        (by linarith [(abs_le.1 hθ1).1]))]
      ring
  have hsin : 2 / π * |θ| ≤ |Real.sin θ| := Real.mul_abs_le_abs_sin hθ1
  have hval : axisTurn (a, e) (e, -a) =
      |e| * |Real.sin θ| / s + (axisFactor a - Real.cos θ) * (L * (a / s')) := by
    rw [axisTurn, ← hθdef, ← hsgn]
    ring
  rw [hval]
  have hcos := Real.cos_le_one θ
  rcases lt_or_ge a 0 with ha0 | ha0
  · have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    obtain ⟨a1, -⟩ := abs_le.1 ha
    have hq : axisFactor a = a + s := rfl
    -- the loss is at most the gain
    have h1 : |a| * θ ^ 2 / 2 * L ≤ 24 / 25 * (|e| * |Real.sin θ| / s) := by
      have hs3 : s ≤ 289 / 288 := by nlinarith
      have hb : |a| * θ ^ 2 / 2 * L ≤ 1 / 12 * (|θ| * (π * |e|)) / 2 * π := by
        rw [← sq_abs θ, sq]
        gcongr
      refine hb.trans ?_
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have hp3 : π ^ 3 ≤ 316 / 10 := by
        have : π ≤ 316 / 100 := by linarith [Real.pi_lt_d2]
        exact (pow_le_pow_left₀ hπ.le this 3).trans (by norm_num)
      have hkey : π ^ 2 / 24 * (289 / 288) ≤ 24 / 25 * (2 / π) := by
        rw [← mul_le_mul_iff_of_pos_right hπ, show 24 / 25 * (2 / π) * π = 48 / 25 by
          field_simp; norm_num]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hs3 (show 0 ≤ |θ| * |e| * π ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hkey (show 0 ≤ |θ| * |e| by positivity),
        mul_le_mul_of_nonneg_left hsin (show 0 ≤ 24 / 25 * |e| by positivity)]
    have h2 : 1 / 2 * a ^ 2 - |a| * θ ^ 2 / 2 ≤ (axisFactor a - Real.cos θ) * a := by
      rw [abs_of_neg ha0]
      nlinarith [mul_le_mul_of_nonpos_left hs2 ha0.le,
        mul_le_mul_of_nonpos_left hc ha0.le, mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ 1 + a)]
    have h3 : (1 / 2 * a ^ 2 - |a| * θ ^ 2 / 2) * (L / s') ≤
        (axisFactor a - Real.cos θ) * (L * (a / s')) := by
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
      ring
    have h4 : |a| * θ ^ 2 / 2 * (L / s') ≤ |a| * θ ^ 2 / 2 * L :=
      mul_le_mul_of_nonneg_left (div_le_self hL0.le hs') (by positivity)
    have h5 : 0 < 1 / 2 * a ^ 2 * (L / s') := by
      have := sq_pos_of_ne_zero ha0.ne
      positivity
    have h6 : 0 ≤ |e| * |Real.sin θ| / s := by positivity
    nlinarith
  · have hq1 : 0 ≤ axisFactor a - Real.cos θ := by
      rw [axisFactor]
      linarith
    rcases eq_or_ne e 0 with rfl | he0
    · have ha' : 0 < a := ha0.lt_of_ne (by simpa [eq_comm] using h)
      have : 0 < axisFactor a - Real.cos θ := by
        rw [axisFactor]
        linarith
      simp only [abs_zero, zero_mul, zero_div, zero_add]
      positivity
    · have hθ0 : θ ≠ 0 := by
        rw [hθdef, axisAngle, bandHeight]
        simp [bandWidth_pos.ne', he0, Real.pi_ne_zero]
      have : 0 < |Real.sin θ| := (by positivity : 0 < 2 / π * |θ|).trans_le hsin
      have := abs_pos.2 he0
      positivity

end BordismPresentation.ModularFunctor

end
