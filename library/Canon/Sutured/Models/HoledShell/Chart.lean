/-
A chart of the shell around a point of its equatorial annulus.
-/
import Canon.Sutured.Models.ShellEquator

/-!
# A chart of the shell around a point of the equator

The equatorial annulus of `Sutured.Shell` is the punctured plane, and every point of the shell off
the axis lies over the point of it with the same level and longitude.  Four times the position of
that point relative to `1`, and ten times the axial coordinate, are coordinates on the half
`0 < x` of the interior of the shell.  The vertical unit vector of these coordinates is carried
to a multiple of the field that moves the direction along the meridians and keeps the level.

## Main definitions

* `Sutured.HoledShell.chart`: the chart.
* `Sutured.HoledShell.extend`: a function of the coordinates which is constant outside the ball
  of radius two, as a function of space.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial dirCoord)

/-- The point of the plane over which a point with the coordinates `y` lies. -/
def planeOf (y : Space) : ℂ := ⟨1 + y 0 / 4, y 1 / 4⟩

/-- The point of space with the coordinates `y`. -/
def point (y : Space) : Space :=
  Real.sqrt (1 - (y 2 / 10) ^ 2) • Shell.equatorPoint (planeOf y) +
    (y 2 / 10 * (Shell.stretch (Complex.normSq (planeOf y)) *
      Real.sqrt (Complex.normSq (planeOf y)))) • EuclideanSpace.single 2 1

/-- The point of the plane over which a point of space lies. -/
def planeProj (x : Space) : ℂ :=
  Real.sqrt ((1 + level x) / (1 - level x) / (x 0 ^ 2 + x 1 ^ 2)) • (⟨x 0, x 1⟩ : ℂ)

/-- The coordinates of a point of space. -/
def coord (x : Space) : Space :=
  !₂[4 * ((planeProj x).re - 1), 4 * (planeProj x).im, 10 * axial x]

/-- The points with coordinates. -/
def domain : Set Space := {x | 0 < x 0 ∧ |level x| < 1}

/-- The coordinates of the points of `domain`. -/
def box : Set Space := {y | -4 < y 0 ∧ |y 2| < 10}

theorem isOpen_domain : IsOpen domain :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).inter
    (isOpen_lt Shell.contDiff_level.continuous.abs continuous_const)

theorem isOpen_box : IsOpen box :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.abs continuous_const)

theorem planeOf_re_pos {y : Space} (hy : y ∈ box) : 0 < (planeOf y).re := by
  show 0 < 1 + y 0 / 4
  linarith [hy.1]

theorem planeOf_ne_zero {y : Space} (hy : y ∈ box) : planeOf y ≠ 0 := fun h => by
  have := planeOf_re_pos hy
  rw [h] at this
  simp at this

theorem sq_axis_lt_one {y : Space} (hy : y ∈ box) : (y 2 / 10) ^ 2 < 1 := by
  have := abs_lt.1 hy.2
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  constructor <;> linarith

theorem point_apply (y : Space) :
    point y 0 = Real.sqrt (1 - (y 2 / 10) ^ 2) *
        (Shell.stretch (Complex.normSq (planeOf y)) * (planeOf y).re) ∧
      point y 1 = Real.sqrt (1 - (y 2 / 10) ^ 2) *
        (Shell.stretch (Complex.normSq (planeOf y)) * (planeOf y).im) ∧
      point y 2 = y 2 / 10 * (Shell.stretch (Complex.normSq (planeOf y)) *
        Real.sqrt (Complex.normSq (planeOf y))) := by
  simp [point, Shell.equatorPoint, Shell.flat_apply]

/-- The norm of a point and its parts, by its coordinates. -/
theorem norm_point {y : Space} (hy : y ∈ box) :
    ‖point y‖ = Shell.stretch (Complex.normSq (planeOf y)) *
        Real.sqrt (Complex.normSq (planeOf y)) ∧
      point y 0 ^ 2 + point y 1 ^ 2 = (1 - (y 2 / 10) ^ 2) * ‖point y‖ ^ 2 ∧
      0 < ‖point y‖ := by
  set Q := Complex.normSq (planeOf y) with hQ
  have hQpos : 0 < Q := Complex.normSq_pos.2 (planeOf_ne_zero hy)
  have hw : (planeOf y).re ^ 2 + (planeOf y).im ^ 2 = Q := by
    rw [hQ, Complex.normSq_apply]; ring
  obtain ⟨e0, e1, e2⟩ := point_apply y
  have hs := Real.sq_sqrt (sub_nonneg.2 (sq_axis_lt_one hy).le)
  have hsum : point y 0 ^ 2 + point y 1 ^ 2 =
      (1 - (y 2 / 10) ^ 2) * (Shell.stretch Q * Real.sqrt Q) ^ 2 := by
    rw [e0, e1, ← hQ, mul_pow (Shell.stretch Q) (Real.sqrt Q), Real.sq_sqrt hQpos.le]
    linear_combination (Shell.stretch Q ^ 2 * Q) * hs +
      (Real.sqrt (1 - (y 2 / 10) ^ 2) ^ 2 * Shell.stretch Q ^ 2) * hw
  have hpos : 0 < Shell.stretch Q * Real.sqrt Q :=
    mul_pos (Shell.stretch_pos hQpos) (Real.sqrt_pos.2 hQpos)
  have hn : ‖point y‖ = Shell.stretch Q * Real.sqrt Q := by
    rw [← pow_left_inj₀ (norm_nonneg _) hpos.le two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, e2, ← hQ]
    ring
  exact ⟨hn, by rw [hn]; exact hsum, hn ▸ hpos⟩

theorem axial_point {y : Space} (hy : y ∈ box) : axial (point y) = y 2 / 10 := by
  obtain ⟨h1, -, h3⟩ := norm_point hy
  rw [axial, dirCoord, (point_apply y).2.2, ← h1, mul_div_assoc, div_self h3.ne', mul_one]

/-- The level of a point is that of the point of the annulus under it. -/
theorem level_point {y : Space} (hy : y ∈ box) :
    level (point y) =
      (Complex.normSq (planeOf y) - 1) / (Complex.normSq (planeOf y) + 1) := by
  have hQ : 0 < Complex.normSq (planeOf y) := Complex.normSq_pos.2 (planeOf_ne_zero hy)
  rw [level, (norm_point hy).1, mul_pow, Real.sq_sqrt hQ.le, Shell.stretch_sq hQ,
    eq_div_iff (by linarith)]
  field_simp
  ring

theorem planeProj_point {y : Space} (hy : y ∈ box) : planeProj (point y) = planeOf y := by
  obtain ⟨hn, hsum, hpos⟩ := norm_point hy
  set Q := Complex.normSq (planeOf y) with hQ
  have hQpos : 0 < Q := Complex.normSq_pos.2 (planeOf_ne_zero hy)
  have hs : 0 < Real.sqrt (1 - (y 2 / 10) ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_axis_lt_one hy))
  have hg := Shell.stretch_pos hQpos
  have hl : (1 + level (point y)) / (1 - level (point y)) = Q := by
    rw [level_point hy, ← hQ]
    field_simp
    ring
  have hroot : Real.sqrt ((1 + level (point y)) / (1 - level (point y)) /
      (point y 0 ^ 2 + point y 1 ^ 2)) =
      (Real.sqrt (1 - (y 2 / 10) ^ 2) * Shell.stretch Q)⁻¹ := by
    rw [hl, hsum, hn, ← Real.sqrt_sq (inv_nonneg.2 (mul_pos hs hg).le)]
    congr 1
    rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt hQpos.le,
      Real.sq_sqrt (sub_nonneg.2 (sq_axis_lt_one hy).le)]
    field_simp
  rw [planeProj, hroot]
  obtain ⟨e0, e1, -⟩ := point_apply y
  generalize Real.sqrt (1 - (y 2 / 10) ^ 2) = r at hs e0 e1 ⊢
  have hne : r * Shell.stretch Q ≠ 0 := (mul_pos hs hg).ne'
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul]
    show (r * Shell.stretch Q)⁻¹ * point y 0 = _
    rw [e0, ← hQ, ← mul_assoc r, inv_mul_cancel_left₀ hne]
  · rw [Complex.real_smul, Complex.im_ofReal_mul]
    show (r * Shell.stretch Q)⁻¹ * point y 1 = _
    rw [e1, ← hQ, ← mul_assoc r, inv_mul_cancel_left₀ hne]

theorem coord_point {y : Space} (hy : y ∈ box) : coord (point y) = y := by
  ext i
  fin_cases i <;> simp [coord, planeProj_point hy, axial_point hy, planeOf] <;> ring

theorem point_mem {y : Space} (hy : y ∈ box) : point y ∈ domain := by
  have hQ : 0 < Complex.normSq (planeOf y) := Complex.normSq_pos.2 (planeOf_ne_zero hy)
  refine ⟨?_, ?_⟩
  · rw [(point_apply y).1]
    exact mul_pos (Real.sqrt_pos.2 (sub_pos.2 (sq_axis_lt_one hy)))
      (mul_pos (Shell.stretch_pos hQ) (planeOf_re_pos hy))
  · rw [level_point hy, abs_lt, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
    constructor <;> linarith

theorem ne_zero_of_mem_domain {x : Space} (hx : x ∈ domain) : x ≠ 0 := fun h => by
  have := hx.1
  simp [h] at this

theorem ratio_pos {x : Space} (hx : x ∈ domain) :
    0 < (1 + level x) / (1 - level x) / (x 0 ^ 2 + x 1 ^ 2) := by
  have := abs_lt.1 hx.2
  exact div_pos (div_pos (by linarith) (by linarith))
    (add_pos_of_pos_of_nonneg (pow_pos hx.1 2) (sq_nonneg _))

theorem coord_mem {x : Space} (hx : x ∈ domain) : coord x ∈ box := by
  have hx0 := ne_zero_of_mem_domain hx
  refine ⟨?_, ?_⟩
  · simp [coord, planeProj]
    nlinarith [mul_pos (Real.sqrt_pos.2 (ratio_pos hx)) hx.1]
  · have hz : axial x ^ 2 < 1 := by
      have h := Shell.sum_dirCoord_sq hx0
      have : 0 < dirCoord 0 x ^ 2 := pow_pos (div_pos hx.1 (norm_pos_iff.2 hx0)) 2
      nlinarith [sq_nonneg (dirCoord 1 x)]
    rw [sq_lt_one_iff_abs_lt_one] at hz
    simp [coord, abs_mul]
    linarith

theorem point_coord {x : Space} (hx : x ∈ domain) : point (coord x) = x := by
  have hx0 := ne_zero_of_mem_domain hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hl := abs_lt.1 hx.2
  have hxy : 0 < x 0 ^ 2 + x 1 ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hx.1 2) (sq_nonneg _)
  have hw : planeOf (coord x) = planeProj x := by
    apply Complex.ext <;> simp [planeOf, coord]
  have hz : coord x 2 / 10 = axial x := by simp [coord]
  set k := Real.sqrt ((1 + level x) / (1 - level x) / (x 0 ^ 2 + x 1 ^ 2)) with hk
  have hk2 : k ^ 2 = (1 + level x) / (1 - level x) / (x 0 ^ 2 + x 1 ^ 2) :=
    Real.sq_sqrt (ratio_pos hx).le
  have hkpos : 0 < k := Real.sqrt_pos.2 (ratio_pos hx)
  have hQ : Complex.normSq (planeProj x) = (1 + level x) / (1 - level x) := by
    rw [planeProj, ← hk, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
      hk2, Complex.normSq_apply, show x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2 by ring,
      div_mul_cancel₀ _ hxy.ne']
  have hQpos : 0 < (1 + level x) / (1 - level x) := div_pos (by linarith) (by linarith)
  have hgQ : Shell.stretch ((1 + level x) / (1 - level x)) *
      Real.sqrt ((1 + level x) / (1 - level x)) = ‖x‖ := by
    rw [← pow_left_inj₀ (mul_pos (Shell.stretch_pos hQpos) (Real.sqrt_pos.2 hQpos)).le hn.le
      two_ne_zero, mul_pow, Real.sq_sqrt hQpos.le, Shell.stretch_sq hQpos,
      show ‖x‖ ^ 2 = level x + 2 by rw [level]; ring]
    have h1 : 1 - level x ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hQpos.ne',
      show 3 * ((1 + level x) / (1 - level x)) + 1 = (4 + 2 * level x) / (1 - level x) by
        field_simp; ring,
      show (1 + level x) / (1 - level x) + 1 = 2 / (1 - level x) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    ring
  have hz1 : Real.sqrt (1 - axial x ^ 2) = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ := by
    rw [show Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ =
      Real.sqrt ((x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 2) by
        rw [Real.sqrt_div hxy.le, Real.sqrt_sq hn.le]]
    congr 1
    have := Shell.sum_dirCoord_sq hx0
    simp only [dirCoord, div_pow] at this ⊢
    rw [← add_div] at *
    linarith
  have hfac : Real.sqrt (1 - axial x ^ 2) *
      (Shell.stretch ((1 + level x) / (1 - level x)) * k) = 1 := by
    have hkr : k * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = Real.sqrt ((1 + level x) / (1 - level x)) := by
      rw [hk, ← Real.sqrt_mul (ratio_pos hx).le, div_mul_cancel₀ _ hxy.ne']
    rw [hz1, div_mul_eq_mul_div, div_eq_one_iff_eq hn.ne', ← hgQ, ← hkr]
    ring
  ext i
  obtain ⟨e0, e1, e2⟩ := point_apply (coord x)
  rw [hw, hQ, hz] at e0 e1 e2
  fin_cases i
  · refine e0.trans ?_
    simp [planeProj, ← hk]
    linear_combination x 0 * hfac
  · refine e1.trans ?_
    simp [planeProj, ← hk]
    linear_combination x 1 * hfac
  · refine e2.trans ?_
    rw [hgQ, axial, dirCoord, div_mul_cancel₀ _ hn.ne']
    rfl

theorem contDiffAt_coord {x : Space} (hx : x ∈ domain) : ContDiffAt ℝ ∞ coord x := by
  have hx0 := ne_zero_of_mem_domain hx
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun z : Space => z i) x := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have hl : ContDiffAt ℝ ∞ level x := Shell.contDiff_level.contDiffAt
  have hk : ContDiffAt ℝ ∞
      (fun z : Space => Real.sqrt ((1 + level z) / (1 - level z) / (z 0 ^ 2 + z 1 ^ 2))) x :=
    (((contDiffAt_const.add hl).div (contDiffAt_const.sub hl)
      (by linarith [(abs_lt.1 hx.2).2])).div (((hc 0).pow 2).add ((hc 1).pow 2))
        (add_pos_of_pos_of_nonneg (pow_pos hx.1 2) (sq_nonneg _)).ne').sqrt (ratio_pos hx).ne'
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [coord, planeProj] using contDiffAt_const.mul ((hk.mul (hc 0)).sub contDiffAt_const)
  · simpa [coord, planeProj] using contDiffAt_const.mul (hk.mul (hc 1))
  · simpa [coord] using contDiffAt_const.mul (Shell.contDiffAt_axial hx0)

theorem contDiff_planeOf : ContDiff ℝ ∞ planeOf := by
  have h : planeOf = fun y : Space => Complex.equivRealProdCLM.symm (1 + y 0 / 4, y 1 / 4) := by
    funext y
    apply Complex.ext <;> simp [planeOf]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.add ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.div_const _)).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.div_const _))

theorem contDiffAt_point {y : Space} (hy : y ∈ box) : ContDiffAt ℝ ∞ point y := by
  have hQ : 0 < Complex.normSq (planeOf y) := Complex.normSq_pos.2 (planeOf_ne_zero hy)
  have ht : ContDiffAt ℝ ∞ (fun z : Space => z 2 / 10) y :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.div_const _
  have hns : ContDiffAt ℝ ∞ (fun z : Space => Complex.normSq (planeOf z)) y := by
    simp only [Complex.normSq_apply]
    have hr := (Complex.reCLM.contDiff.comp contDiff_planeOf).contDiffAt (x := y)
    have hi := (Complex.imCLM.contDiff.comp contDiff_planeOf).contDiffAt (x := y)
    exact (hr.mul hr).add (hi.mul hi)
  have hst : ContDiffAt ℝ ∞ (fun z : Space => Shell.stretch (Complex.normSq (planeOf z))) y :=
    (((contDiffAt_const.mul hns).add contDiffAt_const).div
      ((hns.add contDiffAt_const).mul hns) (mul_pos (by linarith) hQ).ne').sqrt
      (div_pos (by linarith) (mul_pos (by linarith) hQ)).ne'
  exact (((contDiffAt_const.sub (ht.pow 2)).sqrt (sub_pos.2 (sq_axis_lt_one hy)).ne').smul
    ((Shell.contDiffAt_equatorPoint (planeOf_ne_zero hy)).comp y contDiff_planeOf.contDiffAt)).add
    ((ht.mul (hst.mul (hns.sqrt hQ.ne'))).smul contDiffAt_const)

/-- The chart. -/
def chart : OpenPartialHomeomorph Space Space where
  toFun := coord
  invFun := point
  source := domain
  target := box
  map_source' _ hx := coord_mem hx
  map_target' _ hy := point_mem hy
  left_inv' _ hx := point_coord hx
  right_inv' _ hy := coord_point hy
  open_source := isOpen_domain
  open_target := isOpen_box
  continuousOn_toFun _ hx := (contDiffAt_coord hx).continuousAt.continuousWithinAt
  continuousOn_invFun _ hy := (contDiffAt_point hy).continuousAt.continuousWithinAt

theorem fderiv_coord_comp {y : Space} (hy : y ∈ box) (v : Space) :
    fderiv ℝ coord (point y) (fderiv ℝ point y v) = v := by
  have h1 := ((contDiffAt_coord (point_mem hy)).differentiableAt (by simp)).hasFDerivAt.comp y
    ((contDiffAt_point hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (coord ∘ point) (ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq
      ((isOpen_box.eventually_mem hy).mono fun z hz => coord_point hz)
  exact congrArg (fun L => L v) (h1.unique h2)

/-- The vertical unit vector of the coordinates is carried to a multiple of the meridian field. -/
theorem fderiv_point_vertical {y : Space} (hy : y ∈ box) :
    (10 * (1 - (y 2 / 10) ^ 2)) • fderiv ℝ point y (EuclideanSpace.single 2 1) =
      ‖point y‖ • EuclideanSpace.single 2 1 - axial (point y) • point y := by
  have hs : 0 < 1 - (y 2 / 10) ^ 2 := sub_pos.2 (sq_axis_lt_one hy)
  have hroot := Real.sq_sqrt hs.le
  have hd := (contDiffAt_point hy).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single 2 (1 : ℝ))
      (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add y
  have hpl : ∀ t : ℝ, planeOf (y + t • EuclideanSpace.single 2 (1 : ℝ)) = planeOf y := fun t => by
    apply Complex.ext <;> simp [planeOf]
  set g := Shell.stretch (Complex.normSq (planeOf y)) * Real.sqrt (Complex.normSq (planeOf y))
  have hz : HasDerivAt (fun t : ℝ => (y 2 + t) / 10) (1 / 10) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 2)).div_const 10
  have h1 : HasDerivAt (fun t : ℝ => point (y + t • EuclideanSpace.single 2 (1 : ℝ)))
      ((-(y 2 / 10) / (10 * Real.sqrt (1 - (y 2 / 10) ^ 2))) • Shell.equatorPoint (planeOf y) +
        (1 / 10 * g) • EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    have hr : HasDerivAt (fun t : ℝ => Real.sqrt (1 - ((y 2 + t) / 10) ^ 2))
        (-(y 2 / 10) / (10 * Real.sqrt (1 - (y 2 / 10) ^ 2))) 0 := by
      refine (((hz.pow 2).const_sub 1).sqrt (by simpa using hs.ne')).congr_deriv ?_
      simp
      field_simp
    refine ((hr.smul_const (Shell.equatorPoint (planeOf y))).add
      ((hz.mul_const g).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · rfl
    · simp [point, hpl, g]
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [h2.unique h1, (norm_point hy).1, axial_point hy]
  ext i
  obtain ⟨e0, e1, e2⟩ := point_apply y
  generalize Real.sqrt (1 - (y 2 / 10) ^ 2) = r at e0 e1 hroot ⊢
  have hr : r ≠ 0 := fun h => by rw [h] at hroot; nlinarith
  fin_cases i
  · simp [Shell.equatorPoint, Shell.flat_apply, e0]
    field_simp
    linear_combination (100 : ℝ) * (y 2 * Shell.stretch (Complex.normSq (planeOf y)) * (planeOf y).re) * hroot
  · simp [Shell.equatorPoint, Shell.flat_apply, e1]
    field_simp
    linear_combination (100 : ℝ) * (y 2 * Shell.stretch (Complex.normSq (planeOf y)) * (planeOf y).im) * hroot
  · simp [Shell.equatorPoint, Shell.flat_apply, e2, g]
    ring

/-- A function of the coordinates, continued by the value `c` to the points of space without
coordinates in the ball of radius three. -/
def extend {E : Type*} (Φ : Space → E) (c : E) (x : Space) : E :=
  haveI := Classical.propDecidable (x ∈ point '' Metric.closedBall 0 3)
  if x ∈ point '' Metric.closedBall 0 3 then Φ (coord x) else c

theorem closedBall_subset_box : Metric.closedBall (0 : Space) 3 ⊆ box := fun y hy => by
  have h := fun i => (PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.1 hy)
  simp only [Real.norm_eq_abs] at h
  exact ⟨by linarith [(abs_le.1 (h 0)).1], (h 2).trans_lt (by norm_num)⟩

theorem extend_point {E : Type*} {Φ : Space → E} {c : E} (hΦ : ∀ y, 2 ≤ ‖y‖ → Φ y = c)
    {y : Space} (hy : y ∈ box) : extend Φ c (point y) = Φ y := by
  unfold extend
  split_ifs with h
  · rw [coord_point hy]
  · refine (hΦ y ?_).symm
    by_contra hn
    exact h ⟨y, mem_closedBall_zero_iff.2 (by linarith [not_le.1 hn]), rfl⟩

theorem extend_of_mem {E : Type*} {Φ : Space → E} {c : E} (hΦ : ∀ y, 2 ≤ ‖y‖ → Φ y = c)
    {x : Space} (hx : x ∈ domain) : extend Φ c x = Φ (coord x) := by
  conv_lhs => rw [← point_coord hx]
  exact extend_point hΦ (coord_mem hx)

theorem extend_eq_of_far {E : Type*} {Φ : Space → E} {c : E} (hΦ : ∀ y, 2 ≤ ‖y‖ → Φ y = c)
    {x : Space} (hx : x ∈ domain → 2 ≤ ‖coord x‖) : extend Φ c x = c := by
  by_cases h : x ∈ domain
  · rw [extend_of_mem hΦ h]
    exact hΦ _ (hx h)
  · refine if_neg ?_
    rintro ⟨y, hy, rfl⟩
    exact h (point_mem (closedBall_subset_box hy))

theorem isClosed_image_closedBall : IsClosed (point '' Metric.closedBall (0 : Space) 3) :=
  ((isCompact_closedBall 0 3).image_of_continuousOn fun _ hy =>
    (contDiffAt_point (closedBall_subset_box hy)).continuousAt.continuousWithinAt).isClosed

theorem contDiffAt_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : Space → E}
    {c : E} (hΦ : ∀ y, 2 ≤ ‖y‖ → Φ y = c) (x : Space)
    (hs : x ∈ domain → ContDiffAt ℝ ∞ Φ (coord x)) : ContDiffAt ℝ ∞ (extend Φ c) x := by
  by_cases hx : x ∈ domain
  · exact ((hs hx).comp x (contDiffAt_coord hx)).congr_of_eventuallyEq
      ((isOpen_domain.eventually_mem hx).mono fun z hz => extend_of_mem hΦ hz)
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    have hnot : x ∉ point '' Metric.closedBall (0 : Space) 3 := fun ⟨y, hy, h⟩ =>
      hx (h ▸ point_mem (closedBall_subset_box hy))
    filter_upwards [isClosed_image_closedBall.isOpen_compl.mem_nhds hnot] with z hz
    exact if_neg hz

end Sutured.HoledShell
