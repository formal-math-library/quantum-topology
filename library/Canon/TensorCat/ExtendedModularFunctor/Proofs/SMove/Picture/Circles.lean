/-
The two circles in the middle of the picture of the S-move.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The middle of the picture

At the distance `r` from the centre of the chart the core circle of the first half passes through
the directions `(0, -r / 2, ±a)`, `a ^ 2 = 1 - (r / 2) ^ 2`, and that of the second through
`(±b, -1 / r, 0)`, `b ^ 2 = 1 - (1 / r) ^ 2`; they meet the same latitude at `r = √2`.  The turn
about the vertical axis is at most a quarter of a half turn on the first circle and at least as
much on the second, so `X`, `Y` stay left of `Y'`, `X'`, `X` passes in front of `Y` and `Y'` in
front of `X'`.

## Main definitions

* `BordismPresentation.ModularFunctor.crossingTurn`: the turn in the middle, in quarter turns.
* `BordismPresentation.ModularFunctor.slabSlope`: the stereographic coordinate to the right.

## Main results

* `BordismPresentation.ModularFunctor.crossingTurn_first_le`, `half_le_crossingTurn_second`.
* `BordismPresentation.ModularFunctor.slabSlope_left_lt_right`,
  `slabSlope_inner_iff`, `slabSlope_outer_iff`.
-/

open Set Real RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The logarithm of the distance from the centre at which the circles cross. -/
def crossingHeight : ℝ :=
  Real.log 2 / 2

/-- The step of the turn in the height. -/
def crossingStep (h : ℝ) : ℝ :=
  smoothStep (crossingHeight - 1 / 10) (crossingHeight + 1 / 10) h

/-- The switch between the two circles in the latitude. -/
def crossingSwitch (y : ℝ) : ℝ :=
  1 - smoothStep (-(1 / √2) - 1 / 25) (-(1 / √2) + 1 / 25) y

/-- The turn in the middle, in quarter turns, at the height `h` and the latitude `y`. -/
def crossingTurn (h y : ℝ) : ℝ :=
  crossingStep h + crossingSwitch y * (1 - 2 * crossingStep h)

theorem crossingTurn_mem (h y : ℝ) : crossingTurn h y ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothStep_nonneg (crossingHeight - 1 / 10) (crossingHeight + 1 / 10) h
  have h1 := smoothStep_le_one (crossingHeight - 1 / 10) (crossingHeight + 1 / 10) h
  have k0 := smoothStep_nonneg (-(1 / √2) - 1 / 25) (-(1 / √2) + 1 / 25) y
  have k1 := smoothStep_le_one (-(1 / √2) - 1 / 25) (-(1 / √2) + 1 / 25) y
  rw [crossingTurn, crossingStep, crossingSwitch]
  constructor <;> nlinarith [mul_nonneg h0 k0, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 k1),
    mul_nonneg h0 (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h1) k0]

theorem crossingStep_le_half {h : ℝ} (hh : h ≤ crossingHeight) : crossingStep h ≤ 1 / 2 := by
  rw [crossingStep, ← smoothStep_midpoint (show crossingHeight - 1 / 10 < crossingHeight + 1 / 10
    by linarith)]
  exact monotone_smoothStep (by linarith) (by linarith)

theorem half_le_crossingStep {h : ℝ} (hh : crossingHeight ≤ h) : 1 / 2 ≤ crossingStep h := by
  rw [crossingStep, ← smoothStep_midpoint (show crossingHeight - 1 / 10 < crossingHeight + 1 / 10
    by linarith)]
  exact monotone_smoothStep (by linarith) (by linarith)

theorem half_le_crossingSwitch {y : ℝ} (hy : y ≤ -(1 / √2)) : 1 / 2 ≤ crossingSwitch y := by
  have hlt : -(1 / √2) - 1 / 25 < -(1 / √2) + 1 / 25 := by linarith
  rw [crossingSwitch, le_sub_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← smoothStep_midpoint hlt]
  exact monotone_smoothStep hlt (by linarith)

theorem crossingSwitch_le_half {y : ℝ} (hy : -(1 / √2) ≤ y) : crossingSwitch y ≤ 1 / 2 := by
  have hlt : -(1 / √2) - 1 / 25 < -(1 / √2) + 1 / 25 := by linarith
  rw [crossingSwitch, sub_le_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← smoothStep_midpoint hlt]
  exact monotone_smoothStep hlt (by linarith)

theorem exp_crossingHeight : Real.exp crossingHeight = √2 := by
  rw [crossingHeight, ← Real.log_sqrt zero_le_two, Real.exp_log (by positivity)]

/-- On the first circle the turn is at most half a quarter. -/
theorem crossingTurn_first_le (h : ℝ) : crossingTurn h (-(Real.exp h / 2)) ≤ 1 / 2 := by
  have hs : (√2) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have he : (1 : ℝ) / √2 = √2 / 2 := by field_simp; linarith
  rcases le_total h crossingHeight with hh | hh
  · have hk := crossingSwitch_le_half (y := -(Real.exp h / 2)) (by
      rw [he]
      linarith [exp_crossingHeight ▸ Real.exp_le_exp.2 hh])
    rw [crossingTurn]
    nlinarith [crossingStep_le_half hh]
  · have hk := half_le_crossingSwitch (y := -(Real.exp h / 2)) (by
      rw [he]
      linarith [exp_crossingHeight ▸ Real.exp_le_exp.2 hh])
    rw [crossingTurn]
    nlinarith [half_le_crossingStep hh]

/-- On the second circle it is at least half a quarter. -/
theorem half_le_crossingTurn_second (h : ℝ) :
    1 / 2 ≤ crossingTurn h (-(Real.exp h)⁻¹) := by
  have he : (1 : ℝ) / √2 = (Real.exp crossingHeight)⁻¹ := by rw [exp_crossingHeight, one_div]
  rcases le_total h crossingHeight with hh | hh
  · have hk := half_le_crossingSwitch (y := -(Real.exp h)⁻¹) (by
      rw [he]
      linarith [inv_anti₀ (Real.exp_pos h) (Real.exp_le_exp.2 hh)])
    rw [crossingTurn]
    nlinarith [crossingStep_le_half hh]
  · have hk := crossingSwitch_le_half (y := -(Real.exp h)⁻¹) (by
      rw [he]
      linarith [inv_anti₀ (Real.exp_pos crossingHeight) (Real.exp_le_exp.2 hh)])
    rw [crossingTurn]
    nlinarith [half_le_crossingStep hh]

theorem exp_tenth_bounds : Real.exp (-(1 / 10)) ≤ 10 / 11 ∧ 11 / 10 ≤ Real.exp (1 / 10) := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]⟩
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.add_one_le_exp (1 / 10 : ℝ)]

/-- Below the crossings the first circle is in its plane and the second turned a quarter into
it. -/
theorem crossingTurn_of_le {h : ℝ} (hh : h ≤ crossingHeight - 1 / 10) :
    crossingTurn h (-(Real.exp h / 2)) = 0 ∧ crossingTurn h (-(Real.exp h)⁻¹) = 1 := by
  have hs : (√2) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2 : 141 / 100 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2' : √2 ≤ 142 / 100 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hu : (1 : ℝ) / √2 = √2 / 2 := by field_simp; linarith
  have hl : Real.exp h ≤ √2 * (10 / 11) := by
    refine (Real.exp_le_exp.2 hh).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, exp_crossingHeight]
    exact mul_le_mul_of_nonneg_left exp_tenth_bounds.1 (by positivity)
  have hpos := Real.exp_pos h
  have hi : 1 / √2 + 1 / 25 ≤ (Real.exp h)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hpos, hu]
    refine hl.trans ?_
    rw [le_inv_comm₀ (by positivity) (by positivity), mul_inv, ← one_div, ← one_div, hu]
    norm_num
    linarith
  simp only [crossingTurn, crossingStep, crossingSwitch,
    smoothStep_of_le (show crossingHeight - 1 / 10 < crossingHeight + 1 / 10 by linarith) hh]
  constructor
  · rw [smoothStep_of_ge (by linarith) (by rw [hu]; linarith)]
    ring
  · rw [smoothStep_of_le (by linarith) (by linarith)]
    ring

/-- Above the crossings they are in their planes again, the first after no turn. -/
theorem crossingTurn_of_ge {h : ℝ} (hh : crossingHeight + 1 / 10 ≤ h) :
    crossingTurn h (-(Real.exp h / 2)) = 0 ∧ crossingTurn h (-(Real.exp h)⁻¹) = 1 := by
  have hs : (√2) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2 : 141 / 100 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : (1 : ℝ) / √2 = √2 / 2 := by field_simp; linarith
  have hl : √2 * (11 / 10) ≤ Real.exp h := by
    refine le_trans ?_ (Real.exp_le_exp.2 hh)
    rw [Real.exp_add, exp_crossingHeight]
    exact mul_le_mul_of_nonneg_left exp_tenth_bounds.2 (by positivity)
  have hi : (Real.exp h)⁻¹ ≤ 1 / √2 * (10 / 11) := by
    refine (inv_anti₀ (by positivity) hl).trans_eq ?_
    field_simp
  simp only [crossingTurn, crossingStep, crossingSwitch,
    smoothStep_of_ge (show crossingHeight - 1 / 10 < crossingHeight + 1 / 10 by linarith) hh]
  constructor
  · rw [smoothStep_of_le (by linarith) (by rw [hu]; linarith)]
    ring
  · rw [smoothStep_of_ge (by linarith) (by rw [hu] at *; linarith)]
    ring

/-- The stereographic coordinate to the right of a direction with the latitude `y` and the turned
depth `z`. -/
def slabSlope (y z : ℝ) : ℝ :=
  (z - y) / (√2 - y - z)

theorem slabSlope_eq (y z : ℝ) : slabSlope y z = (-y + z) / √2 / (1 - (y + z) / √2) := by
  have h : (√2 : ℝ) ≠ 0 := by positivity
  rw [slabSlope, div_div, mul_sub, mul_one, mul_div_cancel₀ _ h]
  ring

theorem slabDen_pos {y z : ℝ} (hy : y ≤ 0) (hz : z ≤ 1) : 0 < √2 - y - z := by
  have := Real.one_lt_sqrt_two
  linarith

theorem slabSlope_lt_iff {y z y' z' : ℝ} (hy : y ≤ 0) (hz : z ≤ 1) (hy' : y' ≤ 0) (hz' : z' ≤ 1) :
    slabSlope y z < slabSlope y' z' ↔
      √2 * (y' - y) + z * (√2 - 2 * y') - z' * (√2 - 2 * y) < 0 := by
  rw [slabSlope, slabSlope, div_lt_div_iff₀ (slabDen_pos hy hz) (slabDen_pos hy' hz'), ← sub_neg]
  ring_nf

/-- The straight ribbon is left of the circles. -/
theorem slabSlope_axis_lt {y z : ℝ} (hy : y ≤ 0) (hz : z ≤ 1) :
    slabSlope 1 0 < slabSlope y z := by
  have h2 := Real.one_lt_sqrt_two
  have hs : (√2) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [slabSlope, slabSlope, div_lt_div_iff₀ (by linarith) (slabDen_pos hy hz)]
  nlinarith

theorem slabSlope_lt_of_depth_lt {y z z' : ℝ} (hy : y ≤ 0) (hz : z < z') (hz' : z' ≤ 1) :
    slabSlope y z < slabSlope y z' := by
  rw [slabSlope_lt_iff hy (by linarith) hy hz']
  have := Real.one_lt_sqrt_two
  nlinarith

section Circles

variable {r a b : ℝ}

/-- The latitudes differ by less than the depths keep apart: in the range of the middle, of two
points of the two circles turned to the two sides the left one stays left. -/
theorem slabSlope_left_lt_right (hr : 1 ≤ r) (hr' : r ^ 2 ≤ 31 / 10) (ha : 0 ≤ a)
    (ha' : a ^ 2 = 1 - (r / 2) ^ 2) (hb : 0 ≤ b) (hb' : b ^ 2 = 1 - (1 / r) ^ 2)
    {c s : ℝ} (hc : √2 / 2 ≤ c) (hc' : c ≤ 1) (hs : √2 / 2 ≤ s) (hs' : s ≤ 1)
    (hr₁ : 13 / 10 ≤ r ^ 2) :
    slabSlope (-(r / 2)) (-(c * a)) < slabSlope (-(1 / r)) (s * b) ∧
      slabSlope (-(1 / r)) (-(s * b)) < slabSlope (-(r / 2)) (c * a) := by
  have h0 : 0 < r := by linarith
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have h2 := Real.one_lt_sqrt_two
  have h2' : √2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hi : 0 < 1 / r := by positivity
  have hir : r * (1 / r) = 1 := by field_simp
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hca : c * a ≤ 1 := mul_le_one₀ hc' ha ha1
  have hsb : s * b ≤ 1 := mul_le_one₀ hs' hb hb1
  have hca' : √2 / 2 * a ≤ c * a := mul_le_mul_of_nonneg_right hc ha
  have hsb' : √2 / 2 * b ≤ s * b := mul_le_mul_of_nonneg_right hs hb
  have hra : r ≤ 1761 / 1000 := by nlinarith
  have hra' : 114 / 100 ≤ r := by nlinarith
  have hal : 47 / 100 ≤ a := by
    by_contra hn
    nlinarith [pow_le_pow_left₀ h0.le hra 2, pow_lt_pow_left₀ (not_le.1 hn) ha two_ne_zero]
  have hil : 1 / r ≤ 878 / 1000 := by rw [div_le_iff₀ h0]; linarith
  have hiu : 567 / 1000 ≤ 1 / r := by rw [le_div_iff₀ h0]; linarith
  have hbl : 47 / 100 ≤ b := by
    by_contra hn
    nlinarith [pow_le_pow_left₀ hi.le hil 2, pow_lt_pow_left₀ (not_le.1 hn) hb two_ne_zero]
  have key : |r / 2 - 1 / r| < √2 / 2 * (a + b) := by
    have : 47 / 100 ≤ √2 / 2 * (a + b) := by nlinarith
    rw [abs_lt]
    constructor <;> linarith
  have n1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c) ha) hi.le
  have n4 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ s) hb) h0.le
  obtain ⟨k1, k2⟩ := abs_lt.1 key
  have hsum : √2 / 2 * (a + b) ≤ c * a + s * b := by linarith
  have m1 := mul_lt_mul_of_pos_left (k2.trans_le hsum) (show 0 < √2 by linarith)
  have m2 := mul_lt_mul_of_pos_left ((neg_lt.1 k1).trans_le hsum) (show 0 < √2 by linarith)
  constructor
  · rw [slabSlope_lt_iff (by linarith) (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) ha])
      (by linarith) hsb]
    linear_combination m1 + 2 * n1 + n4
  · rw [slabSlope_lt_iff (by linarith) (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) hb])
      (by linarith) hca]
    linear_combination m2 + 2 * n1 + n4

/-- Of the two left points in the plane the point of the first circle is left below the
crossing and right above it. -/
theorem slabSlope_inner_iff (hr : 1 ≤ r) (ha : 0 ≤ a)
    (ha' : a ^ 2 = 1 - (r / 2) ^ 2) (hb : 0 ≤ b) (hb' : b ^ 2 = 1 - (1 / r) ^ 2) :
    (slabSlope (-(r / 2)) (-a) < slabSlope (-(1 / r)) (-b) ↔ r ^ 2 < 2) ∧
      (slabSlope (-(1 / r)) (-b) < slabSlope (-(r / 2)) (-a) ↔ 2 < r ^ 2) := by
  have h0 : 0 < r := by linarith
  have hir : r * (1 / r) = 1 := by field_simp
  have hy : -(r / 2) ≤ 0 := by linarith
  have hy' : -(1 / r) ≤ 0 := by linarith [show 0 < 1 / r by positivity]
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have h2 := Real.one_lt_sqrt_two
  rw [slabSlope_lt_iff hy (by linarith) hy' (by linarith),
    slabSlope_lt_iff hy' (by linarith) hy (by linarith)]
  set i := 1 / r with hi
  set e := √2 * (r / 2 - i) + -a * (√2 + 2 * i) - -b * (√2 + r) with he
  have lt : r ^ 2 < 2 → e < 0 := fun h => by
    have h1 : r / 2 < i := by nlinarith
    have h3 : b < a := by nlinarith
    have h4 : b * (√2 + r) ≤ a * (√2 + 2 * i) :=
      mul_le_mul h3.le (by linarith) (by linarith) ha
    rw [he]
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < √2)]
  have gt : 2 < r ^ 2 → 0 < e := fun h => by
    have h1 : i < r / 2 := by nlinarith
    have h3 : a < b := by nlinarith
    have h4 : a * (√2 + 2 * i) ≤ b * (√2 + r) :=
      mul_le_mul h3.le (by linarith) (by nlinarith) hb
    rw [he]
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < √2)]
  have eq : r ^ 2 = 2 → e = 0 := fun h => by
    have h1 : r / 2 = i := by nlinarith
    have h3 : a = b := by nlinarith
    rw [he, h3, ← h1]
    ring
  constructor
  · constructor
    · intro h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h' | h'
      · nlinarith [gt h']
      · nlinarith [eq h'.symm]
    · intro h
      nlinarith [lt h]
  · constructor
    · intro h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h' | h'
      · nlinarith [lt h']
      · nlinarith [eq h']
    · intro h
      nlinarith [gt h]

/-- Of the two right points in the plane the point of the second circle is left below the
crossing and right above it. -/
theorem slabSlope_outer_iff (hr : 1 ≤ r) (ha : 0 ≤ a)
    (ha' : a ^ 2 = 1 - (r / 2) ^ 2) (hb : 0 ≤ b) (hb' : b ^ 2 = 1 - (1 / r) ^ 2) :
    (slabSlope (-(1 / r)) b < slabSlope (-(r / 2)) a ↔ r ^ 2 < 2) ∧
      (slabSlope (-(r / 2)) a < slabSlope (-(1 / r)) b ↔ 2 < r ^ 2) := by
  have h0 : 0 < r := by linarith
  have hir : r * (1 / r) = 1 := by field_simp
  have hy : -(r / 2) ≤ 0 := by linarith
  have hy' : -(1 / r) ≤ 0 := by linarith [show 0 < 1 / r by positivity]
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have h2 := Real.one_lt_sqrt_two
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  rw [slabSlope_lt_iff hy' hb1 hy ha1, slabSlope_lt_iff hy ha1 hy' hb1]
  set i := 1 / r with hi
  have hab : a + b ≤ √2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (r / 2 - i)]
  have hui : √2 ≤ r / 2 + i := by nlinarith [sq_nonneg (r / 2 - i)]
  have hdiff : (a - b) * (a + b) = (i - r / 2) * (r / 2 + i) := by linear_combination ha' - hb'
  set e := √2 * (i - r / 2) + b * (√2 + r) - a * (√2 + 2 * i) with he
  have hab' : 0 < a + b := by
    by_contra hn
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    nlinarith
  have lt : r ^ 2 < 2 → e < 0 := fun h => by
    have h1 : r / 2 < i := by
      rw [hi, lt_div_iff₀ h0]
      linarith [sq r]
    have h5 : i - r / 2 ≤ a - b := le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left (hab.trans hui) (by linarith)).trans hdiff.ge) hab'
    have h6 : b * r ≤ b * (2 * i) := mul_le_mul_of_nonneg_left (by linarith) hb
    have h7 : b * (2 * i) < a * (2 * i) := mul_lt_mul_of_pos_right
      (sub_pos.1 (lt_of_lt_of_le (sub_pos.2 h1) h5)) (mul_pos two_pos (by positivity))
    rw [he]
    linear_combination mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg 2) + h6 + h7
  have gt : 2 < r ^ 2 → 0 < e := fun h => by
    have h1 : i < r / 2 := by
      rw [hi, div_lt_iff₀ h0]
      linarith [sq r]
    have h5 : r / 2 - i ≤ b - a := le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left (hab.trans hui) (by linarith)).trans_eq
        (by linear_combination hdiff)) hab'
    have h6 : a * (2 * i) ≤ a * r := mul_le_mul_of_nonneg_left (by linarith) ha
    have h7 : a * r < b * r := mul_lt_mul_of_pos_right
      (sub_pos.1 (lt_of_lt_of_le (sub_pos.2 h1) h5)) h0
    rw [he]
    linear_combination mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg 2) + h6 + h7
  have eq : r ^ 2 = 2 → e = 0 := fun h => by
    have h1 : r / 2 = i := by
      rw [hi, eq_div_iff h0.ne']
      linear_combination h / 2
    have h3 : a = b := by
      rw [h1, sub_self, zero_mul, mul_eq_zero] at hdiff
      exact sub_eq_zero.1 (hdiff.resolve_right hab'.ne')
    rw [he, h3, ← h1]
    ring
  constructor
  · constructor
    · intro h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h' | h'
      · nlinarith [gt h']
      · nlinarith [eq h'.symm]
    · intro h
      nlinarith [lt h]
  · constructor
    · intro h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h' | h'
      · nlinarith [lt h']
      · nlinarith [eq h']
    · intro h
      nlinarith [gt h]

/-- The places of the slope `0` and `1`: half of and three quarters of the width of the slab. -/
theorem slabSlope_pos_iff {y z : ℝ} (hy : y ≤ 0) (hz : z ≤ 1) :
    (0 < slabSlope y z ↔ y < z) ∧ (slabSlope y z < 1 ↔ z < √2 / 2) := by
  have hd := slabDen_pos hy hz
  refine ⟨by rw [slabSlope, div_pos_iff_of_pos_right hd, sub_pos], ?_⟩
  rw [slabSlope, div_lt_one hd]
  constructor <;> intro h <;> linarith

end Circles

section Places

/-- The stereographic coordinate to the front of a turned direction `(x, y, z)`. -/
def frontSlope (x y z : ℝ) : ℝ :=
  √2 * x / (√2 - y - z)

/-- The depth of the first circle at the height `h`. -/
def firstDepth (h : ℝ) : ℝ :=
  √(1 - (Real.exp h / 2) ^ 2)

/-- The depth of the second circle at the height `h`. -/
def secondDepth (h : ℝ) : ℝ :=
  √(1 - (1 / Real.exp h) ^ 2)

/-- The coordinates of a point of the first circle at the height `h`, on the side `σ`. -/
def firstPlace (σ h : ℝ) : ℝ × ℝ :=
  let φ := Real.pi / 2 * crossingTurn h (-(Real.exp h / 2))
  (frontSlope (-(Real.sin φ * (σ * firstDepth h))) (-(Real.exp h / 2))
      (Real.cos φ * (σ * firstDepth h)),
    slabSlope (-(Real.exp h / 2)) (Real.cos φ * (σ * firstDepth h)))

/-- The coordinates of a point of the second circle at the height `h`, on the side `σ`. -/
def secondPlace (σ h : ℝ) : ℝ × ℝ :=
  let φ := Real.pi / 2 * crossingTurn h (-(1 / Real.exp h))
  (frontSlope (Real.cos φ * (σ * secondDepth h)) (-(1 / Real.exp h))
      (Real.sin φ * (σ * secondDepth h)),
    slabSlope (-(1 / Real.exp h)) (Real.sin φ * (σ * secondDepth h)))

/-- The five ribbons `V`, `X`, `Y`, `Y'`, `X'` in the middle. -/
def middlePlace (i : Fin 5) (h : ℝ) : ℝ × ℝ :=
  ![((0 : ℝ), slabSlope 1 0), firstPlace (-1) h, secondPlace (-1) h, secondPlace 1 h,
    firstPlace 1 h] i

theorem cos_quarter_ge {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    √2 / 2 ≤ Real.cos (Real.pi / 2 * t) ∧ 0 ≤ Real.sin (Real.pi / 2 * t) := by
  have := Real.pi_pos
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)⟩
  rw [← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)

theorem sin_quarter_ge {t : ℝ} (ht : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    √2 / 2 ≤ Real.sin (Real.pi / 2 * t) ∧ 0 ≤ Real.cos (Real.pi / 2 * t) := by
  have := Real.pi_pos
  refine ⟨?_, Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩⟩
  rw [← Real.sin_pi_div_four]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)

theorem exp_middle {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) :
    13 / 10 ≤ Real.exp h ^ 2 ∧ Real.exp h ^ 2 ≤ 31 / 10 ∧ 1 ≤ Real.exp h ∧ Real.exp h < 2 := by
  have e : Real.exp h ^ 2 = Real.exp (h + h) := by rw [Real.exp_add, sq]
  have h1 : (13 : ℝ) / 10 ≤ Real.exp (h + h) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (7 / 25 : ℝ) ≤ h + h by linarith [hh.1]))
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
    norm_num
  have h2 : Real.exp (h + h) ≤ 31 / 10 := by
    refine (Real.exp_le_exp.2 (show h + h ≤ 1 + 3 / 25 by linarith [hh.2])).trans ?_
    rw [Real.exp_add]
    have h3 := Real.exp_bound_div_one_sub_of_interval (x := (3 / 25 : ℝ)) (by norm_num)
      (by norm_num)
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (3 / 25 : ℝ)]
  rw [e]
  exact ⟨h1, h2, by linarith [Real.one_le_exp (show 0 ≤ h by linarith [hh.1])],
    by nlinarith [Real.exp_pos h]⟩

theorem depth_spec {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) :
    (0 < firstDepth h ∧ firstDepth h ≤ 1 ∧ firstDepth h ^ 2 = 1 - (Real.exp h / 2) ^ 2) ∧
      (0 < secondDepth h ∧ secondDepth h ≤ 1 ∧
        secondDepth h ^ 2 = 1 - (1 / Real.exp h) ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := exp_middle hh
  have hi : (1 / Real.exp h) ^ 2 < 1 := by
    rw [div_pow, one_pow, div_lt_one (by positivity)]
    linarith
  have ha : (Real.exp h / 2) ^ 2 < 1 := by linarith [div_pow (Real.exp h) 2 2]
  refine ⟨⟨Real.sqrt_pos.2 (sub_pos.2 ha), (Real.sqrt_le_iff).2 ⟨zero_le_one, ?_⟩,
    Real.sq_sqrt (sub_pos.2 ha).le⟩, Real.sqrt_pos.2 (sub_pos.2 hi),
    (Real.sqrt_le_iff).2 ⟨zero_le_one, ?_⟩, Real.sq_sqrt (sub_pos.2 hi).le⟩
  · linarith [sq_nonneg (Real.exp h / 2)]
  · linarith [sq_nonneg (1 / Real.exp h)]

/-- The sides in depth and in front of the middle ribbons. -/
theorem middlePlace_signs {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) :
    0 ≤ (firstPlace (-1) h).1 ∧ (secondPlace (-1) h).1 ≤ 0 ∧
      0 ≤ (secondPlace 1 h).1 ∧ (firstPlace 1 h).1 ≤ 0 := by
  obtain ⟨-, -, h1, h4⟩ := exp_middle hh
  obtain ⟨⟨ha, ha1, -⟩, hb, hb1, -⟩ := depth_spec hh
  obtain ⟨hc, hs⟩ := cos_quarter_ge (crossingTurn_mem _ _).1 (crossingTurn_first_le h)
  obtain ⟨hs', hc'⟩ := sin_quarter_ge (half_le_crossingTurn_second h) (crossingTurn_mem _ _).2
  have hy : -(Real.exp h / 2) ≤ 0 := by linarith
  have hy' : -(1 / Real.exp h) ≤ 0 := by
    have := Real.exp_pos h
    linarith [show 0 < 1 / Real.exp h by positivity]
  simp only [firstPlace, secondPlace, frontSlope, one_div (Real.exp h), neg_one_mul, one_mul,
    mul_neg, neg_neg] at *
  have hc1 := Real.cos_le_one (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2)))
  have hs1 := Real.sin_le_one (Real.pi / 2 * crossingTurn h (-(Real.exp h)⁻¹))
  have h2 := Real.one_lt_sqrt_two
  have hca := mul_le_one₀ hc1 ha.le ha1
  have hsb := mul_le_one₀ hs1 hb.le hb1
  have hca0 := mul_nonneg (show 0 ≤ _ by linarith : 0 ≤ Real.cos (Real.pi / 2 *
    crossingTurn h (-(Real.exp h / 2)))) ha.le
  have hsb0 := mul_nonneg (show 0 ≤ _ by linarith : 0 ≤ Real.sin (Real.pi / 2 *
    crossingTurn h (-(Real.exp h)⁻¹))) hb.le
  have h0 := Real.sqrt_nonneg 2
  exact ⟨div_nonneg (mul_nonneg h0 (mul_nonneg hs ha.le)) (slabDen_pos hy (by linarith)).le,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg h0 (mul_nonneg hc' hb.le)))
      (slabDen_pos hy' (by linarith)).le,
    div_nonneg (mul_nonneg h0 (mul_nonneg hc' hb.le)) (slabDen_pos hy' hsb).le,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg h0 (mul_nonneg hs ha.le)))
      (slabDen_pos hy hca).le⟩

/-- **`X` and `Y` stay left of `Y'` and `X'`, and `V` left of all.** -/
theorem middlePlace_separated {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) :
    (slabSlope 1 0 < (firstPlace (-1) h).2 ∧ slabSlope 1 0 < (secondPlace (-1) h).2) ∧
      (firstPlace (-1) h).2 < (secondPlace 1 h).2 ∧ (firstPlace (-1) h).2 < (firstPlace 1 h).2 ∧
      (secondPlace (-1) h).2 < (secondPlace 1 h).2 ∧
      (secondPlace (-1) h).2 < (firstPlace 1 h).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := exp_middle hh
  obtain ⟨⟨ha, ha1, ha'⟩, hb, hb1, hb'⟩ := depth_spec hh
  have hz := crossingTurn_first_le h
  obtain ⟨hc, -⟩ := cos_quarter_ge (crossingTurn_mem _ _).1 hz
  obtain ⟨hs, -⟩ := sin_quarter_ge (half_le_crossingTurn_second h) (crossingTurn_mem _ _).2
  have hy : -(Real.exp h / 2) ≤ 0 := by linarith
  have hy' : -(1 / Real.exp h) ≤ 0 := by
    have := Real.exp_pos h
    linarith [show 0 < 1 / Real.exp h by positivity]
  simp only [← one_div (Real.exp h)] at hs
  simp only [firstPlace, secondPlace]
  have hc1 := Real.cos_le_one (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2)))
  have hs1 := Real.sin_le_one (Real.pi / 2 * crossingTurn h (-(1 / Real.exp h)))
  have hsqrt := Real.one_lt_sqrt_two
  have hca := mul_le_one₀ hc1 ha.le ha1
  have hsb := mul_le_one₀ hs1 hb.le hb1
  set c := Real.cos (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2)))
  set s := Real.sin (Real.pi / 2 * crossingTurn h (-(1 / Real.exp h)))
  have hca0 : 0 < c * firstDepth h := mul_pos (by linarith) ha
  have hsb0 : 0 < s * secondDepth h := mul_pos (by linarith) hb
  obtain ⟨k1, k2⟩ := slabSlope_left_lt_right h3 h2 ha.le ha' hb.le hb' hc hc1 hs hs1 h1
  simp only [neg_one_mul, one_mul, mul_neg]
  exact ⟨⟨slabSlope_axis_lt hy (by linarith), slabSlope_axis_lt hy' (by linarith)⟩, k1,
    slabSlope_lt_of_depth_lt hy (by linarith) hca, slabSlope_lt_of_depth_lt hy' (by linarith) hsb,
    k2⟩

/-- The two ribbons of the first circle are flat only off the crossing. -/
theorem crossingTurn_eq_half {h : ℝ} (hr : Real.exp h ^ 2 = 2) :
    crossingTurn h (-(Real.exp h / 2)) = 1 / 2 := by
  have hh : h = crossingHeight := Real.exp_eq_exp.1 (by
    rw [exp_crossingHeight, ← hr, Real.sqrt_sq (Real.exp_pos h).le])
  have hy : -(Real.exp h / 2) = -(1 / √2) := by
    rw [hh, exp_crossingHeight]
    field_simp
    linarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  rw [crossingTurn, hy, le_antisymm (crossingSwitch_le_half le_rfl) (half_le_crossingSwitch le_rfl)]
  ring

/-- Where both ribbons of a pair are in the plane they are apart. -/
theorem flat_pair_ne {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25))
    (hp : crossingTurn h (-(Real.exp h / 2)) = 0)
    (hq : crossingTurn h (-(1 / Real.exp h)) = 1) :
    (firstPlace (-1) h).2 ≠ (secondPlace (-1) h).2 ∧
      (secondPlace 1 h).2 ≠ (firstPlace 1 h).2 := by
  obtain ⟨-, -, h3, -⟩ := exp_middle hh
  obtain ⟨⟨ha, -, ha'⟩, hb, -, hb'⟩ := depth_spec hh
  simp only [firstPlace, secondPlace, hp, hq, mul_zero, Real.cos_zero, mul_one,
    Real.sin_pi_div_two, one_mul, neg_one_mul]
  obtain ⟨i1, i2⟩ := slabSlope_inner_iff h3 ha.le ha' hb.le hb'
  obtain ⟨o1, o2⟩ := slabSlope_outer_iff h3 ha.le ha' hb.le hb'
  rcases lt_trichotomy (Real.exp h ^ 2) 2 with h' | h' | h'
  · exact ⟨(i1.2 h').ne, (o1.2 h').ne⟩
  · rw [crossingTurn_eq_half h'] at hp
    norm_num at hp
  · exact ⟨(i2.2 h').ne', (o2.2 h').ne'⟩

/-- A turn which leaves a point in the plane is none or a whole quarter. -/
theorem crossingTurn_flat {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) :
    ((firstPlace (-1) h).1 = 0 ∨ (firstPlace 1 h).1 = 0 →
      crossingTurn h (-(Real.exp h / 2)) = 0) ∧
    ((secondPlace (-1) h).1 = 0 ∨ (secondPlace 1 h).1 = 0 →
      crossingTurn h (-(1 / Real.exp h)) = 1) := by
  obtain ⟨-, -, h3, -⟩ := exp_middle hh
  obtain ⟨⟨ha, ha1, -⟩, hb, hb1, -⟩ := depth_spec hh
  have hpi := Real.pi_pos
  have h2 := Real.one_lt_sqrt_two
  have h0 := Real.exp_pos h
  have hy : -(Real.exp h / 2) ≤ 0 := by linarith
  have hy' : -(1 / Real.exp h) ≤ 0 := by linarith [show 0 < 1 / Real.exp h by positivity]
  obtain ⟨t0, -⟩ := crossingTurn_mem h (-(Real.exp h / 2))
  obtain ⟨-, u1⟩ := crossingTurn_mem h (-(1 / Real.exp h))
  have u0 : 0 ≤ crossingTurn h (-(1 / Real.exp h)) := (crossingTurn_mem _ _).1
  have t1 := crossingTurn_first_le h
  have hz : ∀ (σ : ℝ) (x : ℝ), |σ| ≤ 1 → |x| ≤ 1 → ∀ d, 0 ≤ d → d ≤ 1 → x * (σ * d) ≤ 1 :=
    fun σ x hσ hx d hd hd1 => (le_abs_self _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hd]
      exact mul_le_one₀ hx (by positivity) (mul_le_one₀ hσ hd hd1))
  constructor
  · intro hzero
    have hd : ∀ σ : ℝ, |σ| ≤ 1 → √2 - -(Real.exp h / 2) -
        Real.cos (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2))) * (σ * firstDepth h) ≠ 0 :=
      fun σ hσ => (slabDen_pos hy (hz σ _ hσ (Real.abs_cos_le_one _) _ ha.le ha1)).ne'
    have hs : Real.sin (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2))) = 0 := by
      simp only [firstPlace, frontSlope, div_eq_zero_iff, hd _ (by norm_num : |(-1 : ℝ)| ≤ 1),
        hd _ (by norm_num : |(1 : ℝ)| ≤ 1), or_false] at hzero
      simpa [ha.ne'] using hzero
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hs
    simpa [hpi.ne'] using this
  · intro hzero
    have hd : ∀ σ : ℝ, |σ| ≤ 1 → √2 - -(1 / Real.exp h) -
        Real.sin (Real.pi / 2 * crossingTurn h (-(1 / Real.exp h))) * (σ * secondDepth h) ≠ 0 :=
      fun σ hσ => (slabDen_pos hy' (hz σ _ hσ (Real.abs_sin_le_one _) _ hb.le hb1)).ne'
    have hs : Real.cos (Real.pi / 2 * crossingTurn h (-(1 / Real.exp h))) = 0 := by
      simp only [secondPlace, frontSlope, div_eq_zero_iff, hd _ (by norm_num : |(-1 : ℝ)| ≤ 1),
        hd _ (by norm_num : |(1 : ℝ)| ≤ 1), or_false] at hzero
      simpa [hb.ne'] using hzero
    by_contra hne
    exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne u1 hne) hpi]⟩).ne' hs

/-- **The crossings**: where two ribbons of the middle have the same place to the right, the one
further left at the bottom is in front. -/
theorem middlePlace_layered {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) {i j : Fin 5}
    (hij : i < j) (he : (middlePlace i h).2 = (middlePlace j h).2) :
    (middlePlace j h).1 < (middlePlace i h).1 := by
  obtain ⟨⟨v1, v2⟩, s14, s15, s24, s25⟩ := middlePlace_separated hh
  obtain ⟨x0, y0, y1, x1⟩ := middlePlace_signs hh
  obtain ⟨fp, fq⟩ := crossingTurn_flat hh
  have hv3 := v1.trans s14
  have hv4 := v1.trans s15
  have inner : (firstPlace (-1) h).2 = (secondPlace (-1) h).2 →
      (secondPlace (-1) h).1 < (firstPlace (-1) h).1 := fun e =>
    lt_of_le_of_ne (y0.trans x0) fun e' => (flat_pair_ne hh
      (fp (Or.inl (le_antisymm (e' ▸ y0) x0))) (fq (Or.inl (le_antisymm y0 (e' ▸ x0))))).1 e
  have outer : (secondPlace 1 h).2 = (firstPlace 1 h).2 →
      (firstPlace 1 h).1 < (secondPlace 1 h).1 := fun e =>
    lt_of_le_of_ne (x1.trans y1) fun e' => (flat_pair_ne hh
      (fp (Or.inr (le_antisymm x1 (e'.symm ▸ y1)))) (fq (Or.inr (le_antisymm (e' ▸ x1) y1)))).2 e
  fin_cases i <;> fin_cases j <;> simp [middlePlace] at hij he ⊢ <;>
    first
      | exact inner he
      | exact outer he
      | linarith

/-- Away from the crossing the five ribbons are in the plane, ordered by the distance from the
centre. -/
theorem middlePlace_of_flat {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25))
    (hp : crossingTurn h (-(Real.exp h / 2)) = 0)
    (hq : crossingTurn h (-(1 / Real.exp h)) = 1) :
    (∀ i, (middlePlace i h).1 = 0) ∧
      (Real.exp h ^ 2 < 2 → (StrictMono fun i => (middlePlace i h).2) ∧
        (middlePlace 1 h).2 < 0 ∧ 0 < (middlePlace 2 h).2 ∧ (middlePlace 3 h).2 < 1 ∧
          1 < (middlePlace 4 h).2) ∧
      (2 < Real.exp h ^ 2 → (StrictMono fun i => (middlePlace (![0, 2, 1, 4, 3] i) h).2) ∧
        (middlePlace 2 h).2 < 0 ∧ 0 < (middlePlace 1 h).2 ∧ (middlePlace 4 h).2 < 1 ∧
          1 < (middlePlace 3 h).2) := by
  obtain ⟨-, -, h3, -⟩ := exp_middle hh
  obtain ⟨⟨ha, ha1, ha'⟩, hb, hb1, hb'⟩ := depth_spec hh
  obtain ⟨⟨v1, v2⟩, -, s15, s24, -⟩ := middlePlace_separated hh
  have h0 := Real.exp_pos h
  have hy : -(Real.exp h / 2) ≤ 0 := by linarith
  have hy' : -(1 / Real.exp h) ≤ 0 := by linarith [show 0 < 1 / Real.exp h by positivity]
  have hq2 := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have h2 := Real.one_lt_sqrt_two
  obtain ⟨i1, i2⟩ := slabSlope_inner_iff h3 ha.le ha' hb.le hb'
  obtain ⟨o1, o2⟩ := slabSlope_outer_iff h3 ha.le ha' hb.le hb'
  obtain ⟨pa, pa'⟩ := slabSlope_pos_iff hy (show firstDepth h ≤ 1 from ha1)
  obtain ⟨na, -⟩ := slabSlope_pos_iff hy (show -firstDepth h ≤ 1 by linarith)
  obtain ⟨pb, pb'⟩ := slabSlope_pos_iff hy' (show secondDepth h ≤ 1 from hb1)
  obtain ⟨nb, -⟩ := slabSlope_pos_iff hy' (show -secondDepth h ≤ 1 by linarith)
  have hu : (Real.exp h / 2) ^ 2 = Real.exp h ^ 2 / 4 := by ring
  have hi : (1 / Real.exp h) ^ 2 = 1 / Real.exp h ^ 2 := by rw [div_pow, one_pow]
  simp only [firstPlace, secondPlace, hp, hq, mul_zero, Real.sin_zero, Real.cos_zero, mul_one,
    Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, neg_one_mul, zero_mul, neg_zero]
    at v1 v2 s15 s24
  have e1 : ∀ σ : ℝ, firstPlace σ h = (0, slabSlope (-(Real.exp h / 2)) (σ * firstDepth h)) := by
    intro σ
    simp only [firstPlace, hp, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, neg_zero, one_mul,
      frontSlope, zero_div]
  have e2 : ∀ σ : ℝ,
      secondPlace σ h = (0, slabSlope (-(1 / Real.exp h)) (σ * secondDepth h)) := by
    intro σ
    simp only [secondPlace, hq, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul,
      one_mul, frontSlope, mul_zero, zero_div]
  refine ⟨fun i => ?_, fun hr => ?_, fun hr => ?_⟩
  · fin_cases i <;> simp [middlePlace, e1, e2]
  · have hu' : (Real.exp h / 2) ^ 2 < 1 / 2 := by linarith
    have hi' : 1 / 2 < (1 / Real.exp h) ^ 2 := by
      rw [hi, div_lt_div_iff₀ two_pos (by positivity)]
      linarith
    have ea : Real.exp h / 2 < firstDepth h :=
      (pow_lt_pow_iff_left₀ (by positivity) ha.le two_ne_zero).1 (by linarith)
    have eb : secondDepth h < 1 / Real.exp h :=
      (pow_lt_pow_iff_left₀ hb.le (by positivity) two_ne_zero).1 (by linarith)
    have ea' : √2 / 2 < firstDepth h :=
      (pow_lt_pow_iff_left₀ (by positivity) ha.le two_ne_zero).1 (by rw [div_pow]; nlinarith)
    have eb' : secondDepth h < √2 / 2 :=
      (pow_lt_pow_iff_left₀ hb.le (by positivity) two_ne_zero).1 (by rw [div_pow]; nlinarith)
    have r12 := i1.2 hr
    have r34 := o1.2 hr
    have w1 : slabSlope (-(Real.exp h / 2)) (-firstDepth h) < 0 := by
      refine div_neg_of_neg_of_pos ?_ (slabDen_pos hy (by linarith))
      linarith
    have w2 := nb.2 (show -(1 / Real.exp h) < -secondDepth h by linarith)
    have w3 := pb'.2 eb'
    have w4 : 1 < slabSlope (-(Real.exp h / 2)) (firstDepth h) := by
      rw [slabSlope, one_lt_div (slabDen_pos hy ha1)]
      linarith
    refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
    · fin_cases i <;> simp [middlePlace, e1, e2, -one_div] <;> assumption
    · simp [middlePlace, e1, e2, -one_div]
      exact ⟨w1, w2, w3, w4⟩
  · have hu' : 1 / 2 < (Real.exp h / 2) ^ 2 := by linarith
    have hi' : (1 / Real.exp h) ^ 2 < 1 / 2 := by
      rw [hi, div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have ea : firstDepth h < Real.exp h / 2 :=
      (pow_lt_pow_iff_left₀ ha.le (by positivity) two_ne_zero).1 (by linarith)
    have eb : 1 / Real.exp h < secondDepth h :=
      (pow_lt_pow_iff_left₀ (by positivity) hb.le two_ne_zero).1 (by linarith)
    have ea' : firstDepth h < √2 / 2 :=
      (pow_lt_pow_iff_left₀ ha.le (by positivity) two_ne_zero).1 (by rw [div_pow]; nlinarith)
    have eb' : √2 / 2 < secondDepth h :=
      (pow_lt_pow_iff_left₀ (by positivity) hb.le two_ne_zero).1 (by rw [div_pow]; nlinarith)
    have r12 := i2.2 hr
    have r34 := o2.2 hr
    have w1 : slabSlope (-(1 / Real.exp h)) (-secondDepth h) < 0 := by
      refine div_neg_of_neg_of_pos ?_ (slabDen_pos hy' (by linarith))
      linarith
    have w2 := na.2 (show -(Real.exp h / 2) < -firstDepth h by linarith)
    have w3 := pa'.2 ea'
    have w4 : 1 < slabSlope (-(1 / Real.exp h)) (secondDepth h) := by
      rw [slabSlope, one_lt_div (slabDen_pos hy' hb1)]
      linarith
    refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
    · fin_cases i <;> simp [middlePlace, e1, e2, -one_div] <;> assumption
    · simp [middlePlace, e1, e2, -one_div]
      exact ⟨w1, w2, w3, w4⟩

/-- Near the level `15/100` the five ribbons are in the plane, in the order `V, X, Y, Y', X'`,
with `Y`, `Y'` in the third quarter of the width and the others outside. -/
theorem middlePlace_low {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (6 / 25)) :
    (∀ i, (middlePlace i h).1 = 0) ∧ (StrictMono fun i => (middlePlace i h).2) ∧
      (middlePlace 1 h).2 < 0 ∧ 0 < (middlePlace 2 h).2 ∧ (middlePlace 3 h).2 < 1 ∧
        1 < (middlePlace 4 h).2 := by
  have hh' : h ∈ Icc (7 / 50 : ℝ) (14 / 25) := ⟨hh.1, by linarith [hh.2]⟩
  have hM : h ≤ crossingHeight - 1 / 10 := by
    rw [crossingHeight]
    linarith [hh.2, Real.log_two_gt_d9]
  obtain ⟨hp, hq⟩ := crossingTurn_of_le hM
  rw [inv_eq_one_div] at hq
  obtain ⟨hx, hlo, -⟩ := middlePlace_of_flat hh' hp hq
  refine ⟨hx, hlo ?_⟩
  have h' := Real.exp_lt_exp.2 (show h < crossingHeight by linarith)
  rw [exp_crossingHeight] at h'
  nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.exp_pos h]

/-- Near the level `55/100` they are in the plane again, in the order `V, Y, X, X', Y'`, with `X`,
`X'` in the third quarter of the width and the others outside. -/
theorem middlePlace_high {h : ℝ} (hh : h ∈ Icc (23 / 50 : ℝ) (14 / 25)) :
    (∀ i, (middlePlace i h).1 = 0) ∧
      (StrictMono fun i => (middlePlace (![0, 2, 1, 4, 3] i) h).2) ∧
      (middlePlace 2 h).2 < 0 ∧ 0 < (middlePlace 1 h).2 ∧ (middlePlace 4 h).2 < 1 ∧
        1 < (middlePlace 3 h).2 := by
  have hh' : h ∈ Icc (7 / 50 : ℝ) (14 / 25) := ⟨by linarith [hh.1], hh.2⟩
  have hM : crossingHeight + 1 / 10 ≤ h := by
    rw [crossingHeight]
    linarith [hh.1, Real.log_two_lt_d9]
  obtain ⟨hp, hq⟩ := crossingTurn_of_ge hM
  rw [inv_eq_one_div] at hq
  obtain ⟨hx, -, hhi⟩ := middlePlace_of_flat hh' hp hq
  refine ⟨hx, hhi ?_⟩
  have h' := Real.exp_lt_exp.2 (show crossingHeight < h by linarith)
  rw [exp_crossingHeight] at h'
  nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.exp_pos h, Real.sqrt_nonneg 2]

end Places

end BordismPresentation.ModularFunctor

end
