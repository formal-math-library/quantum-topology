import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth arch over two unit discs in the disc of radius four

The height of an arch over the real line: near `±2` it is the parabola
`3 / 10 + 15 / 32 * (|x| - 2) ^ 2`, which meets the unit circles about `±2` at right angles at
`|x| = 6 / 5` and `|x| = 14 / 5`, and near `±16 / 5` it is the line through the circle of radius
four at right angles. Over the segment `[-16 / 5, 16 / 5]` it is in the disc of radius four and it
meets the two unit discs exactly over `[6 / 5, 14 / 5]` and its negative.

## Main definitions

* `Canon.SpanningArch.height`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.SpanningArch

/-- The step that turns on the parabola between `3 / 5` and `4 / 5`. -/
def sideWeight (x : ℝ) : ℝ := Real.smoothTransition (5 * x - 3)

/-- The step that turns on the line between `29 / 10` and `31 / 10`. -/
def outerWeight (x : ℝ) : ℝ := Real.smoothTransition (5 * x - 29 / 2)

/-- The parabola, turning into the line. -/
def sideHeight (x : ℝ) : ℝ :=
  (1 - outerWeight x) * (3 / 10 + 15 / 32 * (x - 2) ^ 2) +
    outerWeight x * (12 / 5 + 3 / 4 * (x - 16 / 5))

/-- The height of the arch. -/
def height (x : ℝ) : ℝ :=
  sideWeight x * sideHeight x + sideWeight (-x) * sideHeight (-x) +
    (1 - sideWeight x - sideWeight (-x))

theorem height_neg (x : ℝ) : height (-x) = height x := by
  unfold height
  rw [neg_neg]
  ring

theorem contDiff_height : ContDiff ℝ ∞ height := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun x : ℝ ↦ Real.smoothTransition (5 * x - c) := fun c ↦
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs : ContDiff ℝ ∞ sideWeight := h _
  have ho : ContDiff ℝ ∞ outerWeight := h _
  have hh : ContDiff ℝ ∞ sideHeight := by
    unfold sideHeight
    fun_prop
  unfold height
  fun_prop

theorem sideWeight_of_le {x : ℝ} (h : x ≤ 3 / 5) : sideWeight x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sideWeight_of_ge {x : ℝ} (h : 4 / 5 ≤ x) : sideWeight x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem outerWeight_of_le {x : ℝ} (h : x ≤ 29 / 10) : outerWeight x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem outerWeight_of_ge {x : ℝ} (h : 31 / 10 ≤ x) : outerWeight x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem height_of_nonneg {x : ℝ} (h : 0 ≤ x) :
    height x = sideWeight x * sideHeight x + (1 - sideWeight x) := by
  rw [height, sideWeight_of_le (x := -x) (by linarith)]
  ring

theorem height_eq_sideHeight {x : ℝ} (h : 4 / 5 ≤ x) : height x = sideHeight x := by
  rw [height_of_nonneg (by linarith), sideWeight_of_ge h]
  ring

theorem height_eq_parabola {x : ℝ} (h : x ∈ Icc (4 / 5 : ℝ) (29 / 10)) :
    height x = 3 / 10 + 15 / 32 * (x - 2) ^ 2 := by
  rw [height_eq_sideHeight h.1, sideHeight, outerWeight_of_le h.2]
  ring

theorem height_eq_line {x : ℝ} (h : 31 / 10 ≤ x) : height x = 12 / 5 + 3 / 4 * (x - 16 / 5) := by
  rw [height_eq_sideHeight (by linarith), sideHeight, outerWeight_of_ge h]
  ring

theorem hasDerivAt_height_parabola {x : ℝ} (h : x ∈ Ioo (4 / 5 : ℝ) (29 / 10)) :
    HasDerivAt height (15 / 16 * (x - 2)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 3 / 10 + 15 / 32 * (y - 2) ^ 2) (15 / 16 * (x - 2)) x :=
    ((((hasDerivAt_id' x).sub_const 2).fun_pow 2).const_mul (15 / 32)
      |>.const_add (3 / 10)).congr_deriv (by simp; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
  exact height_eq_parabola ⟨hy.1.le, hy.2.le⟩

theorem hasDerivAt_height_line {x : ℝ} (h : 31 / 10 < x) : HasDerivAt height (3 / 4) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 12 / 5 + 3 / 4 * (y - 16 / 5)) (3 / 4) x :=
    (((hasDerivAt_id' x).sub_const (16 / 5)).const_mul (3 / 4)
      |>.const_add (12 / 5)).congr_deriv (by simp)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with y hy
  exact height_eq_line (le_of_lt hy)

theorem deriv_height_neg (x : ℝ) : deriv height (-x) = -deriv height x := by
  conv_rhs => rw [show height = fun y ↦ height (-y) from (funext height_neg).symm,
    deriv_comp_neg, neg_neg]

/-- The slopes at which the arch meets the three circles. -/
theorem deriv_height_crossing :
    deriv height (6 / 5) = -(3 / 4) ∧ deriv height (14 / 5) = 3 / 4 ∧
      deriv height (16 / 5) = 3 / 4 := by
  refine ⟨?_, ?_, (hasDerivAt_height_line (by norm_num)).deriv⟩ <;>
    rw [(hasDerivAt_height_parabola ⟨by norm_num, by norm_num⟩).deriv] <;> norm_num

/-- The side of the arch is at least `3 / 10`. -/
theorem le_sideHeight {x : ℝ} (h : 3 / 5 ≤ x) : 3 / 10 ≤ sideHeight x := by
  have hq : 3 / 10 ≤ 3 / 10 + 15 / 32 * (x - 2) ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  rcases le_total x (29 / 10) with h' | h'
  · simpa [sideHeight, outerWeight_of_le h'] using hq
  · have h0 := Real.smoothTransition.nonneg (5 * x - 29 / 2)
    have h1 := Real.smoothTransition.le_one (5 * x - 29 / 2)
    unfold sideHeight outerWeight
    nlinarith

theorem height_pos (x : ℝ) : 0 < height x := by
  wlog hx : 0 ≤ x generalizing x
  · rw [← height_neg]
    exact this (-x) (by linarith)
  rw [height_of_nonneg hx]
  rcases le_total x (3 / 5) with h | h
  · rw [sideWeight_of_le h]
    norm_num
  · have h0 := Real.smoothTransition.nonneg (5 * x - 3)
    have h1 := Real.smoothTransition.le_one (5 * x - 3)
    have := le_sideHeight h
    unfold sideWeight
    nlinarith

/-- Beyond the first circle the arch stays above `3 / 5`. -/
theorem le_height_of_ge {x : ℝ} (h : 14 / 5 ≤ x) : 3 / 5 ≤ height x := by
  rw [height_eq_sideHeight (by linarith)]
  have hq : 3 / 5 ≤ 3 / 10 + 15 / 32 * (x - 2) ^ 2 := by
    nlinarith [mul_le_mul (show 4 / 5 ≤ x - 2 by linarith) (show 4 / 5 ≤ x - 2 by linarith)
      (by norm_num) (by linarith)]
  rcases le_total x (29 / 10) with h' | h'
  · simpa [sideHeight, outerWeight_of_le h'] using hq
  · have h0 := Real.smoothTransition.nonneg (5 * x - 29 / 2)
    have h1 := Real.smoothTransition.le_one (5 * x - 29 / 2)
    unfold sideHeight outerWeight
    nlinarith

/-- Between the middle and the first circle the arch stays above `3 / 5`. -/
theorem le_height_of_mem {x : ℝ} (h : x ∈ Icc (1 : ℝ) (6 / 5)) : 3 / 5 ≤ height x := by
  obtain ⟨h0, h1⟩ := h
  rw [height_eq_parabola ⟨by linarith, by linarith⟩]
  nlinarith [mul_le_mul (show 4 / 5 ≤ 2 - x by linarith) (show 4 / 5 ≤ 2 - x by linarith)
    (by norm_num) (by linarith)]

/-- Inside the big circle the arch stays below `12 / 5`. -/
theorem height_le {x : ℝ} (h : x ∈ Icc (0 : ℝ) (16 / 5)) : height x ≤ 12 / 5 := by
  obtain ⟨h0, h1⟩ := h
  rw [height_of_nonneg h0]
  rcases le_total x (3 / 5) with h | h
  · rw [sideWeight_of_le h]
    norm_num
  · have a0 := Real.smoothTransition.nonneg (5 * x - 3)
    have a1 := Real.smoothTransition.le_one (5 * x - 3)
    have b0 := Real.smoothTransition.nonneg (5 * x - 29 / 2)
    have b1 := Real.smoothTransition.le_one (5 * x - 29 / 2)
    have hq : 3 / 10 + 15 / 32 * (x - 2) ^ 2 ≤ 12 / 5 := by nlinarith
    have hL : 12 / 5 + 3 / 4 * (x - 16 / 5) ≤ 12 / 5 := by linarith
    have hs : sideHeight x ≤ 12 / 5 := by
      unfold sideHeight outerWeight
      nlinarith
    unfold sideWeight
    nlinarith

theorem lt_height_of_gt {x : ℝ} (h : 16 / 5 < x) : 12 / 5 < height x := by
  rw [height_eq_line (by linarith)]
  linarith

/-- The arch meets the disc about `2` exactly over `[6 / 5, 14 / 5]`. -/
theorem sq_add_height_le_one_iff (x : ℝ) :
    (x - 2) ^ 2 + height x ^ 2 ≤ 1 ↔ x ∈ Icc (6 / 5 : ℝ) (14 / 5) := by
  have hp := height_pos x
  constructor
  · intro h
    by_contra hx
    have h1 : 1 < x ∧ x < 3 := by
      constructor <;> nlinarith
    rcases lt_or_ge x (6 / 5) with h' | h'
    · have := le_height_of_mem ⟨h1.1.le, h'.le⟩
      nlinarith
    · have h'' : 14 / 5 < x := by
        by_contra hc
        exact hx ⟨h', le_of_not_gt hc⟩
      have := le_height_of_ge h''.le
      nlinarith
  · intro hx
    rw [height_eq_parabola ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have hu : (x - 2) ^ 2 ≤ 16 / 25 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg (x - 2)]

/-- The arch meets the circle about `2` only at the two crossings. -/
theorem sq_add_height_eq_one {x : ℝ} (h : (x - 2) ^ 2 + height x ^ 2 = 1) :
    x = 6 / 5 ∨ x = 14 / 5 := by
  have hx := (sq_add_height_le_one_iff x).1 h.le
  rw [height_eq_parabola ⟨by linarith [hx.1], by linarith [hx.2]⟩] at h
  have hu : (x - 2) ^ 2 ≤ 16 / 25 := by nlinarith [hx.1, hx.2]
  have hs : (x - 2) ^ 2 = 16 / 25 := by nlinarith [sq_nonneg (x - 2)]
  rcases mul_eq_zero.1 (show (x - 6 / 5) * (x - 14 / 5) = 0 by linarith) with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The arch meets the big disc exactly over `[-16 / 5, 16 / 5]`. -/
theorem sq_add_height_le_sixteen_iff (x : ℝ) :
    x ^ 2 + height x ^ 2 ≤ 16 ↔ x ∈ Icc (-16 / 5 : ℝ) (16 / 5) := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rw [neg_sq, height_neg] at h
    rw [h]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  have hp := height_pos x
  constructor
  · intro h
    refine ⟨by linarith, le_of_not_gt fun h' ↦ ?_⟩
    have := lt_height_of_gt h'
    nlinarith
  · intro h
    have := height_le ⟨hx, h.2⟩
    nlinarith [h.2]

end Canon.SpanningArch

end
