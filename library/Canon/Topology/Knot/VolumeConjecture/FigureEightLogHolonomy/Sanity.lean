/-
Tests for the log-holonomy parameters of the figure-eight knot complement: the complete
structure, where both vanish, a second solution of the gluing equation with real shapes, and
the exponentials of the two parameters.
-/
import Canon.Topology.Knot.VolumeConjecture.FigureEightLogHolonomy
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FigureEightKnot.LogHolonomySanity

open Complex

/-! ### The complete hyperbolic structure -/

/-- The shape `(1 + √-3)/2` of the regular ideal tetrahedron. -/
noncomputable def regularShape : ℂ := (1 + (√3 : ℝ) * I) / 2

theorem regularShape_sq : regularShape ^ 2 = regularShape - 1 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [regularShape]
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq

/-- The two regular ideal tetrahedra solve the gluing equation. -/
theorem gluing_regularShape :
    regularShape * regularShape * (regularShape - 1) * (regularShape - 1) = 1 := by
  linear_combination (regularShape ^ 2 - regularShape - 1) * regularShape_sq

/-- At the complete structure `z = w = (1 + √-3)/2` both parameters vanish: `u = v = 0`. -/
theorem logHolonomy_regularShape :
    logHolonomy regularShape regularShape gluing_regularShape = (0, 0) := by
  have h1 : regularShape * (1 - regularShape) = 1 := by
    linear_combination -regularShape_sq
  rw [logHolonomy, h1, Complex.log_one, mul_zero]

/-! ### The exponentials of the parameters -/

/-- `exp u = x = w (1 - z)`: the parameter `u` is a logarithm of `x`. -/
theorem exp_logHolonomy_fst (z w : ℂ) (h : z * w * (z - 1) * (w - 1) = 1) :
    exp (logHolonomy z w h).1 = w * (1 - z) := by
  refine Complex.exp_log ?_
  rintro h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rw [h1] at h
    simp at h
  · rw [show z - 1 = -(1 - z) by ring, h1] at h
    simp at h

/-- `exp v = (z (1 - z))²`. -/
theorem exp_logHolonomy_snd (z w : ℂ) (h : z * w * (z - 1) * (w - 1) = 1) :
    exp (logHolonomy z w h).2 = (z * (1 - z)) ^ 2 := by
  have h0 : z * (1 - z) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rw [h1] at h
      simp at h
    · rw [show z - 1 = -(1 - z) by ring, h1] at h
      simp at h
  show exp (2 * Complex.log (z * (1 - z))) = _
  rw [two_mul, Complex.exp_add, Complex.exp_log h0, sq]

/-! ### A solution with real shapes -/

/-- The positive root `(1 + √3)/2` of `2 w² - 2 w - 1`. -/
noncomputable def realShape : ℝ := (1 + √3) / 2

theorem realShape_pos : 0 < realShape := by
  unfold realShape
  positivity

theorem realShape_sq : (realShape : ℂ) ^ 2 = realShape + 1 / 2 := by
  have h : realShape ^ 2 = realShape + 1 / 2 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold realShape
    linear_combination h3 / 4
  rw [← ofReal_pow, h]
  push_cast
  ring

/-- The shapes `z = 2` and `w = (1 + √3)/2` solve the gluing equation. -/
theorem gluing_two_realShape : (2 : ℂ) * realShape * (2 - 1) * (realShape - 1) = 1 := by
  linear_combination 2 * realShape_sq

/-- For `z = 2`, `w = (1 + √3)/2`: `u = log w + πi`, since `x = -w` is a negative real. -/
theorem logHolonomy_two_realShape_fst (h : (2 : ℂ) * realShape * (2 - 1) * (realShape - 1) = 1) :
    (logHolonomy 2 realShape h).1 = Real.log realShape + Real.pi * I := by
  show Complex.log ((realShape : ℂ) * (1 - 2)) = _
  rw [show ((1 : ℂ) - 2) = -1 by norm_num,
    Complex.log_ofReal_mul realShape_pos (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one]

/-- For `z = 2`: `v = 2 (log 2 + πi)`, since `z (1 - z) = -2`. -/
theorem logHolonomy_two_realShape_snd (h : (2 : ℂ) * realShape * (2 - 1) * (realShape - 1) = 1) :
    (logHolonomy 2 realShape h).2 = 2 * (Real.log 2 + Real.pi * I) := by
  show 2 * Complex.log ((2 : ℂ) * (1 - 2)) = _
  rw [show ((1 : ℂ) - 2) = -1 by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.log_neg_one]

end FigureEightKnot.LogHolonomySanity
