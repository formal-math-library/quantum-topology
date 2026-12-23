import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.Angle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ExpStrip
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A loop round the annulus with legs, in logarithmic coordinates

The annulus `1 < ‖z‖ < 2` is the image of the strip `0 < re < log 2` under the exponential. In
the strip the middle point at height `π` is joined by straight pieces to the points with given
angles on the two sides and to its translate by `2πi`, which closes up to a loop. Near the middle
point these pieces are rays in anticlockwise order.
-/

open Set
open scoped Real

noncomputable section

namespace Canon.StringNet

/-- Half the width of the strip. -/
def stripHalf : ℝ := Real.log 2 / 2

/-- The half width is positive and less than one half. -/
theorem stripHalf_mem : stripHalf ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 < 1 := (Real.log_lt_sub_one_of_pos two_pos (by norm_num)).trans_le
      (by norm_num)
  constructor <;> simp only [stripHalf] <;> linarith

/-- The middle point of the strip at height `π`. -/
def stripCentre : ℂ := ⟨stripHalf, π⟩

/-- The piece joining the middle point to the point `b` in the strip. -/
def stripPath (b : ℂ) (t : ℝ) : ℂ := stripCentre + (t : ℂ) * (b - stripCentre)

/-- A piece starts at the middle point. -/
@[simp]
theorem stripPath_zero (b : ℂ) : stripPath b 0 = stripCentre := by simp [stripPath]

/-- A piece ends at its end. -/
@[simp]
theorem stripPath_one (b : ℂ) : stripPath b 1 = b := by simp [stripPath]

/-- The abscissa along a piece. -/
theorem stripPath_re (b : ℂ) (t : ℝ) :
    (stripPath b t).re = stripHalf + t * (b.re - stripHalf) := by
  simp [stripPath, stripCentre]

/-- The height along a piece. -/
theorem stripPath_im (b : ℂ) (t : ℝ) : (stripPath b t).im = π + t * (b.im - π) := by
  simp [stripPath, stripCentre]

/-- The direction of a leg to height `θ` on the side given by `b`, outer for `true`. -/
def legAngle (b : Bool) (θ : ℝ) : ℝ :=
  cond b (Real.arctan ((θ - π) / stripHalf)) (π - Real.arctan ((θ - π) / stripHalf))

/-- The end of a leg to height `θ` on the outer side for `true`, the inner one for `false`. -/
def legEnd (b : Bool) (θ : ℝ) : ℂ := ⟨cond b (2 * stripHalf) 0, θ⟩

/-- The end of the piece that closes up to the loop. -/
def loopEnd : ℂ := ⟨stripHalf, -π⟩

/-- A leg leaves the middle point in its direction. -/
theorem legEnd_sub (b : Bool) (θ : ℝ) : legEnd b θ - stripCentre =
    (stripHalf * Real.sqrt (1 + ((θ - π) / stripHalf) ^ 2) : ℝ) *
      Complex.exp (legAngle b θ * Complex.I) := by
  have hs : stripHalf ≠ 0 := stripHalf_mem.1.ne'
  have hu : Real.sqrt (1 + ((θ - π) / stripHalf) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, legEnd, stripCentre, legAngle] <;>
    cases b <;>
    simp only [cond_true, cond_false, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan,
      Real.sin_arctan] <;>
    field_simp <;> ring

/-- An exponential of a point of the strip determines it up to turns. -/
theorem exp_eq_iff_strip {w w' : ℂ} :
    Complex.exp w = Complex.exp w' ↔ w.re = w'.re ∧ ∃ n : ℤ, w.im = w'.im + n * (2 * π) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨by simp, n, by simp⟩
  · rintro ⟨h, n, h'⟩
    exact ⟨n, Complex.ext (by simp [h]) (by simp [h'])⟩

/-- Two heights in windows shorter than a turn that differ by turns are equal. -/
theorem eq_zero_of_abs_lt {n : ℤ} {x : ℝ} (h : x = n * (2 * π)) (hx : |x| < 2 * π) : n = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  subst h
  have h3 : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [Real.pi_pos]
  have h4 : (n : ℝ) < (1 : ℤ) := by push_cast; nlinarith [Real.pi_pos]
  have := Int.cast_lt.1 h3
  have := Int.cast_lt.1 h4
  omega

/-- The norm of an exponential of a point between the sides. -/
theorem norm_exp_mem {w : ℂ} (h : w.re ∈ Ioo 0 (2 * stripHalf)) :
    ‖Complex.exp w‖ ∈ Ioo (1 : ℝ) 2 := by
  rw [Complex.norm_exp]
  refine ⟨Real.one_lt_exp_iff.2 h.1, ?_⟩
  calc Real.exp w.re < Real.exp (2 * stripHalf) := Real.exp_lt_exp.2 h.2
    _ = 2 := by
      rw [show 2 * stripHalf = Real.log 2 from by simp only [stripHalf]; ring]
      exact Real.exp_log two_pos

/-- The exponential of the inner end of a leg. -/
theorem exp_legEnd_false (θ : ℝ) :
    Complex.exp (legEnd false θ) = Complex.exp (θ * Complex.I) :=
  congrArg _ (Complex.ext (by simp [legEnd]) (by simp [legEnd]))

/-- The exponential of the outer end of a leg. -/
theorem exp_legEnd_true (θ : ℝ) :
    Complex.exp (legEnd true θ) = 2 * Complex.exp (θ * Complex.I) := by
  rw [show legEnd true θ = (Real.log 2 : ℝ) + θ * Complex.I from
    Complex.ext
      (by simp only [legEnd, stripHalf, cond_true, Complex.add_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, Complex.I_re]; ring)
      (by simp only [legEnd, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im]; ring), Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log two_pos]
  norm_num

end Canon.StringNet
