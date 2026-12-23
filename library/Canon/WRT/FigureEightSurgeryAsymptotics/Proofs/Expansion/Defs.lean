import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The phase of the summand over a translate of the square

Over a translate of the box by `π` in one coordinate the summand is a constant of modulus at most
one times a sine, a Gaussian phase with two more linear phases, and the two continued factors.

## Main definitions

* `WRT.FigureEightAsymptotics.boxPhase`: the summand without its two factors.
-/

noncomputable section

open Complex
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The summand without its two factors, with the sine translated by `c` and two more linear
phases of rates `κ`. For `c = 0`, `κ = 0` it is that of the square itself. -/
def boxPhase (p : ℤ) (r : ℕ) (c : ℝ) (κ : ℝ × ℝ) (α β : ℂ) : ℂ :=
  Complex.sin ((β - α - c) / 2) *
    cexp ((r : ℂ) / (4 * π) * (π * I * (β - α) + I * p * (β - α) ^ 2 / 4 -
      I * (κ.1 * α + κ.2 * β)))

/-- Its modulus: the sine grows only with the imaginary part of `β - α`. -/
theorem norm_boxPhase_le (p : ℤ) (r : ℕ) (c : ℝ) (κ : ℝ × ℝ) (α β : ℂ) :
    ‖boxPhase p r c κ α β‖ ≤ Real.exp (|β.im - α.im| / 2) *
      Real.exp ((r : ℝ) / (4 * π) *
        (-(π + p * (β.re - α.re) / 2) * (β.im - α.im) + κ.1 * α.im + κ.2 * β.im)) := by
  rw [boxPhase, norm_mul, Complex.norm_exp]
  refine mul_le_mul ?_ (le_of_eq ?_) (Real.exp_nonneg _) (Real.exp_nonneg _)
  · have hz : ((β - α - c) / 2).im = (β.im - α.im) / 2 := by simp
    set z := (β - α - c) / 2
    have hs : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
      have hI : ‖((I : ℂ))‖ = 1 := Complex.norm_I
      rw [Complex.sin, norm_div, norm_mul, hI, mul_one, Complex.norm_two]
      refine (div_le_iff₀ two_pos).2 ((norm_sub_le _ _).trans ?_)
      rw [Complex.norm_exp, Complex.norm_exp]
      have h1 : (-z * I).re ≤ |z.im| := by simpa using le_abs_self z.im
      have h2 : (z * I).re ≤ |z.im| := by simpa using neg_le_abs z.im
      linarith [Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2]
    refine hs.trans (le_of_eq ?_)
    rw [hz, abs_div, abs_two]
  · congr 1
    have h : ((r : ℂ) / (4 * π)) = (((r : ℝ) / (4 * π) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.re_ofReal_mul]
    simp [pow_two]
    left
    ring

end WRT.FigureEightAsymptotics

end
