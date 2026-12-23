import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The exponential on a strip

Two points with one exponential whose heights differ by less than a full turn are equal.
-/

open scoped Real

namespace Canon.StringNet

/-- Two points with one exponential whose heights are less than a full turn apart are equal. -/
theorem eq_of_exp_eq {ζ η : ℂ} (h : Complex.exp ζ = Complex.exp η) (hi : |ζ.im - η.im| < 2 * π) :
    ζ = η := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  rcases eq_or_ne n 0 with rfl | hne
  · simpa using hn
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hn] at hi
    simp [abs_mul, abs_of_pos Real.pi_pos] at hi
    nlinarith [Real.pi_pos]

end Canon.StringNet
