/-
Tests for the bracket variable of Kirby and Melvin.
-/
import Canon.Published2.KirbyMelvin.BracketVariable
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the bracket variable of Kirby and Melvin

The variable is a primitive root of unity of order `4r` whose fourth power is `q = exp(2πi/r)`.  Its
sign is fixed by the framing factor `-A³`, and the values at the levels three and four are computed.
-/

namespace Published2.KirbyMelvin.BracketVariableSanity

open Complex

/-- The value at the level `r`. -/
theorem coe_bracketVariable (r : ℕ) :
    (bracketVariable r : ℂ) = -exp (Real.pi * I / (2 * r)) :=
  rfl

/-- At the level four, that of the spin invariants, the variable is `-exp(πi/8)`. -/
theorem bracketVariable_four : (bracketVariable 4 : ℂ) = -exp (Real.pi * I / 8) := by
  rw [coe_bracketVariable]
  norm_num

/-- The fourth power is `q = exp(2πi/r)`. -/
theorem bracketVariable_pow_four (r : ℕ) :
    (bracketVariable r : ℂ) ^ 4 = exp (2 * Real.pi * I / r) := by
  rw [coe_bracketVariable, neg_pow, ← exp_nat_mul]
  norm_num
  congr 1
  ring

/-- The factor `-A³` of a positive kink is the twist `q^(3/4)` of the two-dimensional module. -/
theorem neg_bracketVariable_pow_three (r : ℕ) :
    -(bracketVariable r : ℂ) ^ 3 = exp (3 * (Real.pi * I / (2 * r))) := by
  rw [coe_bracketVariable, neg_pow, ← exp_nat_mul]
  norm_num

/-- The variable is a primitive root of unity of order `4r`. -/
theorem isPrimitiveRoot_bracketVariable {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot (bracketVariable r : ℂ) (4 * r) := by
  have hc : Nat.Coprime (2 * r + 1) (4 * r) := by
    have h2 : Nat.Coprime (2 * r + 1) (2 * r) := by simp
    have h1 : Nat.Coprime (2 * r + 1) 2 := by simp
    have := Nat.Coprime.mul_right h1 h2
    rwa [← mul_assoc] at this
  have h := isPrimitiveRoot_exp_of_coprime (2 * r + 1) (4 * r) (by omega) hc
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  convert h using 1
  rw [coe_bracketVariable, neg_eq_neg_one_mul, ← exp_pi_mul_I, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The loop value `-A² - A⁻²` is `-2 cos(π/r)`. -/
theorem loop_bracketVariable (r : ℕ) :
    -(bracketVariable r : ℂ) ^ 2 - (bracketVariable r : ℂ)⁻¹ ^ 2 = -2 * cos (Real.pi / r) := by
  rw [coe_bracketVariable, inv_neg, ← exp_neg, neg_sq, neg_sq, ← exp_nat_mul, ← exp_nat_mul, cos]
  ring_nf

end Published2.KirbyMelvin.BracketVariableSanity
