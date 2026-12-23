import Canon.Published3.Algebra.SchurExpression
import Mathlib.Tactic

/-!
# Tests for Schur's expression

The expression is symmetric, and it is not negative for numbers that are not negative. For a
negative number it can be negative. For the exponent two it is a polynomial in the power sums, which
for the eigenvalues of the Ricci tensor are the scalar curvature and the traces of the powers.
-/

namespace Published3.SchurExpressionSanity

variable {R : Type*} [CommRing R]

/-- Property. The expression is symmetric. -/
theorem swap (t : ℕ) (x y z : R) :
    schurExpression t y x z = schurExpression t x y z ∧
      schurExpression t x z y = schurExpression t x y z := by
  constructor <;> unfold schurExpression <;> ring

/-- Value. The expression at `1, 0, 0` and at three equal numbers. -/
theorem values (t : ℕ) (x : R) :
    schurExpression (t + 1) 1 0 (0 : R) = 1 ∧ schurExpression t x x x = 0 := by
  simp [schurExpression]

/-- Property. **Schur's inequality.** -/
theorem nonneg (t : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ schurExpression t x y z := by
  have key : ∀ {a b c : ℝ}, 0 ≤ c → c ≤ b → b ≤ a → 0 ≤ schurExpression t a b c := by
    intro a b c hc hcb hba
    have h1 : b ^ t * (b - c) ≤ a ^ t * (a - c) :=
      mul_le_mul (pow_le_pow_left₀ (hc.trans hcb) hba t) (by linarith) (by linarith)
        (pow_nonneg (hc.trans (hcb.trans hba)) t)
    have h2 := mul_nonneg (sub_nonneg.2 hba) (sub_nonneg.2 h1)
    have h3 := mul_nonneg (pow_nonneg hc t)
      (mul_nonneg (sub_nonneg.2 (hcb.trans hba)) (sub_nonneg.2 hcb))
    unfold schurExpression
    linarith
  rcases le_total y x with h1 | h1 <;> rcases le_total z y with h2 | h2 <;>
    rcases le_total z x with h3 | h3
  all_goals first
    | exact key hz (by linarith) (by linarith)
    | (have h := key (a := x) (b := z) hy (by linarith) (by linarith)
       unfold schurExpression at *
       linarith)
    | (have h := key (a := y) (b := x) hz (by linarith) (by linarith)
       unfold schurExpression at *
       linarith)
    | (have h := key (a := y) (b := z) hx (by linarith) (by linarith)
       unfold schurExpression at *
       linarith)
    | (have h := key (a := z) (b := x) hy (by linarith) (by linarith)
       unfold schurExpression at *
       linarith)
    | (have h := key (a := z) (b := y) hx (by linarith) (by linarith)
       unfold schurExpression at *
       linarith)

/-- Non-example. For a negative number and an odd exponent the expression can be negative. -/
theorem neg_of_neg : schurExpression 1 (-1) 0 (0 : ℝ) < 0 := by
  norm_num [schurExpression]

/-- Property. For the exponent two the expression is `S² + R (R³ / 2 - 5 R S / 2 + 2 T)`, where `R`,
`S` and `T` are the sums of the numbers, of their squares and of their cubes. -/
theorem two_eq (x y z : ℝ) :
    schurExpression 2 x y z = (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 + (x + y + z) * ((x + y + z) ^ 3 / 2 -
      5 / 2 * (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2) + 2 * (x ^ 3 + y ^ 3 + z ^ 3)) := by
  unfold schurExpression
  ring

end Published3.SchurExpressionSanity
