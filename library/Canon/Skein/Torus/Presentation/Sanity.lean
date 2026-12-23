import Canon.Skein.Torus.Presentation

/-!
# Tests for `Canon.Skein.Torus.Presentation`

## The complexity of a torus curve (`TorusComplexitySanity`)

* values at the curves `(1, 0)`, `(0, 1)`, `(1, 1)`, `(3, 4)`, `(-3, 4)`, `(2, 0)` and at the empty
  link `(0, 0)`;
* the complexity as an integer is `p² + q²`;
* `(p, q)` and `(-p, -q)`, which encode the same link, have the same complexity;
* the complexity vanishes only at `(0, 0)`;
* the parallelogram law, which the length `|p| + |q|` and the number of components `gcd(p, q)`
  do not satisfy.
-/

namespace TorusComplexitySanity

theorem torusComplexity_one_zero : torusComplexity 1 0 = 1 := by decide

theorem torusComplexity_zero_one : torusComplexity 0 1 = 1 := by decide

theorem torusComplexity_one_one : torusComplexity 1 1 = 2 := by decide

theorem torusComplexity_three_four : torusComplexity 3 4 = 25 := by decide

theorem torusComplexity_neg_three_four : torusComplexity (-3) 4 = 25 := by decide

/-- Two parallel copies of the curve `(1, 0)` have complexity `4`, not `2`. -/
theorem torusComplexity_two_zero : torusComplexity 2 0 = 4 := by decide

theorem torusComplexity_zero_zero : torusComplexity 0 0 = 0 := by decide

/-- As an integer the complexity of `(p, q)` is `p² + q²`. -/
theorem torusComplexity_cast (p q : ℤ) : (torusComplexity p q : ℤ) = p ^ 2 + q ^ 2 := by
  simp [torusComplexity]

/-- The points `(p, q)` and `(-p, -q)` encode the same link and have the same complexity. -/
theorem torusComplexity_neg_neg (p q : ℤ) : torusComplexity (-p) (-q) = torusComplexity p q := by
  simp [torusComplexity]

/-- Only the empty link has complexity zero. -/
theorem torusComplexity_eq_zero_iff (p q : ℤ) : torusComplexity p q = 0 ↔ p = 0 ∧ q = 0 := by
  simp [torusComplexity]

/-- Every curve `(p, q)` with coprime `p`, `q` has positive complexity. -/
theorem torusComplexity_pos_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    0 < torusComplexity p q := by
  rw [Nat.pos_iff_ne_zero, Ne, torusComplexity_eq_zero_iff]
  rintro ⟨rfl, rfl⟩
  exact not_isCoprime_zero_zero h

/-- The parallelogram law: the complexities of `(p + r, q + s)` and `(p - r, q - s)` add up to
twice those of `(p, q)` and `(r, s)`. -/
theorem torusComplexity_add_sub (p q r s : ℤ) :
    torusComplexity (p + r) (q + s) + torusComplexity (p - r) (q - s) =
      2 * torusComplexity p q + 2 * torusComplexity r s := by
  zify
  rw [torusComplexity_cast, torusComplexity_cast, torusComplexity_cast, torusComplexity_cast]
  ring

/-- `n` parallel copies of a curve have `n²` times its complexity. -/
theorem torusComplexity_mul (n p q : ℤ) :
    torusComplexity (n * p) (n * q) = n.natAbs ^ 2 * torusComplexity p q := by
  simp [torusComplexity, Int.natAbs_mul, mul_pow, mul_add]

end TorusComplexitySanity
