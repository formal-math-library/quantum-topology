import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Tactic

/-!
# Tests for the substitution `q = e^h`

Values of `LaurentPolynomial.expSubstB` on the variable, on monomials and on constants, the
general coefficient formula, the behaviour under `q ↦ q⁻¹`, the first terms of the expansions
of the Jones polynomials of the trefoil, of its mirror image and of their difference, of the
figure-eight knot and of the knots `8₆` to `8₁₄`, and the first terms of `t`, `t⁻¹` and
`t^{1/2} - t^{-1/2}` at `t = e^h`.  The map `LaurentPolynomial.expExpansion c` with
`T ↦ e^{c h}`, of which the substitution is the case `c = 1`, and the series
`PowerSeries.expUnitB c` beneath it are tested for every `c`: the map is the substitution
followed by the rescaling of `h` by `c`.
-/

namespace LaurentPolynomial

open PowerSeries

/-- The coefficients of `e^{c h}` are `cⁿ / n!`. -/
theorem coeff_expUnit (c : ℚ) (n : ℕ) :
    coeff n (expUnitB c : PowerSeries ℚ) = c ^ n / (n.factorial : ℚ) := by
  simp [expUnitB, coeff_rescale, coeff_exp]
  ring

/-- The inverse of `e^{c h}` is `e^{-c h}`: its coefficients are `(-c)ⁿ / n!`. -/
theorem coeff_expUnit_inv (c : ℚ) (n : ℕ) :
    coeff n (((expUnitB c)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (-c) ^ n / (n.factorial : ℚ) := by
  change coeff n (rescale (-c) (exp ℚ)) = _
  simp [coeff_rescale, coeff_exp]
  ring

/-- `e^{(a + b) h} = e^{a h} e^{b h}`. -/
theorem expUnit_add (a b : ℚ) : expUnitB (a + b) = expUnitB a * expUnitB b := by
  ext1
  simp [expUnitB, exp_mul_exp_eq_exp_add]

/-- `e^{0 h} = 1`. -/
theorem expUnit_zero : expUnitB 0 = 1 := by
  ext1
  simp [expUnitB]

/-- `e^{-a h}` is the inverse of `e^{a h}`. -/
theorem expUnit_neg (a : ℚ) : expUnitB (-a) = (expUnitB a)⁻¹ := by
  ext1
  simp only [expUnitB, neg_neg]
  rfl

/-- Natural powers: `(e^{a h})ⁿ = e^{n a h}`. -/
theorem expUnit_pow (a : ℚ) (n : ℕ) : expUnitB a ^ n = expUnitB (n * a) := by
  induction n with
  | zero => simp [expUnit_zero]
  | succ n ih => rw [pow_succ, ih, ← expUnit_add]; push_cast; ring_nf

/-- Integer powers: `(e^{a h})ᵏ = e^{k a h}`. -/
theorem expUnit_zpow (a : ℚ) (k : ℤ) : expUnitB a ^ k = expUnitB (k * a) := by
  cases k with
  | ofNat n => simpa using expUnit_pow a n
  | negSucc n =>
    rw [zpow_negSucc, expUnit_pow, ← expUnit_neg]
    congr 1
    push_cast
    ring

/-- The variable goes to the exponential series: `T ↦ e^{c h}`. -/
theorem expExpansion_T_one (c : ℚ) :
    expExpansion c (T 1) = rescale c (exp ℚ) := by
  rw [expExpansion, eval₂_T, zpow_one]
  rfl

/-- The substitution sends the variable to `e^h` itself. -/
theorem expSubst_T_one : expSubstB (T 1) = exp ℚ := by
  rw [expSubstB, expExpansion_T_one, rescale_one]
  rfl

/-- A monomial `Tᵏ` goes to `e^{k c h}`, for every integer `k`. -/
theorem expExpansion_T (c : ℚ) (k : ℤ) :
    expExpansion c (T k) = (expUnitB (k * c) : PowerSeries ℚ) := by
  rw [expExpansion, eval₂_T, expUnit_zpow]

/-- The coefficient of `hⁿ` in the expansion of `Tᵏ` is `(k c)ⁿ / n!`. -/
theorem coeff_expExpansion_T (c : ℚ) (k : ℤ) (n : ℕ) :
    coeff n (expExpansion c (T k)) = (k * c) ^ n / (n.factorial : ℚ) := by
  rw [expExpansion_T, coeff_expUnit]

/-- Constants are not changed. -/
theorem expExpansion_C (c : ℚ) (a : ℤ) :
    expExpansion c (C a) = PowerSeries.C (a : ℚ) := by
  rw [expExpansion, LaurentPolynomial.eval₂_C]
  simp

/-- The coefficient of `hⁿ` in the expansion of `a Tᵏ` is `a (k c)ⁿ / n!`. -/
theorem coeff_expExpansion_C_mul_T (c : ℚ) (a k : ℤ) (n : ℕ) :
    coeff n (expExpansion c (C a * T k)) = a * (k * c) ^ n / (n.factorial : ℚ) := by
  rw [map_mul, expExpansion_C, PowerSeries.coeff_C_mul, coeff_expExpansion_T, mul_div_assoc]

/-- The general coefficient formula: the coefficient of `hⁿ` in the expansion of
`∑ aₖ Tᵏ` is `∑ aₖ (k c)ⁿ / n!`. -/
theorem coeff_expExpansion (c : ℚ) (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (expExpansion c p) =
      p.coeff.sum fun k a => (a : ℚ) * (k * c) ^ n / (n.factorial : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    symm
    exact Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)
  | C_mul_T k a =>
    rw [coeff_expExpansion_C_mul_T, ← single_eq_C_mul_T]
    symm
    exact Finsupp.sum_single_index (by simp)

/-- The constant term of the expansion is the value of the polynomial at `T = 1`. -/
theorem constantCoeff_expExpansion (c : ℚ) (p : LaurentPolynomial ℤ) :
    constantCoeff (expExpansion c p) = p.coeff.sum fun _ a => (a : ℚ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expExpansion]
  simp

/-- The coefficient of `h` in the expansion at `T = e^{c h}` is `c` times the derivative of
the polynomial at `T = 1`. -/
theorem coeff_one_expExpansion (c : ℚ) (p : LaurentPolynomial ℤ) :
    coeff 1 (expExpansion c p) = c * p.coeff.sum fun k a => (a : ℚ) * k := by
  rw [coeff_expExpansion, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  simp
  ring

/-- Replacing `T` by `T⁻¹` replaces `h` by `-h`: the coefficient of `hⁿ` changes by the sign
`(-1)ⁿ` (the expansion of a mirror image). -/
theorem coeff_expExpansion_invert (c : ℚ) (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (expExpansion c (invert p)) = (-1) ^ n * coeff n (expExpansion c p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | C_mul_T k a =>
    rw [map_mul, invert_C, invert_T, coeff_expExpansion_C_mul_T, coeff_expExpansion_C_mul_T]
    push_cast
    rw [show (-(k : ℚ) * c) ^ n = (-1) ^ n * (k * c) ^ n by rw [← mul_pow]; ring_nf]
    ring

/-- The parameter `c` rescales `h`: the expansion at `T = e^{c h}` is the substitution
`T = e^h` with `h` replaced by `c h`. -/
theorem expExpansion_eq_rescale (c : ℚ) (p : LaurentPolynomial ℤ) :
    expExpansion c p = rescale c (expSubstB p) := by
  ext n
  rw [expSubstB, coeff_rescale, coeff_expExpansion, coeff_expExpansion, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [mul_one, mul_pow]
  ring

/-- A monomial `qᵏ` goes to `e^{k h}`, for every integer `k`. -/
theorem expSubst_T (k : ℤ) : expSubstB (T k) = rescale (k : ℚ) (exp ℚ) := by
  rw [expSubstB, expExpansion_T, mul_one]
  rfl

/-- The coefficient of `hⁿ` in the expansion of `qᵏ` is `kⁿ / n!`. -/
theorem coeff_expSubst_T (k : ℤ) (n : ℕ) :
    coeff n (expSubstB (T k)) = (k : ℚ) ^ n / (n.factorial : ℚ) := by
  rw [expSubstB, coeff_expExpansion_T, mul_one]

/-- Constants are not changed by the substitution. -/
theorem expSubst_C (a : ℤ) : expSubstB (C a) = PowerSeries.C (a : ℚ) :=
  expExpansion_C 1 a

/-- The coefficient formula of the substitution: the coefficient of `hⁿ` in the expansion of
`∑ aₖ qᵏ` is `∑ aₖ kⁿ / n!`. -/
theorem coeff_expSubst (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (expSubstB p) = p.coeff.sum fun k a => (a : ℚ) * (k : ℚ) ^ n / (n.factorial : ℚ) := by
  rw [expSubstB, coeff_expExpansion]
  simp

/-- The constant term of the expansion is the value of the polynomial at `q = 1`. -/
theorem constantCoeff_expSubst (p : LaurentPolynomial ℤ) :
    constantCoeff (expSubstB p) = p.coeff.sum fun _ a => (a : ℚ) :=
  constantCoeff_expExpansion 1 p

/-- Replacing `q` by `q⁻¹` replaces `h` by `-h`: the coefficient of `hⁿ` changes by the sign
`(-1)ⁿ` (the expansion of a mirror image). -/
theorem coeff_expSubst_invert (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (expSubstB (invert p)) = (-1) ^ n * coeff n (expSubstB p) :=
  coeff_expExpansion_invert 1 p n

/-- A monomial in `T^m` expanded at `T = e^{c h}` is the monomial expanded at `T = e^{m c h}`;
for `m = 2`, `c = 1 / 2` this says that a polynomial in `q = T²`, written in the variable
`T = q^{1/2}`, has the same expansion at `T = e^{h/2}` as at `q = e^h`. -/
theorem expExpansion_T_mul (c : ℚ) (m k : ℤ) :
    expExpansion c (T (m * k)) = expExpansion (m * c) (T k) := by
  rw [expExpansion_T, expExpansion_T]
  congr 2
  push_cast
  ring

/-- The degenerate parameter `c = 0` forgets the variable: `T ↦ 1`. -/
theorem expExpansion_zero_T (k : ℤ) : expExpansion 0 (T k) = 1 := by
  rw [expExpansion_T, mul_zero, expUnit_zero]
  rfl

/-- The expansion of `q` at `q = e^h` is not the truncation `1 + h`: its coefficient of `h²`
is `1 / 2`. -/
theorem coeff_two_expSubst_T_one : coeff 2 (expSubstB (T 1)) = 1 / 2 := by
  rw [coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The substitution is not the truncated one `q = 1 + h`. -/
theorem expSubst_T_one_ne : expSubstB (T 1) ≠ 1 + PowerSeries.X := by
  intro h
  have h2 := congrArg (coeff 2) h
  rw [coeff_two_expSubst_T_one] at h2
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X] at h2

/-- The expansion of `q⁻¹` at `q = e^h` is `e^{-h}`: its coefficient of `h` is `-1` and its
coefficient of `h³` is `-1 / 6`. -/
theorem coeff_expSubst_T_neg_one :
    coeff 1 (expSubstB (T (-1))) = -1 ∧ coeff 3 (expSubstB (T (-1))) = -1 / 6 := by
  rw [coeff_expSubst_T, coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The Jones polynomial `-t⁻⁴ + t⁻³ + t⁻¹` of the trefoil, expanded at `t = e^h`, begins
`1 - 3h² + 6h³ - (29/4)h⁴ + (13/2)h⁵`. -/
theorem expSubst_jones_trefoil :
    let V : LaurentPolynomial ℤ := -T (-4) + T (-3) + T (-1)
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -3 ∧ coeff 3 (expSubstB V) = 6 ∧
      coeff 4 (expSubstB V) = -29 / 4 ∧ coeff 5 (expSubstB V) = 13 / 2 := by
  intro V
  simp only [V, map_add, map_neg, coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The Jones polynomial `t + t³ - t⁴` of the mirror image of the trefoil, expanded at
`t = e^h`, begins `1 - 3h² - 6h³ - (29/4)h⁴ - (13/2)h⁵`: the odd coefficients change their
sign. -/
theorem expSubst_jones_trefoil_mirror :
    let V : LaurentPolynomial ℤ := T 1 + T 3 - T 4
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -3 ∧ coeff 3 (expSubstB V) = -6 ∧
      coeff 4 (expSubstB V) = -29 / 4 ∧ coeff 5 (expSubstB V) = -13 / 2 := by
  intro V
  simp only [V, map_add, map_sub, coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The difference of the Jones polynomials of the mirror image of the trefoil and of the
trefoil, which the source finds on a singular knot with three double points, expanded at
`t = e^h`, begins `-12h³ - 13h⁵`: it starts with `h³`. -/
theorem expSubst_jones_trefoil_mirror_sub :
    let D : LaurentPolynomial ℤ := (T 1 + T 3 - T 4) - (-T (-4) + T (-3) + T (-1))
    coeff 0 (expSubstB D) = 0 ∧ coeff 1 (expSubstB D) = 0 ∧ coeff 2 (expSubstB D) = 0 ∧
      coeff 3 (expSubstB D) = -12 ∧ coeff 4 (expSubstB D) = 0 ∧ coeff 5 (expSubstB D) = -13 := by
  intro D
  simp only [D, map_add, map_sub, map_neg, coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The Jones polynomial `t² - t + 1 - t⁻¹ + t⁻²` of the figure-eight knot, expanded at
`t = e^h`, begins `1 + 3h² + (5/4)h⁴`, with vanishing odd coefficients. -/
theorem expSubst_jones_figureEight :
    let V : LaurentPolynomial ℤ := T 2 - T 1 + 1 - T (-1) + T (-2)
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 3 ∧ coeff 3 (expSubstB V) = 0 ∧
      coeff 4 (expSubstB V) = 5 / 4 ∧ coeff 5 (expSubstB V) = 0 := by
  intro V
  simp only [V, map_add, map_sub, map_one, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The same trefoil polynomial written in `s = t^{1/2}`, that is `-s⁻⁸ + s⁻⁶ + s⁻²`, has the
same expansion when `s = e^{h/2}`: the substitution `s = e^h` followed by the rescaling of `h`
by `1 / 2`. -/
theorem rescale_half_expSubst_jones_trefoil :
    let V : LaurentPolynomial ℤ := -T (-8) + T (-6) + T (-2)
    coeff 2 (rescale (1 / 2 : ℚ) (expSubstB V)) = -3 ∧
      coeff 3 (rescale (1 / 2 : ℚ) (expSubstB V)) = 6 := by
  intro V
  simp only [V, ← expExpansion_eq_rescale, map_add, map_neg, coeff_expExpansion_T]
  norm_num [Nat.factorial]

/-- The first terms of the substitution `t = e^h` in a skein relation: the variable `t` expands
as `1 + h + …` and its inverse as `1 - h + …`. -/
theorem coeff_expSubst_T_terms :
    (coeff 0 (expSubstB (T 1)) = 1 ∧ coeff 1 (expSubstB (T 1)) = 1) ∧
      coeff 0 (expSubstB (T (-1))) = 1 ∧ coeff 1 (expSubstB (T (-1))) = -1 := by
  simp only [coeff_expSubst_T]
  norm_num [Nat.factorial]

/-- The first terms of the substitution in the other variable of a skein relation: with `t = T²`
expanded at `T = e^{h/2}`, the substitution `T = e^h` followed by the rescaling of `h` by
`1 / 2`, the difference `t^{1/2} - t^{-1/2} = T - T⁻¹` expands as `h + h³/24 + …`. -/
theorem coeff_rescale_half_expSubst_skein_terms :
    coeff 0 (rescale (1 / 2 : ℚ) (expSubstB (T 1 - T (-1)))) = 0 ∧
      coeff 1 (rescale (1 / 2 : ℚ) (expSubstB (T 1 - T (-1)))) = 1 ∧
      coeff 2 (rescale (1 / 2 : ℚ) (expSubstB (T 1 - T (-1)))) = 0 ∧
      coeff 3 (rescale (1 / 2 : ℚ) (expSubstB (T 1 - T (-1)))) = 1 / 24 := by
  simp only [← expExpansion_eq_rescale, map_sub, coeff_expExpansion_T]
  norm_num [Nat.factorial]

/-- The Jones polynomial `t⁻⁷ - 2t⁻⁶ + 3t⁻⁵ - 4t⁻⁴ + 4t⁻³ - 4t⁻² + 3t⁻¹ - 1 + t` of the knot `8₆`,
expanded at `t = e^h`, begins `1 + 6h² - 18h³ + (77/2)h⁴ - (123/2)h⁵`. -/
theorem expSubst_jones_eight_six :
    let V : LaurentPolynomial ℤ :=
      T (-7) - 2 • T (-6) + 3 • T (-5) - 4 • T (-4) + 4 • T (-3) - 4 • T (-2) + 3 • T (-1) - 1 +
        T 1
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 6 ∧ coeff 3 (expSubstB V) = -18 ∧
      coeff 4 (expSubstB V) = 77 / 2 ∧ coeff 5 (expSubstB V) = -123 / 2 := by
  intro V
  simp only [V, map_add, map_sub, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `-t⁻² + 2t⁻¹ - 2 + 4t - 4t² + 4t³ - 3t⁴ + 2t⁵ - t⁶` of the knot `8₇`,
expanded at `t = e^h`, begins `1 - 6h² - 12h³ - (47/2)h⁴ - 31h⁵`. -/
theorem expSubst_jones_eight_seven :
    let V : LaurentPolynomial ℤ :=
      -T (-2) + 2 • T (-1) - 2 • 1 + 4 • T 1 - 4 • T 2 + 4 • T 3 - 3 • T 4 + 2 • T 5 - T 6
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -6 ∧ coeff 3 (expSubstB V) = -12 ∧
      coeff 4 (expSubstB V) = -47 / 2 ∧ coeff 5 (expSubstB V) = -31 := by
  intro V
  simp only [V, map_add, map_sub, map_neg, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `-t⁻³ + 2t⁻² - 3t⁻¹ + 5 - 4t + 4t² - 3t³ + 2t⁴ - t⁵` of the knot `8₈`,
expanded at `t = e^h`, begins `1 - 6h² - 6h³ - (29/2)h⁴ - (25/2)h⁵`. -/
theorem expSubst_jones_eight_eight :
    let V : LaurentPolynomial ℤ :=
      -T (-3) + 2 • T (-2) - 3 • T (-1) + 5 • 1 - 4 • T 1 + 4 • T 2 - 3 • T 3 + 2 • T 4 - T 5
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -6 ∧ coeff 3 (expSubstB V) = -6 ∧
      coeff 4 (expSubstB V) = -29 / 2 ∧ coeff 5 (expSubstB V) = -25 / 2 := by
  intro V
  simp only [V, map_add, map_sub, map_neg, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `t⁻⁴ - 2t⁻³ + 3t⁻² - 4t⁻¹ + 5 - 4t + 3t² - 2t³ + t⁴` of the knot `8₉`,
expanded at `t = e^h`, begins `1 + 6h² + (23/2)h⁴`. -/
theorem expSubst_jones_eight_nine :
    let V : LaurentPolynomial ℤ :=
      T (-4) - 2 • T (-3) + 3 • T (-2) - 4 • T (-1) + 5 • 1 - 4 • T 1 + 3 • T 2 - 2 • T 3 + T 4
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 6 ∧ coeff 3 (expSubstB V) = 0 ∧
      coeff 4 (expSubstB V) = 23 / 2 ∧ coeff 5 (expSubstB V) = 0 := by
  intro V
  simp only [V, map_add, map_sub, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `-t⁻² + 2t⁻¹ - 3 + 5t - 4t² + 5t³ - 4t⁴ + 2t⁵ - t⁶` of the knot `8₁₀`,
expanded at `t = e^h`, begins `1 - 9h² - 18h³ - (123/4)h⁴ - (75/2)h⁵`. -/
theorem expSubst_jones_eight_ten :
    let V : LaurentPolynomial ℤ :=
      -T (-2) + 2 • T (-1) - 3 • 1 + 5 • T 1 - 4 • T 2 + 5 • T 3 - 4 • T 4 + 2 • T 5 - T 6
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -9 ∧ coeff 3 (expSubstB V) = -18 ∧
      coeff 4 (expSubstB V) = -123 / 4 ∧ coeff 5 (expSubstB V) = -75 / 2 := by
  intro V
  simp only [V, map_add, map_sub, map_neg, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `t⁻⁷ - 2t⁻⁶ + 3t⁻⁵ - 5t⁻⁴ + 5t⁻³ - 4t⁻² + 4t⁻¹ - 2 + t` of the knot `8₁₁`,
expanded at `t = e^h`, begins `1 + 3h² - 12h³ + (125/4)h⁴ - 55h⁵`. -/
theorem expSubst_jones_eight_eleven :
    let V : LaurentPolynomial ℤ :=
      T (-7) - 2 • T (-6) + 3 • T (-5) - 5 • T (-4) + 5 • T (-3) - 4 • T (-2) + 4 • T (-1) - 2 • 1 +
        T 1
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 3 ∧ coeff 3 (expSubstB V) = -12 ∧
      coeff 4 (expSubstB V) = 125 / 4 ∧ coeff 5 (expSubstB V) = -55 := by
  intro V
  simp only [V, map_add, map_sub, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `t⁻⁴ - 2t⁻³ + 4t⁻² - 5t⁻¹ + 5 - 5t + 4t² - 2t³ + t⁴` of the knot `8₁₂`,
expanded at `t = e^h`, begins `1 + 9h² + (51/4)h⁴`. -/
theorem expSubst_jones_eight_twelve :
    let V : LaurentPolynomial ℤ :=
      T (-4) - 2 • T (-3) + 4 • T (-2) - 5 • T (-1) + 5 • 1 - 5 • T 1 + 4 • T 2 - 2 • T 3 + T 4
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 9 ∧ coeff 3 (expSubstB V) = 0 ∧
      coeff 4 (expSubstB V) = 51 / 4 ∧ coeff 5 (expSubstB V) = 0 := by
  intro V
  simp only [V, map_add, map_sub, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `-t⁻³ + 3t⁻² - 4t⁻¹ + 5 - 5t + 5t² - 3t³ + 2t⁴ - t⁵` of the knot `8₁₃`,
expanded at `t = e^h`, begins `1 - 3h² - 6h³ - (53/4)h⁴ - (25/2)h⁵`. -/
theorem expSubst_jones_eight_thirteen :
    let V : LaurentPolynomial ℤ :=
      -T (-3) + 3 • T (-2) - 4 • T (-1) + 5 • 1 - 5 • T 1 + 5 • T 2 - 3 • T 3 + 2 • T 4 - T 5
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = -3 ∧ coeff 3 (expSubstB V) = -6 ∧
      coeff 4 (expSubstB V) = -53 / 4 ∧ coeff 5 (expSubstB V) = -25 / 2 := by
  intro V
  simp only [V, map_add, map_sub, map_neg, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

/-- The Jones polynomial `t⁻⁷ - 3t⁻⁶ + 4t⁻⁵ - 5t⁻⁴ + 6t⁻³ - 5t⁻² + 4t⁻¹ - 2 + t` of the knot `8₁₄`,
expanded at `t = e^h`, begins `1 + 6h⁴ - 18h⁵`. -/
theorem expSubst_jones_eight_fourteen :
    let V : LaurentPolynomial ℤ :=
      T (-7) - 3 • T (-6) + 4 • T (-5) - 5 • T (-4) + 6 • T (-3) - 5 • T (-2) + 4 • T (-1) - 2 • 1 +
        T 1
    coeff 0 (expSubstB V) = 1 ∧ coeff 1 (expSubstB V) = 0 ∧
      coeff 2 (expSubstB V) = 0 ∧ coeff 3 (expSubstB V) = 0 ∧
      coeff 4 (expSubstB V) = 6 ∧ coeff 5 (expSubstB V) = -18 := by
  intro V
  simp only [V, map_add, map_sub, map_one, map_nsmul, coeff_expSubst_T]
  norm_num [Nat.factorial, PowerSeries.coeff_one]

end LaurentPolynomial
