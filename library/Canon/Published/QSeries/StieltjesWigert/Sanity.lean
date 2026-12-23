/-
Tests for the Stieltjes–Wigert polynomials.
-/
import Canon.Published.QSeries.StieltjesWigert
import Mathlib

/-!
# Tests for the Stieltjes–Wigert polynomials

* Coefficients, degree, leading coefficient and the first polynomials.
* The coefficients are those of the basic hypergeometric series `₁φ₁ (q⁻ⁿ; 0; q, -q ^ (n + 1) X)`.
* The recurrence in the degree, and the limit `(1 - X) ^ n` at `q = 1`.
* For `q = exp (-g)` the polynomials in the variable `√q x` are orthogonal on the positive half-line
  for the log-normal weight `exp (-(log x) ^ 2 / (2 g))`.
-/

namespace Published.QSeries

namespace StieltjesWigertSanity

open Finset Polynomial

section Algebra

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- A Gaussian binomial coefficient vanishes if the lower argument exceeds the upper one. -/
theorem qBinomial_eq_zero : ∀ {n k : ℕ}, n < k → qBinomial q n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : qBinomialNat q n k = 0 := qBinomial_eq_zero (by omega : n < k)
    have h2 : qBinomialNat q n (k + 1) = 0 := qBinomial_eq_zero (by omega : n < k + 1)
    show qBinomialNat q (n + 1) (k + 1) = 0
    rw [qBinomialNat, h1, h2, mul_zero, add_zero]

/-- The rule for the Gaussian binomial coefficients. -/
theorem qBinomial_succ (n k : ℕ) : qBinomial q (n + 1 : ℕ) (k + 1) =
    qBinomial q n k + (q : R) ^ (k + 1) * qBinomial q n (k + 1) := by
  show qBinomialNat q (n + 1) (k + 1) = _
  rw [qBinomialNat, Units.val_pow_eq_pow_val]
  rfl

/-- The Gaussian binomial coefficient with lower argument zero is one. -/
theorem qBinomial_zero (n : ℕ) : qBinomial q n 0 = 1 := by
  show qBinomialNat q n 0 = 1
  cases n <;> rfl

/-- Property. The coefficient of `X ^ k` is `(-1) ^ k * [n choose k]_q * q ^ (k ^ 2)`. -/
theorem coeff_stieltjesWigert (n k : ℕ) :
    (stieltjesWigert q n).coeff k = (-1) ^ k * (qBinomial q n k * (q : R) ^ k ^ 2) := by
  have h (i : ℕ) : (C (qBinomial q n i * (q : R) ^ i ^ 2) * (-X) ^ i).coeff k =
      if k = i then (-1) ^ k * (qBinomial q n k * (q : R) ^ k ^ 2) else 0 := by
    rw [neg_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [hk, mul_comm]
    · rfl
  rw [stieltjesWigert, finsetSum_coeff, sum_congr rfl fun i _ => h i, sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [qBinomial_eq_zero q (by simpa using hk), zero_mul, mul_zero]

/-- Value. The constant term is one. -/
theorem coeff_zero_stieltjesWigert (n : ℕ) : (stieltjesWigert q n).coeff 0 = 1 := by
  rw [coeff_stieltjesWigert, qBinomial_zero]
  simp

/-- The Gaussian binomial coefficient with equal arguments is one. -/
theorem qBinomial_self (n : ℕ) : qBinomial q n n = 1 := by
  induction n with
  | zero => exact qBinomial_zero q 0
  | succ n ih => rw [qBinomial_succ, ih, qBinomial_eq_zero q n.lt_succ_self, mul_zero, add_zero]

/-- Property. The coefficient of `X ^ n`, the leading one, is `(-1) ^ n * q ^ (n ^ 2)`. -/
theorem coeff_self_stieltjesWigert (n : ℕ) :
    (stieltjesWigert q n).coeff n = (-1) ^ n * (q : R) ^ n ^ 2 := by
  rw [coeff_stieltjesWigert, qBinomial_self, one_mul]

/-- Property. The degree is `n`. -/
theorem natDegree_stieltjesWigert [Nontrivial R] (n : ℕ) : (stieltjesWigert q n).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_stieltjesWigert, qBinomial_eq_zero q hk, zero_mul, mul_zero]
  · rw [coeff_self_stieltjesWigert, ← Units.val_pow_eq_pow_val]
    exact ((isUnit_one.neg.pow n).mul (Units.isUnit _)).ne_zero

/-- Value. The polynomial of degree one is `1 - q X`. -/
theorem stieltjesWigert_one : stieltjesWigert q 1 = 1 - C (q : R) * X := by
  simp [stieltjesWigert, sum_range_succ, qBinomial, qBinomialNat, sub_eq_add_neg]

/-- Property. The recurrence in the degree, with the dilated arguments `q x` and `q ^ 2 x`. -/
theorem stieltjesWigert_succ (n : ℕ) : stieltjesWigert q (n + 1) =
    (stieltjesWigert q n).comp (C (q : R) * X) -
      C (q : R) * X * (stieltjesWigert q n).comp (C ((q : R) ^ 2) * X) := by
  ext k
  cases k with
  | zero => simp [comp_C_mul_X_coeff, coeff_zero_stieltjesWigert, mul_assoc]
  | succ k =>
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, comp_C_mul_X_coeff, comp_C_mul_X_coeff,
      coeff_stieltjesWigert, coeff_stieltjesWigert, coeff_stieltjesWigert, qBinomial_succ]
    ring

/-- Value. At `q = 1` the polynomial is `(1 - X) ^ n`. -/
theorem stieltjesWigert_one_left (n : ℕ) : stieltjesWigert (1 : Rˣ) n = (1 - X) ^ n := by
  induction n with
  | zero =>
    have h := qBinomial_zero (1 : Rˣ) 0
    rw [Nat.cast_zero] at h
    simp [stieltjesWigert, h]
  | succ n ih =>
    rw [stieltjesWigert_succ, ih]
    simp
    ring

/-- The Gaussian binomial coefficient as a quotient of products. -/
theorem qBinomial_mul_prod (n k : ℕ) :
    qBinomial q n k * ∏ j ∈ range k, (1 - (q : R) ^ (j + 1)) =
      ∏ j ∈ range k, (1 - ((q ^ ((n : ℤ) - j) : Rˣ) : R)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [qBinomial_zero]; simp
    | succ k => rw [qBinomial_eq_zero q k.succ_pos, zero_mul, prod_range_succ']; simp
  | succ n ih =>
    cases k with
    | zero => rw [qBinomial_zero]; simp
    | succ k =>
      have h := ih (k + 1)
      rw [prod_range_succ, prod_range_succ, ← ih k] at h
      have e : (q : R) ^ (k + 1) * ((q ^ ((n : ℤ) - k) : Rˣ) : R) = (q : R) ^ (n + 1) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, ← zpow_add]
        congr 2
        push_cast
        ring
      have e' (j : ℕ) : ((q ^ (((n + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) : Rˣ) : R) =
          ((q ^ ((n : ℤ) - j) : Rˣ) : R) := by
        congr 2
        push_cast
        ring
      have e0 : ((q ^ (((n + 1 : ℕ) : ℤ) - (0 : ℕ)) : Rˣ) : R) = (q : R) ^ (n + 1) := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Nat.cast_zero, sub_zero]
      conv_rhs => rw [prod_range_succ', e0, prod_congr rfl fun j _ => by rw [e' j], ← ih k, ← e]
      rw [qBinomial_succ, prod_range_succ]
      linear_combination (q : R) ^ (k + 1) * h

/-- Property. The coefficients are those of the basic hypergeometric series
`₁φ₁ (q⁻ⁿ; 0; q, z)` at `z = -q ^ (n + 1) X`: the coefficient of `X ^ k` times the product of the
`1 - q ^ j` for `1 ≤ j ≤ k` is `(-1) ^ k q ^ (k (k - 1) / 2) (-q ^ (n + 1)) ^ k` times the product
of the `1 - q ^ (j - n)` for `0 ≤ j < k`. -/
theorem coeff_mul_prod_stieltjesWigert (n k : ℕ) :
    (stieltjesWigert q n).coeff k * ∏ j ∈ range k, (1 - (q : R) ^ (j + 1)) =
      (∏ j ∈ range k, (1 - ((q ^ ((j : ℤ) - n) : Rˣ) : R))) *
        ((-1) ^ k * (q : R) ^ k.choose 2 * (-(q : R) ^ (n + 1)) ^ k) := by
  have h : ∏ j ∈ range k, (1 - ((q ^ ((n : ℤ) - j) : Rˣ) : R)) * (q : R) ^ j =
      (∏ j ∈ range k, (1 - ((q ^ ((j : ℤ) - n) : Rˣ) : R))) * (-(q : R) ^ n) ^ k := by
    rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have e1 : ((q ^ ((n : ℤ) - j) : Rˣ) : R) * (q : R) ^ j = (q : R) ^ n := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 2
      ring
    have e2 : ((q ^ ((j : ℤ) - n) : Rˣ) : R) * (q : R) ^ n = (q : R) ^ j := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 2
      ring
    linear_combination -e1 - e2
  rw [prod_mul_distrib, ← qBinomial_mul_prod, prod_pow_eq_pow_sum, sum_range_id] at h
  rw [coeff_stieltjesWigert]
  have hk : k ^ 2 = k * (k - 1) / 2 + (k * (k - 1) / 2 + k) := by
    rw [← add_assoc, ← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    cases k
    · rfl
    · simp; ring
  rw [hk, Nat.choose_two_right, pow_add _ (k * (k - 1) / 2)]
  linear_combination (-1) ^ k * (q : R) ^ (k * (k - 1) / 2 + k) * h

/-- Value. For `q = 2` the polynomial of degree two is `1 - 6 X + 16 X ^ 2`. -/
theorem eval_stieltjesWigert_two {q : ℚˣ} (hq : (q : ℚ) = 2) (x : ℚ) :
    (stieltjesWigert q 2).eval x = 1 - 6 * x + 16 * x ^ 2 := by
  simp [stieltjesWigert, sum_range_succ, qBinomial, qBinomialNat, hq]
  ring

/-- The `q`-binomial theorem. -/
theorem sum_qBinomial_mul_pow (n : ℕ) (x : R) :
    ∑ i ∈ range (n + 1), (-1) ^ i * qBinomial q n i * (q : R) ^ i.choose 2 * x ^ i =
      ∏ j ∈ range n, (1 - (q : R) ^ j * x) := by
  induction n generalizing x with
  | zero => rw [sum_range_one, qBinomial_zero]; simp
  | succ n ih =>
    have h (i : ℕ) : (-1) ^ (i + 1) * qBinomial q (n + 1 : ℕ) (i + 1 : ℕ) *
        (q : R) ^ (i + 1).choose 2 * x ^ (i + 1) =
          -x * ((-1) ^ i * qBinomial q n i * (q : R) ^ i.choose 2 * (q * x) ^ i) +
          (-1) ^ (i + 1) * qBinomial q n (i + 1 : ℕ) * (q : R) ^ (i + 1).choose 2 *
            (q * x) ^ (i + 1) := by
      rw [qBinomial_succ, Nat.choose_succ_succ' i 1, Nat.choose_one_right]
      ring
    have h0 : (-1) ^ 0 * qBinomial q (n + 1 : ℕ) 0 * (q : R) ^ Nat.choose 0 2 * x ^ 0 =
        (-1) ^ 0 * qBinomial q n 0 * (q : R) ^ Nat.choose 0 2 * (q * x) ^ 0 := by
      simp only [qBinomial_zero, pow_zero]
    rw [sum_range_succ', sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, ih, h0,
      add_assoc, ← sum_range_succ' fun i =>
        (-1) ^ i * qBinomial q n i * (q : R) ^ i.choose 2 * (q * x) ^ i,
      sum_range_succ, ih, qBinomial_eq_zero q n.lt_succ_self, prod_range_succ']
    simp only [← mul_assoc, ← pow_succ]
    ring

end Algebra

section Analysis

open MeasureTheory Real

variable {g : ℝ} (hg : 0 < g)
include hg

/-- The substitution `x = exp u` turns a power times the log-normal weight into a Gaussian. -/
theorem exp_smul_logNormal (m : ℕ) (u : ℝ) :
    |exp u| • (exp u ^ m * exp (-(log (exp u)) ^ 2 / (2 * g))) =
      exp (g * (m + 1) ^ 2 / 2) * exp (-(2 * g)⁻¹ * (u - g * (m + 1)) ^ 2) := by
  rw [abs_of_pos (exp_pos u), log_exp, smul_eq_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

/-- The log-normal weight has finite moments. -/
theorem integrableOn_logNormal (m : ℕ) :
    IntegrableOn (fun x => x ^ m * exp (-(log x) ^ 2 / (2 * g))) (Set.Ioi 0) := by
  rw [← range_exp, ← Set.image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul .univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn, integrableOn_univ]
  simp only [exp_smul_logNormal hg]
  exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right _).const_mul _

/-- The moments of the log-normal weight. -/
theorem integral_logNormal (m : ℕ) :
    ∫ x in Set.Ioi 0, x ^ m * exp (-(log x) ^ 2 / (2 * g)) =
      exp (g * (m + 1) ^ 2 / 2) * √(π / (2 * g)⁻¹) := by
  rw [← range_exp, ← Set.image_univ, integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn, setIntegral_univ]
  simp only [exp_smul_logNormal hg]
  rw [integral_const_mul, integral_sub_right_eq_self fun u => exp (-(2 * g)⁻¹ * u ^ 2),
    integral_gaussian]

omit hg in
/-- The coefficients of the polynomial against the moments of the log-normal weight. -/
theorem sum_coeff_mul_moment {q : ℝˣ} (hq : (q : ℝ) = exp (-g)) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ range (n + 1), (stieltjesWigert q n).coeff i * √(q : ℝ) ^ i *
      (exp (g * ((i + m : ℕ) + 1) ^ 2 / 2) * √(π / (2 * g)⁻¹)) = 0 := by
  have h (i : ℕ) : (stieltjesWigert q n).coeff i * √(q : ℝ) ^ i *
      (exp (g * ((i + m : ℕ) + 1) ^ 2 / 2) * √(π / (2 * g)⁻¹)) =
        exp (g * (m + 1) ^ 2 / 2) * √(π / (2 * g)⁻¹) *
          ((-1) ^ i * qBinomial q n i * (q : ℝ) ^ i.choose 2 * exp (g * m) ^ i) := by
    have e : (q : ℝ) ^ i ^ 2 * √(q : ℝ) ^ i * exp (g * ((i + m : ℕ) + 1) ^ 2 / 2) =
        exp (g * (m + 1) ^ 2 / 2) * (q : ℝ) ^ i.choose 2 * exp (g * m) ^ i := by
      rw [hq, ← exp_half, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add,
        ← exp_add, ← exp_add, ← exp_add, Nat.cast_choose_two]
      congr 1
      push_cast
      ring
    rw [coeff_stieltjesWigert]
    linear_combination (-1) ^ i * qBinomial q n i * √(π / (2 * g)⁻¹) * e
  rw [sum_congr rfl fun i _ => h i, ← mul_sum, sum_qBinomial_mul_pow,
    prod_eq_zero (mem_range.2 hm), mul_zero]
  rw [hq, ← exp_nat_mul, ← exp_add, sub_eq_zero, eq_comm, exp_eq_one_iff]
  ring

/-- Property. For `q = exp (-g)` the polynomial of degree `n` at `√q x` is orthogonal, on the
positive half-line with the log-normal weight, to every polynomial of smaller degree. So these are
the orthogonal polynomials of this weight. -/
theorem integral_stieltjesWigert_mul {q : ℝˣ} (hq : (q : ℝ) = exp (-g)) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < n) :
    ∫ x in Set.Ioi 0, (stieltjesWigert q n).eval (√q * x) * p.eval x *
      exp (-(log x) ^ 2 / (2 * g)) = 0 := by
  have h (x : ℝ) : (stieltjesWigert q n).eval (√q * x) * p.eval x * exp (-(log x) ^ 2 / (2 * g)) =
      ∑ m ∈ range n, ∑ i ∈ range (n + 1), p.coeff m * ((stieltjesWigert q n).coeff i * √q ^ i) *
        (x ^ (i + m) * exp (-(log x) ^ 2 / (2 * g))) := by
    rw [eval_eq_sum_range' hp,
      eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_stieltjesWigert q n).le),
      mul_comm (∑ _ ∈ _, _), sum_mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp only [h]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun i _ =>
    (integrableOn_logNormal hg (i + m)).const_mul _]
  refine sum_eq_zero fun m hm => ?_
  rw [integral_finsetSum _ fun i _ => (integrableOn_logNormal hg (i + m)).const_mul _]
  simp only [integral_const_mul, integral_logNormal hg, mul_assoc]
  rw [← mul_sum]
  have := sum_coeff_mul_moment hq (mem_range.1 hm)
  simp only [mul_assoc] at this
  rw [this, mul_zero]

end Analysis

end StieltjesWigertSanity

end Published.QSeries
