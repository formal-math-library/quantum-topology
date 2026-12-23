import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Published2.QPower
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the q-analogue of a power

Values: the exponents up to `2`, the usual power for `q = 1`, the official q-Pochhammer symbol, the
expansion with the official Gaussian binomial coefficients.

Properties: the law of exponents and the roots of the polynomial.
-/

namespace Published2.QPowerSanity

open Published2 Finset Polynomial

variable {R : Type*} [CommRing R]

/-- The powers with the exponents `0`, `1` and `2`. -/
theorem qPower_values (x a q : R) :
    qPower x a q 0 = 1 ∧ qPower x a q 1 = x + a ∧
      qPower x a q 2 = x ^ 2 + (1 + q) * a * x + q * a ^ 2 := by
  refine ⟨rfl, by simp [qPower], ?_⟩
  simp only [qPower, prod_range_succ, prod_range_zero]
  ring

/-- For `q = 1` the power is the usual one. -/
theorem qPower_one_right (x a : R) (n : ℕ) : qPower x a 1 n = (x + a) ^ n := by
  simp [qPower]

/-- The official q-Pochhammer symbol `(x; q)_n` is the q-analogue of `(1 - x) ^ n`. -/
theorem qPower_one_neg (x q : R) (n : ℕ) : qPower 1 (-x) q n = Ring.qPochhammer x q n :=
  prod_congr rfl fun j _ => by ring

/-- The law of exponents: the second factor continues the first. -/
theorem qPower_add (x a q : R) (m n : ℕ) :
    qPower x a q (m + n) = qPower x a q m * qPower x (a * q ^ m) q n := by
  rw [qPower, prod_range_add]
  exact congrArg (_ * ·) (prod_congr rfl fun j _ => by rw [pow_add, mul_assoc])

/-- The Gaussian binomial coefficients vanish above the diagonal. -/
private theorem qBinomialNat_eq_zero (q : Rˣ) : ∀ n k : ℕ, n < k → qBinomialNat q n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qBinomialNat, qBinomialNat_eq_zero q n k (by omega),
      qBinomialNat_eq_zero q n (k + 1) (by omega), mul_zero, add_zero]

/-- **Gauss's binomial formula**: the coefficients of the expansion are the official Gaussian
binomial coefficients, multiplied by powers of `q`. -/
theorem qPower_eq_sum (q : Rˣ) (n : ℕ) (x a : R) :
    qPower x a q n =
      ∑ k ∈ range (n + 1), (q : R) ^ k.choose 2 * qBinomial q n k * x ^ (n - k) * a ^ k := by
  induction n generalizing a with
  | zero => simp [qPower, qBinomial, qBinomialNat]
  | succ n ih =>
    have h1 : qPower x a q (n + 1) = (x + a) * qPower x (a * q) q n := by
      rw [add_comm n 1, qPower_add, (qPower_values x a q).2.1, pow_one]
    have h2 : ∀ k ∈ range (n + 1), x * ((q : R) ^ k.choose 2 * qBinomial q n k * x ^ (n - k) *
        (a * q) ^ k) = (q : R) ^ (k.choose 2 + k) * qBinomial q n k * x ^ (n + 1 - k) * a ^ k := by
      intro k hk
      rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.1 hk)), pow_succ, pow_add, mul_pow]
      ring
    have h3 : qBinomial q n (n + 1) = 0 := qBinomialNat_eq_zero q n (n + 1) n.lt_succ_self
    have h4 : ∀ k, qBinomial q ((n + 1 : ℕ) : ℤ) (k + 1) =
        qBinomial q n k + (q : R) ^ (k + 1) * qBinomial q n (k + 1) := fun k => by
      rw [← Units.val_pow_eq_pow_val]
      rfl
    rw [h1, ih, add_mul, mul_sum, sum_congr rfl h2, mul_sum, sum_range_succ' _ (n + 1)]
    have h5 := sum_range_succ (fun k => (q : R) ^ (k.choose 2 + k) * qBinomial q n k *
      x ^ (n + 1 - k) * a ^ k) (n + 1)
    rw [h3, mul_zero, zero_mul, zero_mul, add_zero] at h5
    rw [← h5, sum_range_succ', add_right_comm, ← sum_add_distrib]
    refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) ?_
    · rw [h4, Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.succ_sub_succ]
      ring
    · have h6 : ∀ m : ℕ, qBinomial q m 0 = 1 := by rintro (_ | m) <;> rfl
      rw [h6, h6]
      rfl

/-- For `a = 1` and a variable `x`, the power is the monic polynomial with the roots `-q ^ j`. -/
theorem roots_qPower [IsDomain R] (q : R) (n : ℕ) :
    (qPower X 1 (C q) n).Monic ∧
      (qPower X 1 (C q) n).roots = (Multiset.range n).map fun j => -q ^ j := by
  have h : qPower X 1 (C q) n =
      (((Multiset.range n).map fun j => -q ^ j).map fun r => X - C r).prod := by
    rw [Multiset.map_map]
    refine prod_congr rfl fun j _ => ?_
    rw [one_mul, Function.comp_apply, C_neg, C_pow, sub_neg_eq_add]
  rw [h]
  exact ⟨monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r,
    roots_multiset_prod_X_sub_C _⟩

end Published2.QPowerSanity
