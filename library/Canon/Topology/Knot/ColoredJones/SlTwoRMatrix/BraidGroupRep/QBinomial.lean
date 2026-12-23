import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Claims
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases


noncomputable section

namespace QBinomial

open QuantumSlTwo

abbrev vv : RatFunc ℚ := RatFunc.X ^ (2 : ℤ)

theorem X_ne_zero' : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero

theorem vv_ne_zero : vv ≠ 0 := zpow_ne_zero _ X_ne_zero'

theorem X_zpow_two_mul (e : ℤ) : (RatFunc.X : RatFunc ℚ) ^ (2 * e) = vv ^ e := zpow_mul _ _ _

theorem qBracket_eq (n : ℤ) : qBracket n = vv ^ n - (vv ^ n)⁻¹ := by
  rw [qBracket, zpow_neg, X_zpow_two_mul]

theorem X_pow_ne_one {m : ℕ} (hm : 0 < m) : (RatFunc.X : RatFunc ℚ) ^ m ≠ 1 := by
  intro h
  have hp : (Polynomial.X : Polynomial ℚ) ^ m = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa [RatFunc.algebraMap_X] using h
  have := congrArg Polynomial.natDegree hp
  simp at this
  omega

theorem X_zpow_ne_one {m : ℤ} (hm : m ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ m ≠ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast]
    exact X_pow_ne_one (by omega)
  · rw [zpow_neg, zpow_natCast, inv_ne_one]
    exact X_pow_ne_one (by omega)

@[simp] theorem qBracket_zero : qBracket 0 = 0 := by simp [qBracket]

theorem qBracket_neg (n : ℤ) : qBracket (-n) = -qBracket n := by
  simp only [qBracket, mul_neg, neg_neg]
  ring

theorem qBracket_ne_zero {n : ℤ} (hn : n ≠ 0) : qBracket n ≠ 0 := by
  intro h
  rw [qBracket, sub_eq_zero] at h
  have h4 : (RatFunc.X : RatFunc ℚ) ^ (2 * n - -(2 * n)) = 1 := by
    rw [zpow_sub₀ X_ne_zero', h, div_self (zpow_ne_zero _ X_ne_zero')]
  exact X_zpow_ne_one (by omega) h4

@[simp] theorem qFalling_zero_right (n : ℤ) : qFalling n 0 = 1 := by simp [qFalling]

theorem qFalling_of_neg {n k : ℤ} (hk : k < 0) : qFalling n k = 0 := by
  simp [qFalling, not_le.mpr hk]

theorem qFalling_natCast (n : ℤ) (k : ℕ) :
    qFalling n k = ∏ i ∈ Finset.range k, qBracket (n - i) := by
  simp [qFalling]

theorem qFalling_succ (n : ℤ) (k : ℕ) :
    qFalling n (k + 1) = qFalling n k * qBracket (n - k) := by
  rw [← Nat.cast_one, ← Nat.cast_add, qFalling_natCast, qFalling_natCast,
    Finset.prod_range_succ]

theorem qFalling_succ' (n : ℤ) (k : ℕ) :
    qFalling n (k + 1) = qBracket n * qFalling (n - 1) k := by
  rw [← Nat.cast_one, ← Nat.cast_add, qFalling_natCast, qFalling_natCast,
    Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring

theorem qFalling_add (n : ℤ) (a b : ℕ) :
    qFalling n ((a : ℤ) + b) = qFalling n a * qFalling (n - a) b := by
  rw [← Nat.cast_add, qFalling_natCast, qFalling_natCast, qFalling_natCast,
    Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem qFalling_eq_zero_of_lt {n k : ℤ} (hn : 0 ≤ n) (hk : n < k) : qFalling n k = 0 := by
  rw [qFalling, if_pos (by omega)]
  apply Finset.prod_eq_zero (i := n.toNat)
  · simp only [Finset.mem_range]
    omega
  · rw [Int.toNat_of_nonneg hn, sub_self, qBracket_zero]

theorem qFalling_self_ne_zero {k : ℤ} (hk : 0 ≤ k) : qFalling k k ≠ 0 := by
  rw [qFalling, if_pos hk, Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_range] at hi
  exact qBracket_ne_zero (by omega)

theorem qFalling_eq_qBinom_mul (n k : ℤ) : qFalling n k = qBinom n k * qFalling k k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [qFalling_of_neg hk]
  · rw [qBinom, div_mul_cancel₀ _ (qFalling_self_ne_zero hk)]

@[simp] theorem qBinom_zero_right (n : ℤ) : qBinom n 0 = 1 := by simp [qBinom]

theorem qBinom_of_neg {n k : ℤ} (hk : k < 0) : qBinom n k = 0 := by
  simp [qBinom, qFalling_of_neg hk]

theorem qBinom_self {n : ℤ} (hn : 0 ≤ n) : qBinom n n = 1 :=
  div_self (qFalling_self_ne_zero hn)

theorem qBinom_eq_zero_of_lt {n k : ℤ} (hn : 0 ≤ n) (hk : n < k) : qBinom n k = 0 := by
  simp [qBinom, qFalling_eq_zero_of_lt hn hk]

theorem qFalling_self_split {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    qFalling n n = qFalling n k * qFalling (n - k) (n - k) := by
  have h := qFalling_add n k.toNat (n - k).toNat
  rw [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg (by omega)] at h
  rw [← h]
  congr 1
  ring

theorem qBinom_eq_div {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    qBinom n k = qFalling n n / (qFalling k k * qFalling (n - k) (n - k)) := by
  have h1 := qFalling_self_ne_zero hk
  have h2 := qFalling_self_ne_zero (show 0 ≤ n - k by omega)
  rw [qBinom, qFalling_self_split hk hkn]
  field_simp

theorem qBinom_symm {n : ℤ} (hn : 0 ≤ n) (k : ℤ) : qBinom n k = qBinom n (n - k) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [qBinom_of_neg hk, qBinom_eq_zero_of_lt hn (by omega)]
  rcases lt_or_ge n k with hkn | hkn
  · rw [qBinom_eq_zero_of_lt hn hkn, qBinom_of_neg (by omega)]
  rw [qBinom_eq_div hk hkn, qBinom_eq_div (by omega) (by omega), sub_sub_cancel, mul_comm]

theorem qBracket_pascal (n k : ℤ) :
    qBracket (n + 1) = vv ^ k * qBracket (n + 1 - k) + (vv ^ (n + 1 - k))⁻¹ * qBracket k := by
  have hv := vv_ne_zero
  have hA := zpow_ne_zero n hv
  have hB := zpow_ne_zero k hv
  simp only [qBracket_eq, zpow_add₀ hv, zpow_sub₀ hv, zpow_one]
  generalize vv ^ n = A at hA ⊢
  generalize vv ^ k = B at hB ⊢
  generalize vv = w at hv ⊢
  field_simp
  ring

theorem qBracket_pascal' (n k : ℤ) :
    qBracket (n + 1) = (vv ^ k)⁻¹ * qBracket (n + 1 - k) + vv ^ (n + 1 - k) * qBracket k := by
  have hv := vv_ne_zero
  have hA := zpow_ne_zero n hv
  have hB := zpow_ne_zero k hv
  simp only [qBracket_eq, zpow_add₀ hv, zpow_sub₀ hv, zpow_one]
  generalize vv ^ n = A at hA ⊢
  generalize vv ^ k = B at hB ⊢
  generalize vv = w at hv ⊢
  field_simp
  ring

theorem qBinom_add_one_of_bracket (n k : ℤ) (hk : 0 < k) (A B : RatFunc ℚ)
    (h : qBracket (n + 1) = A * qBracket (n + 1 - k) + B * qBracket k) :
    qBinom (n + 1) k = A * qBinom n k + B * qBinom n (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  have hD := qFalling_self_ne_zero (show (0 : ℤ) ≤ j by omega)
  have hB := qBracket_ne_zero (show (j : ℤ) + 1 ≠ 0 by omega)
  have hkk : qFalling ((j : ℤ) + 1) ((j : ℤ) + 1) = qBracket ((j : ℤ) + 1) * qFalling j j := by
    rw [qFalling_succ']
    simp
  rw [qBinom, qBinom, qBinom, hkk, add_sub_cancel_right, qFalling_succ', qFalling_succ,
    add_sub_cancel_right, h]
  have e : (n + 1 - ((j : ℤ) + 1)) = n - j := by ring
  rw [e]
  field_simp

theorem qBinom_add_one (n k : ℤ) :
    qBinom (n + 1) k =
      RatFunc.X ^ (2 * k) * qBinom n k + RatFunc.X ^ (-(2 * (n + 1 - k))) * qBinom n (k - 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [qBinom_of_neg hk, qBinom_of_neg hk, qBinom_of_neg (by omega)]
    simp
  rcases eq_or_lt_of_le hk with hk0 | hk0
  · subst hk0
    simp [qBinom_of_neg (show (-1 : ℤ) < 0 by omega)]
  rw [zpow_neg, X_zpow_two_mul, X_zpow_two_mul]
  exact qBinom_add_one_of_bracket n k hk0 _ _ (qBracket_pascal n k)

theorem qBinom_add_one' (n k : ℤ) :
    qBinom (n + 1) k =
      RatFunc.X ^ (-(2 * k)) * qBinom n k + RatFunc.X ^ (2 * (n + 1 - k)) * qBinom n (k - 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [qBinom_of_neg hk, qBinom_of_neg hk, qBinom_of_neg (by omega)]
    simp
  rcases eq_or_lt_of_le hk with hk0 | hk0
  · subst hk0
    simp [qBinom_of_neg (show (-1 : ℤ) < 0 by omega)]
  rw [zpow_neg, X_zpow_two_mul, X_zpow_two_mul]
  exact qBinom_add_one_of_bracket n k hk0 _ _ (qBracket_pascal' n k)

end QBinomial
