/-
Tests for quantum integers, quantum factorials and Gaussian binomial coefficients.
-/
import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `QuantumGroup.qInt`, `QuantumGroup.qFactorial` and `QuantumGroup.qBinomial`

* Values: small quantum integers, factorials and Gaussian binomials for a general unit `v`, in
  the ring of Laurent polynomials (where `v` is the variable), over the rationals at `v = 2`,
  over the integers at `v = -1`, and in `ℤ/5` at `v = 2`, a primitive fourth root of unity,
  where `[2]` vanishes.
* The quotient forms of the sources: `(v - v⁻¹) * [n] = v ^ n - v ^ (-n)`, over a field
  `[n] = (v ^ n - v ^ (-n)) / (v - v⁻¹)`, the Gaussian binomial as a quotient of factorials and
  as the quotient of `(v ^ r - v ^ (-r)) ⋯ (v ^ (r - p + 1) - v ^ (-(r - p + 1)))` by
  `(v ^ p - v ^ (-p)) ⋯ (v - v⁻¹)`; in Laurent polynomials this quotient characterises it.
* Properties: `[-n] = -[n]`, the recursions, invariance under `v ↦ v⁻¹`, both forms of Pascal's
  rule, symmetry, the ordinary integers, factorials and binomial coefficients at `v = 1`, the
  binomial formula `∏ p < r, (1 + v ^ (r - 1 - 2 p) x) = ∑ p, [r choose p] x ^ p`, the relation
  to the unbalanced normalisation in `v ^ 2`, base change along ring homomorphisms, and the
  fact that every value is the evaluation of one Laurent polynomial with integer coefficients.
* The expansion `(1 + v b) ⋯ (1 + v ^ (2 r - 1) b) y = ∑ p, [r choose p] v ^ (-r p) y b ^ p` for
  elements with `b y = v ^ (-2 r) y b` of any algebra, which is how the Gaussian binomials enter
  the quantum torus, and the vanishing of the quantum factorials exactly at roots of unity.
* The agreement with the balanced numbers `balancedInt`, `balancedFactorial` and
  `balancedBinomial` of the quantum group of `sl₂`.
-/

namespace QuantumGroup

section General

variable {R : Type*} [CommRing R] (v : Rˣ)

/-! ### Quantum integers -/

/-- For a natural number `n`, `[n]` is the sum of the `n` powers `v ^ (n - 1 - 2 i)`, `i < n`. -/
theorem qInt_natCast_eq_sum (n : ℕ) :
    qInt v (n : ℤ) = ∑ i ∈ Finset.range n, ((v ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) : Rˣ) : R) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [qInt]
  · have : ((n : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast h)
    simp [qInt, this]

/-- `[-n] = -[n]`. -/
theorem qInt_neg_eq_neg (n : ℤ) : qInt v (-n) = -qInt v n := by
  simp [qInt, Int.sign_neg]

/-- `[0] = 0`. -/
theorem qInt_zero_eq : qInt v 0 = 0 := by
  simp [qInt]

/-- `[1] = 1`. -/
theorem qInt_one_eq : qInt v 1 = 1 := by
  simp [qInt]

/-- `[-1] = -1`. -/
theorem qInt_neg_one_eq : qInt v (-1) = -1 := by
  simp [qInt]

/-- `[2] = v + v⁻¹`. -/
theorem qInt_two_eq : qInt v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  have h := qInt_natCast_eq_sum v 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `[3] = v ^ 2 + 1 + v ^ (-2)`. -/
theorem qInt_three_eq :
    qInt v 3 = ((v ^ (2 : ℤ) : Rˣ) : R) + 1 + ((v ^ (-2 : ℤ) : Rˣ) : R) := by
  have h := qInt_natCast_eq_sum v 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- The recursion `[n + 1] = v * [n] + v ^ (-n)` on natural numbers. -/
theorem qInt_natCast_add_one_eq (n : ℕ) :
    qInt v ((n : ℤ) + 1) = (v : R) * qInt v (n : ℤ) + ((v ^ (-(n : ℤ)) : Rˣ) : R) := by
  have h := qInt_natCast_eq_sum v (n + 1)
  push_cast at h
  rw [h, qInt_natCast_eq_sum, Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Units.val_mul, ← zpow_one_add]
    congr 2
    ring
  · congr 2
    ring

/-- The recursion `[n + 1] = v⁻¹ * [n] + v ^ n` on natural numbers. -/
theorem qInt_natCast_add_one_eq' (n : ℕ) :
    qInt v ((n : ℤ) + 1) = ((v⁻¹ : Rˣ) : R) * qInt v (n : ℤ) + ((v ^ (n : ℤ) : Rˣ) : R) := by
  have h := qInt_natCast_eq_sum v (n + 1)
  push_cast at h
  rw [h, qInt_natCast_eq_sum, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 2
    push_cast
    ring
  · congr 2
    push_cast
    ring

/-- The product with `v - v⁻¹`: `(v - v⁻¹) * [n] = v ^ n - v ^ (-n)` for every integer `n`. This
is the defining formula of the sources, cleared of its denominator. -/
theorem sub_inv_mul_qInt_eq (n : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * qInt v n = ((v ^ n : Rˣ) : R) - ((v ^ (-n) : Rˣ) : R) := by
  have key : ∀ m : ℕ, ((v : R) - ((v⁻¹ : Rˣ) : R)) * qInt v (m : ℤ) =
      ((v ^ (m : ℤ) : Rˣ) : R) - ((v ^ (-(m : ℤ)) : Rˣ) : R) := by
    intro m
    induction m with
    | zero => simp [qInt_zero_eq]
    | succ m ih =>
      have h1 := qInt_natCast_add_one_eq v m
      have h2 := qInt_natCast_add_one_eq' v m
      have e1 : ((v ^ ((m : ℤ) + 1) : Rˣ) : R) = (v : R) * ((v ^ (m : ℤ) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_one_add, add_comm]
      have e2 : ((v ^ (-((m : ℤ) + 1)) : Rˣ) : R) =
          ((v⁻¹ : Rˣ) : R) * ((v ^ (-(m : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
        congr 2
        ring
      push_cast
      rw [e1, e2]
      linear_combination (v : R) * h2 - ((v⁻¹ : Rˣ) : R) * h1
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact key m
  · rw [qInt_neg_eq_neg, mul_neg, key m, neg_neg]
    ring

/-- Powers of a unit multiply by adding exponents. -/
theorem unit_zpow_mul_zpow {a b c : ℤ} (h : a + b = c) :
    ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) = ((v ^ c : Rˣ) : R) := by
  rw [← h, zpow_add, Units.val_mul]

/-- Multiplying a power of a unit by the unit raises the exponent by one. -/
theorem unit_mul_zpow (a : ℤ) : (v : R) * ((v ^ a : Rˣ) : R) = ((v ^ (a + 1) : Rˣ) : R) := by
  rw [zpow_add_one, Units.val_mul, mul_comm]

/-- Multiplying a power of a unit by its inverse lowers the exponent by one. -/
theorem unit_inv_mul_zpow (a : ℤ) :
    ((v⁻¹ : Rˣ) : R) * ((v ^ a : Rˣ) : R) = ((v ^ (a - 1) : Rˣ) : R) := by
  rw [zpow_sub_one, Units.val_mul, mul_comm]

/-- The recursion `[n + 1] = v * [n] + v ^ (-n)` for every integer `n`. -/
theorem qInt_add_one_eq (n : ℤ) :
    qInt v (n + 1) = (v : R) * qInt v n + ((v ^ (-n) : Rˣ) : R) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact qInt_natCast_add_one_eq v m
  · rcases m with _ | m
    · simp [qInt_zero_eq, qInt_one_eq]
    · have h1 : (-(((m + 1 : ℕ) : ℤ)) + 1) = -(m : ℤ) := by push_cast; ring
      have h2 := qInt_natCast_add_one_eq' v m
      have h3 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
      have h4 : (v : R) * ((v ^ (m : ℤ) : Rˣ) : R) =
          ((v ^ (-(-(((m + 1 : ℕ) : ℤ)))) : Rˣ) : R) := by
        rw [unit_mul_zpow, neg_neg, Nat.cast_succ]
      rw [h1, qInt_neg_eq_neg, qInt_neg_eq_neg, ← h4]
      push_cast
      rw [h2]
      linear_combination (qInt v (m : ℤ)) * h3

/-- The recursion `[n + 1] = v⁻¹ * [n] + v ^ n` for every integer `n`. -/
theorem qInt_add_one_eq' (n : ℤ) :
    qInt v (n + 1) = ((v⁻¹ : Rˣ) : R) * qInt v n + ((v ^ n : Rˣ) : R) := by
  have h1 := qInt_add_one_eq v n
  have h2 := sub_inv_mul_qInt_eq v n
  linear_combination h1 + h2

/-- The recursion `[n - 1] = v⁻¹ * [n] - v ^ (-n)`. -/
theorem qInt_sub_one_eq (n : ℤ) :
    qInt v (n - 1) = ((v⁻¹ : Rˣ) : R) * qInt v n - ((v ^ (-n) : Rˣ) : R) := by
  have h1 := qInt_add_one_eq v (n - 1)
  rw [sub_add_cancel] at h1
  have h3 : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := by simp
  have h4 : ((v⁻¹ : Rˣ) : R) * ((v ^ (-(n - 1)) : Rˣ) : R) = ((v ^ (-n) : Rˣ) : R) := by
    rw [unit_inv_mul_zpow]
    congr 2
    ring
  linear_combination (-((v⁻¹ : Rˣ) : R)) * h1 - (qInt v (n - 1)) * h3 - h4

/-- The recursion `[n - 1] = v * [n] - v ^ n`. -/
theorem qInt_sub_one_eq' (n : ℤ) :
    qInt v (n - 1) = (v : R) * qInt v n - ((v ^ n : Rˣ) : R) := by
  have h1 := qInt_add_one_eq' v (n - 1)
  rw [sub_add_cancel] at h1
  have h3 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
  have h4 : (v : R) * ((v ^ (n - 1) : Rˣ) : R) = ((v ^ n : Rˣ) : R) := by
    rw [unit_mul_zpow]
    congr 2
    ring
  linear_combination (-(v : R)) * h1 - (qInt v (n - 1)) * h3 - h4

/-- The addition rule `[m + n] = v ^ n * [m] + v ^ (-m) * [n]`. -/
theorem qInt_add_eq (m n : ℤ) :
    qInt v (m + n) = ((v ^ n : Rˣ) : R) * qInt v m + ((v ^ (-m) : Rˣ) : R) * qInt v n := by
  induction n using Int.induction_on with
  | zero => simp [qInt_zero_eq]
  | succ k ih =>
    have h1 := qInt_add_one_eq v (m + k)
    have h2 := qInt_add_one_eq v (k : ℤ)
    have e1 : (v : R) * ((v ^ (k : ℤ) : Rˣ) : R) = ((v ^ ((k : ℤ) + 1) : Rˣ) : R) :=
      unit_mul_zpow v _
    have e2 : ((v ^ (-m) : Rˣ) : R) * ((v ^ (-(k : ℤ)) : Rˣ) : R) = ((v ^ (-(m + k)) : Rˣ) : R) :=
      unit_zpow_mul_zpow v (by ring)
    rw [← add_assoc, h1, ih, h2]
    linear_combination (qInt v m) * e1 - e2
  | pred k ih =>
    have h1 := qInt_sub_one_eq v (m + -(k : ℤ))
    have h2 := qInt_sub_one_eq v (-(k : ℤ))
    have e1 : ((v⁻¹ : Rˣ) : R) * ((v ^ (-(k : ℤ)) : Rˣ) : R) = ((v ^ (-(k : ℤ) - 1) : Rˣ) : R) :=
      unit_inv_mul_zpow v _
    have e2 : ((v ^ (-m) : Rˣ) : R) * ((v ^ (-(-(k : ℤ))) : Rˣ) : R) =
        ((v ^ (-(m + -(k : ℤ))) : Rˣ) : R) :=
      unit_zpow_mul_zpow v (by ring)
    rw [← add_sub_assoc, h1, ih, h2]
    linear_combination (qInt v m) * e1 + e2

/-- The addition rule in its second form, `[m + n] = v ^ (-n) * [m] + v ^ m * [n]`. -/
theorem qInt_add_eq' (m n : ℤ) :
    qInt v (m + n) = ((v ^ (-n) : Rˣ) : R) * qInt v m + ((v ^ m : Rˣ) : R) * qInt v n := by
  rw [add_comm m n, qInt_add_eq]
  ring

/-- The Chebyshev recursion `[2] * [n] = [n + 1] + [n - 1]`. -/
theorem qInt_two_mul_eq (n : ℤ) : qInt v 2 * qInt v n = qInt v (n + 1) + qInt v (n - 1) := by
  rw [qInt_two_eq, qInt_add_one_eq, qInt_sub_one_eq]
  ring

/-- The quantum integers at `v⁻¹` and at `v` agree. -/
theorem qInt_inv_eq (n : ℤ) : qInt v⁻¹ n = qInt v n := by
  induction n using Int.induction_on with
  | zero => simp [qInt_zero_eq]
  | succ k ih =>
    rw [qInt_add_one_eq, qInt_add_one_eq', ih]
    congr 1
    rw [inv_zpow, ← zpow_neg, neg_neg]
  | pred k ih =>
    rw [qInt_sub_one_eq, qInt_sub_one_eq', ih, inv_inv]
    congr 1
    rw [inv_zpow, ← zpow_neg, neg_neg]

/-- At `v = 1` the quantum integer `[n]` is the integer `n`. -/
theorem qInt_one_unit_eq (n : ℤ) : qInt (1 : Rˣ) n = (n : R) := by
  induction n using Int.induction_on with
  | zero => simp [qInt_zero_eq]
  | succ k ih => rw [qInt_add_one_eq, ih]; simp
  | pred k ih => rw [qInt_sub_one_eq, ih]; simp

/-! ### Quantum factorials -/

/-- `[0]! = 1`. -/
theorem qFactorial_zero_eq : qFactorial v 0 = 1 := by
  simp [qFactorial]

/-- `[n + 1]! = [n]! * [n + 1]`. -/
theorem qFactorial_succ_eq (n : ℕ) :
    qFactorial v (n + 1) = qFactorial v n * qInt v ((n : ℤ) + 1) := by
  simp [qFactorial, Finset.prod_range_succ]

/-- `[1]! = 1`. -/
theorem qFactorial_one_eq : qFactorial v 1 = 1 := by
  simp [qFactorial_succ_eq, qFactorial_zero_eq, qInt_one_eq]

/-- `[2]! = v + v⁻¹`. -/
theorem qFactorial_two_eq : qFactorial v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  have h := qInt_two_eq v
  rw [qFactorial_succ_eq, qFactorial_one_eq, one_mul]
  exact h

/-- `[3]! = (v + v⁻¹) * (v ^ 2 + 1 + v ^ (-2))`. -/
theorem qFactorial_three_eq :
    qFactorial v 3 = ((v : R) + ((v⁻¹ : Rˣ) : R)) *
      (((v ^ (2 : ℤ) : Rˣ) : R) + 1 + ((v ^ (-2 : ℤ) : Rˣ) : R)) := by
  have h := qInt_three_eq v
  rw [qFactorial_succ_eq, qFactorial_two_eq]
  exact congrArg _ h

/-- Cleared of denominators, `[n]!` is the product of the `v ^ l - v ^ (-l)` for `1 ≤ l ≤ n`:
`(v - v⁻¹) ^ n * [n]! = ∏ (v ^ l - v ^ (-l))`. -/
theorem sub_inv_pow_mul_qFactorial_eq (n : ℕ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ n * qFactorial v n =
      ∏ l ∈ Finset.range n,
        (((v ^ ((l : ℤ) + 1) : Rˣ) : R) - ((v ^ (-((l : ℤ) + 1)) : Rˣ) : R)) := by
  induction n with
  | zero => simp [qFactorial_zero_eq]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, ← sub_inv_mul_qInt_eq, qFactorial_succ_eq]
    ring

/-- At `v = 1` the quantum factorial is the ordinary factorial. -/
theorem qFactorial_one_unit_eq (n : ℕ) : qFactorial (1 : Rˣ) n = (n.factorial : R) := by
  induction n with
  | zero => simp [qFactorial_zero_eq]
  | succ n ih =>
    rw [qFactorial_succ_eq, ih, qInt_one_unit_eq, Nat.factorial_succ]
    push_cast
    ring

/-- The quantum factorials at `v⁻¹` and at `v` agree. -/
theorem qFactorial_inv_eq (n : ℕ) : qFactorial v⁻¹ n = qFactorial v n := by
  simp [qFactorial, qInt_inv_eq]

/-! ### Gaussian binomial coefficients -/

/-- The coefficient of `n` over `0` is `1`. -/
theorem qBinomial_zero_right_eq (n : ℕ) : qBinomial v n 0 = 1 := by
  cases n <;> rfl

/-- Pascal's rule: the coefficient of `n + 1` over `k + 1` is `v ^ (-(k + 1))` times that of `n`
over `k + 1` plus `v ^ (n - k)` times that of `n` over `k`. -/
theorem qBinomial_succ_succ_eq (n k : ℕ) :
    qBinomial v (n + 1) (k + 1) =
      ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * qBinomial v n (k + 1) +
        ((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R) * qBinomial v n k :=
  rfl

/-- The coefficient of `n` over `k` vanishes for `k > n`. -/
theorem qBinomial_eq_zero_of_gt {n k : ℕ} (h : n < k) : qBinomial v n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
    rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h))
    rw [qBinomial_succ_succ_eq, ih (Nat.lt_of_succ_lt_succ h),
      ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h))]
    simp

/-- The coefficient of `n` over `n` is `1`. -/
theorem qBinomial_self_eq (n : ℕ) : qBinomial v n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinomial_succ_succ_eq, ih, qBinomial_eq_zero_of_gt v (Nat.lt_succ_self n)]
    simp

/-- The coefficient of `n` over `1` is `[n]`. -/
theorem qBinomial_one_right_eq (n : ℕ) : qBinomial v n 1 = qInt v (n : ℤ) := by
  induction n with
  | zero => simp [qBinomial, qInt_zero_eq]
  | succ n ih =>
    have h := qInt_add_one_eq' v (n : ℤ)
    rw [show (1 : ℕ) = 0 + 1 from rfl, qBinomial_succ_succ_eq, qBinomial_zero_right_eq]
    rw [show (0 + 1 : ℕ) = 1 from rfl, ih]
    push_cast
    rw [h]
    simp

/-- Absorption: `[k + 1]` times the coefficient of `n` over `k + 1` is `[n - k]` times the
coefficient of `n` over `k`. -/
theorem qInt_mul_qBinomial_succ_eq (n k : ℕ) :
    qInt v ((k : ℤ) + 1) * qBinomial v n (k + 1) =
      qInt v ((n : ℤ) - (k : ℤ)) * qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [qBinomial, qInt_zero_eq]
    · simp [qBinomial]
  | succ n ih =>
    rcases k with _ | k
    · have h1 := qBinomial_one_right_eq v (n + 1)
      rw [show (0 + 1 : ℕ) = 1 from rfl, h1, qBinomial_zero_right_eq]
      simp [qInt_one_eq]
    · have hk := ih k
      have hk1 := ih (k + 1)
      have a1 := qInt_add_eq' v ((n : ℤ) - (k : ℤ)) ((k : ℤ) + 1)
      have a2 := qInt_add_eq' v ((n : ℤ) - ((k : ℤ) + 1)) ((k : ℤ) + 1 + 1)
      have e1 : (n : ℤ) - (k : ℤ) + ((k : ℤ) + 1) = (n : ℤ) + 1 := by ring
      have e2 : (n : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 1 + 1) = (n : ℤ) + 1 := by ring
      rw [e1] at a1
      rw [e2] at a2
      rw [qBinomial_succ_succ_eq v n (k + 1), qBinomial_succ_succ_eq v n k]
      push_cast at hk1 ⊢
      have e3 : ((n : ℤ) + 1 - ((k : ℤ) + 1)) = (n : ℤ) - (k : ℤ) := by ring
      rw [e3]
      linear_combination (((v ^ (-((k : ℤ) + 1 + 1)) : Rˣ) : R)) * hk1
        - (qBinomial v n (k + 1)) * a2 + (qBinomial v n (k + 1)) * a1
        + (((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R)) * hk

/-- Pascal's rule in its second form: the coefficient of `n + 1` over `k + 1` is `v ^ (k + 1)`
times that of `n` over `k + 1` plus `v ^ (-(n - k))` times that of `n` over `k`. -/
theorem qBinomial_succ_succ_eq' (n k : ℕ) :
    qBinomial v (n + 1) (k + 1) =
      ((v ^ ((k : ℤ) + 1) : Rˣ) : R) * qBinomial v n (k + 1) +
        ((v ^ (-((n : ℤ) - (k : ℤ))) : Rˣ) : R) * qBinomial v n k := by
  have s1 := sub_inv_mul_qInt_eq v ((k : ℤ) + 1)
  have s2 := sub_inv_mul_qInt_eq v ((n : ℤ) - (k : ℤ))
  have ab := qInt_mul_qBinomial_succ_eq v n k
  rw [qBinomial_succ_succ_eq]
  linear_combination (qBinomial v n (k + 1)) * s1 - (qBinomial v n k) * s2
    - ((v : R) - ((v⁻¹ : Rˣ) : R)) * ab

/-- The factorial formula: for `k ≤ n`, the coefficient of `n` over `k` times `[k]! * [n - k]!`
is `[n]!`. -/
theorem qBinomial_mul_qFactorial_eq {n k : ℕ} (h : k ≤ n) :
    qBinomial v n k * (qFactorial v k * qFactorial v (n - k)) = qFactorial v n := by
  induction k with
  | zero => simp [qBinomial_zero_right_eq, qFactorial_zero_eq]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le h)
    have ab := qInt_mul_qBinomial_succ_eq v n k
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    have e1 : k + 1 + m - (k + 1) = m := by omega
    have e2 : k + 1 + m - k = m + 1 := by omega
    have e3 : ((k + 1 + m : ℕ) : ℤ) - (k : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [e2, qFactorial_succ_eq] at ih'
    rw [e3] at ab
    rw [e1, qFactorial_succ_eq]
    linear_combination ih' + (qFactorial v k * qFactorial v m) * ab

/-- Symmetry: for `k ≤ n` the coefficients of `n` over `n - k` and of `n` over `k` agree. -/
theorem qBinomial_symm_eq {n k : ℕ} (h : k ≤ n) : qBinomial v n (n - k) = qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    rfl
  | succ n ih =>
    rcases k with _ | j
    · simp [qBinomial_self_eq, qBinomial_zero_right_eq]
    · have hj : j ≤ n := Nat.le_of_succ_le_succ h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · simp [qBinomial_self_eq, qBinomial_zero_right_eq]
      · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        have e1 : j + 1 + m + 1 - (j + 1) = m + 1 := by omega
        have e2 : j + 1 + m - j = m + 1 := by omega
        have e3 : j + 1 + m - (j + 1) = m := by omega
        have i1 := ih (k := j) (by omega)
        have i2 := ih (k := j + 1) (by omega)
        rw [e2] at i1
        rw [e3] at i2
        rw [e1, qBinomial_succ_succ_eq', qBinomial_succ_succ_eq, i1, i2]
        have c1 : ((v ^ ((m : ℤ) + 1) : Rˣ) : R) =
            ((v ^ (((j + 1 + m : ℕ) : ℤ) - (j : ℤ)) : Rˣ) : R) := by
          congr 2
          push_cast
          ring
        have c2 : ((v ^ (-(((j + 1 + m : ℕ) : ℤ) - (m : ℤ))) : Rˣ) : R) =
            ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) := by
          congr 2
          push_cast
          ring
        rw [c1, c2]
        ring

/-- The Gaussian binomial coefficients at `v⁻¹` and at `v` agree. -/
theorem qBinomial_inv_eq (n k : ℕ) : qBinomial v⁻¹ n k = qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · rfl
    · rfl
  | succ n ih =>
    rcases k with _ | k
    · rfl
    · rw [qBinomial_succ_succ_eq, qBinomial_succ_succ_eq', ih, ih, inv_zpow, inv_zpow,
        ← zpow_neg, ← zpow_neg, neg_neg]

/-- At `v = 1` the Gaussian binomial coefficient is the ordinary binomial coefficient. -/
theorem qBinomial_one_unit_eq (n k : ℕ) : qBinomial (1 : Rˣ) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [qBinomial]
    · simp [qBinomial]
  | succ n ih =>
    rcases k with _ | k
    · simp [qBinomial]
    · rw [qBinomial_succ_succ_eq, ih, ih, Nat.choose_succ_succ]
      simp [add_comm]

/-- The coefficient of `2` over `1` is `v + v⁻¹`. -/
theorem qBinomial_two_one_eq : qBinomial v 2 1 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  rw [qBinomial_one_right_eq]
  exact qInt_two_eq v

/-- The coefficient of `4` over `2` is `v ^ 4 + v ^ 2 + 2 + v ^ (-2) + v ^ (-4)`. -/
theorem qBinomial_four_two_eq :
    qBinomial v 4 2 = ((v ^ (4 : ℤ) : Rˣ) : R) + ((v ^ (2 : ℤ) : Rˣ) : R) + 2 +
      ((v ^ (-2 : ℤ) : Rˣ) : R) + ((v ^ (-4 : ℤ) : Rˣ) : R) := by
  have e1 : ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have e2 : ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (2 : ℤ) : Rˣ) : R) = ((v ^ (4 : ℤ) : Rˣ) : R) :=
    unit_zpow_mul_zpow v (by norm_num)
  have e3 : ((v ^ (-2 : ℤ) : Rˣ) : R) * ((v ^ (-2 : ℤ) : Rˣ) : R) = ((v ^ (-4 : ℤ) : Rˣ) : R) :=
    unit_zpow_mul_zpow v (by norm_num)
  have e4 : ((v ^ (-1 : ℤ) : Rˣ) : R) * ((v ^ (-1 : ℤ) : Rˣ) : R) = ((v ^ (-2 : ℤ) : Rˣ) : R) :=
    unit_zpow_mul_zpow v (by norm_num)
  have e5 : ((v ^ (1 : ℤ) : Rˣ) : R) * ((v ^ (1 : ℤ) : Rˣ) : R) = ((v ^ (2 : ℤ) : Rˣ) : R) :=
    unit_zpow_mul_zpow v (by norm_num)
  have e6 : ((v ^ (1 : ℤ) : Rˣ) : R) * ((v ^ (-1 : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have b21 : qBinomial v 2 1 = ((v ^ (1 : ℤ) : Rˣ) : R) + ((v ^ (-1 : ℤ) : Rˣ) : R) := by
    rw [qBinomial_two_one_eq]; simp
  have b31 : qBinomial v 3 1 =
      ((v ^ (-1 : ℤ) : Rˣ) : R) * qBinomial v 2 1 + ((v ^ (2 : ℤ) : Rˣ) : R) := by
    have := qBinomial_succ_succ_eq v 2 0
    simpa [qBinomial_zero_right_eq] using this
  have b32 : qBinomial v 3 2 =
      ((v ^ (-2 : ℤ) : Rˣ) : R) + ((v ^ (1 : ℤ) : Rˣ) : R) * qBinomial v 2 1 := by
    have := qBinomial_succ_succ_eq v 2 1
    simpa [qBinomial_self_eq] using this
  have b42 : qBinomial v 4 2 = ((v ^ (-2 : ℤ) : Rˣ) : R) * qBinomial v 3 2 +
      ((v ^ (2 : ℤ) : Rˣ) : R) * qBinomial v 3 1 := by
    have := qBinomial_succ_succ_eq v 3 1
    norm_num at this
    exact this
  rw [b42, b32, b31, b21]
  linear_combination (2 : R) * e1 + e2 + e3 + ((v ^ (2 : ℤ) : Rˣ) : R) * e4 +
    ((v ^ (-2 : ℤ) : Rˣ) : R) * e5 + (((v ^ (2 : ℤ) : Rˣ) : R) + ((v ^ (-2 : ℤ) : Rˣ) : R)) * e6

/-! ### Further properties -/

/-- The relation to the unbalanced quantum integer `1 + a + ⋯ + a ^ (n - 1)` at `a = v ^ 2`:
`v ^ (n - 1) * [n] = ∑ i < n, (v ^ 2) ^ i`. -/
theorem zpow_mul_qInt_eq_geom_sum (n : ℕ) :
    ((v ^ ((n : ℤ) - 1) : Rˣ) : R) * qInt v (n : ℤ) = ∑ i ∈ Finset.range n, ((v : R) ^ 2) ^ i := by
  rw [qInt_natCast_eq_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [unit_zpow_mul_zpow v (c := ((2 * i : ℕ) : ℤ)), zpow_natCast, Units.val_pow_eq_pow_val,
    pow_mul]
  have : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by omega
  rw [this]
  push_cast
  ring

/-- A ring homomorphism `f` carries `[n]` at `v` to `[n]` at the image of `v`. -/
theorem qInt_map_eq {S : Type*} [CommRing S] (f : R →+* S) (n : ℤ) :
    qInt (Units.map (f : R →* S) v) n = f (qInt v n) := by
  simp only [qInt, map_mul, map_sum, map_intCast, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

/-- A ring homomorphism `f` carries `[n]!` at `v` to `[n]!` at the image of `v`. -/
theorem qFactorial_map_eq {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    qFactorial (Units.map (f : R →* S) v) n = f (qFactorial v n) := by
  simp only [qFactorial, map_prod, qInt_map_eq]

/-- A ring homomorphism `f` carries the Gaussian binomial coefficients at `v` to those at the
image of `v`. -/
theorem qBinomial_map_eq {S : Type*} [CommRing S] (f : R →+* S) (n k : ℕ) :
    qBinomial (Units.map (f : R →* S) v) n k = f (qBinomial v n k) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [qBinomial]
    · simp [qBinomial]
  | succ n ih =>
    rcases k with _ | k
    · simp [qBinomial]
    · rw [qBinomial_succ_succ_eq, qBinomial_succ_succ_eq, ih, ih, map_add, map_mul, map_mul,
        ← map_zpow, ← map_zpow, Units.coe_map, Units.coe_map, MonoidHom.coe_coe]

/-- The product formula cleared of its denominator: the coefficient of `r` over `p`, times the
product of the `v ^ (j + 1) - v ^ (-(j + 1))` for `j < p`, is the product of the
`v ^ (r - j) - v ^ (-(r - j))` for `j < p`. -/
theorem prod_sub_mul_qBinomial_eq (r p : ℕ) :
    (∏ j ∈ Finset.range p,
        (((v ^ ((j : ℤ) + 1) : Rˣ) : R) - ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R))) * qBinomial v r p =
      ∏ j ∈ Finset.range p,
        (((v ^ ((r : ℤ) - (j : ℤ)) : Rˣ) : R) - ((v ^ (-((r : ℤ) - (j : ℤ))) : Rˣ) : R)) := by
  induction p with
  | zero => simp [qBinomial_zero_right_eq]
  | succ p ih =>
    have s1 := sub_inv_mul_qInt_eq v ((p : ℤ) + 1)
    have s2 := sub_inv_mul_qInt_eq v ((r : ℤ) - (p : ℤ))
    have ab := qInt_mul_qBinomial_succ_eq v r p
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    linear_combination
      (∏ j ∈ Finset.range p,
        (((v ^ ((j : ℤ) + 1) : Rˣ) : R) - ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R))) *
        (qBinomial v r p * s2 - qBinomial v r (p + 1) * s1 +
          ((v : R) - ((v⁻¹ : Rˣ) : R)) * ab)

/-- Pascal's rule for the unbalanced coefficients `v ^ (k * (n - k)) * [n choose k]`, in the
variable `a = v ^ 2`: the one of `n + 1` over `k + 1` is the one of `n` over `k` plus
`a ^ (k + 1)` times the one of `n` over `k + 1`. -/
theorem pow_mul_qBinomial_succ_succ_eq (n k : ℕ) :
    (v : R) ^ ((k + 1) * (n - k)) * qBinomial v (n + 1) (k + 1) =
      (v : R) ^ (k * (n - k)) * qBinomial v n k +
        ((v : R) ^ 2) ^ (k + 1) *
          ((v : R) ^ ((k + 1) * (n - (k + 1))) * qBinomial v n (k + 1)) := by
  rcases Nat.lt_or_ge n (k + 1) with h | h
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | h'
    · simp [qBinomial_self_eq, qBinomial_eq_zero_of_gt v (Nat.lt_succ_self n)]
    · rw [qBinomial_eq_zero_of_gt v (Nat.succ_lt_succ h'), qBinomial_eq_zero_of_gt v h',
        qBinomial_eq_zero_of_gt v h]
      simp
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    have h1 : k + 1 + d - k = d + 1 := by omega
    have h2 : k + 1 + d - (k + 1) = d := by omega
    have e1 : ((v ^ ((k : ℤ) + 1) : Rˣ) : R) = (v : R) ^ (k + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      rfl
    have e2 : ((v ^ (-(((k + 1 + d : ℕ) : ℤ) - (k : ℤ))) : Rˣ) : R) * (v : R) ^ (d + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      have : -(((k + 1 + d : ℕ) : ℤ) - (k : ℤ)) + ((d + 1 : ℕ) : ℤ) = 0 := by
        push_cast
        ring
      rw [this]
      simp
    rw [h1, h2, qBinomial_succ_succ_eq', e1]
    linear_combination ((v : R) ^ (k * (d + 1)) * qBinomial v (k + 1 + d) k) * e2

/-- The binomial formula for a product of `r` linear factors in balanced form:
`∏ p < r, (1 + v ^ (r - 1 - 2 p) * x) = ∑ p ≤ r, [r choose p] * x ^ p`. -/
theorem prod_one_add_zpow_mul_eq_sum_qBinomial (r : ℕ) (x : R) :
    ∏ p ∈ Finset.range r, (1 + ((v ^ ((r : ℤ) - 1 - 2 * (p : ℤ)) : Rˣ) : R) * x) =
      ∑ p ∈ Finset.range (r + 1), qBinomial v r p * x ^ p := by
  induction r generalizing x with
  | zero => simp [qBinomial_zero_right_eq]
  | succ r ih =>
    have e : ∀ p : ℕ, ((v ^ (((r + 1 : ℕ) : ℤ) - 1 - 2 * ((p + 1 : ℕ) : ℤ)) : Rˣ) : R) * x =
        ((v ^ ((r : ℤ) - 1 - 2 * (p : ℤ)) : Rˣ) : R) * (((v⁻¹ : Rˣ) : R) * x) := by
      intro p
      rw [← mul_assoc, ← zpow_neg_one, unit_zpow_mul_zpow v]
      push_cast
      ring
    have e0 : ((v ^ (((r + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ (r : ℤ) : Rˣ) : R) := by
      congr 2
      push_cast
      ring
    have h1 : ∀ k : ℕ, ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * x ^ (k + 1) =
        (((v⁻¹ : Rˣ) : R) * x) ^ (k + 1) := by
      intro k
      have : (v ^ (-((k : ℤ) + 1)) : Rˣ) = v⁻¹ ^ (k + 1) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        push_cast
        rfl
      rw [this, mul_pow, Units.val_pow_eq_pow_val]
    have h2 : ∀ k : ℕ, ((v ^ ((r : ℤ) - (k : ℤ)) : Rˣ) : R) * x ^ (k + 1) =
        ((v ^ (r : ℤ) : Rˣ) : R) * x * (((v⁻¹ : Rˣ) : R) * x) ^ k := by
      intro k
      have : (v ^ ((r : ℤ) - (k : ℤ)) : Rˣ) = v ^ (r : ℤ) * v⁻¹ ^ k := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        rfl
      rw [this, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
      ring
    have hS : ∑ k ∈ Finset.range (r + 1),
        (((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * qBinomial v r (k + 1) +
          ((v ^ ((r : ℤ) - (k : ℤ)) : Rˣ) : R) * qBinomial v r k) * x ^ (k + 1) =
        ∑ k ∈ Finset.range (r + 1), qBinomial v r (k + 1) * (((v⁻¹ : Rˣ) : R) * x) ^ (k + 1) +
          ((v ^ (r : ℤ) : Rˣ) : R) * x *
            ∑ k ∈ Finset.range (r + 1), qBinomial v r k * (((v⁻¹ : Rˣ) : R) * x) ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination qBinomial v r (k + 1) * h1 k + qBinomial v r k * h2 k
    have hT : ∑ k ∈ Finset.range (r + 1),
        qBinomial v r (k + 1) * (((v⁻¹ : Rˣ) : R) * x) ^ (k + 1) + 1 =
        ∑ k ∈ Finset.range (r + 1), qBinomial v r k * (((v⁻¹ : Rˣ) : R) * x) ^ k := by
      have h := Finset.sum_range_succ' (fun k => qBinomial v r k * (((v⁻¹ : Rˣ) : R) * x) ^ k)
        (r + 1)
      rw [Finset.sum_range_succ _ (r + 1), qBinomial_eq_zero_of_gt v (Nat.lt_succ_self r),
        qBinomial_zero_right_eq] at h
      simp only [zero_mul, add_zero, pow_zero, mul_one] at h
      exact h.symm
    rw [Finset.prod_range_succ']
    simp only [e]
    rw [ih, e0, Finset.sum_range_succ' _ (r + 1), qBinomial_zero_right_eq]
    simp only [qBinomial_succ_succ_eq]
    rw [hS]
    linear_combination (-1 : R) * hT

open Polynomial in
/-- The product of the `r` factors `1 + v ^ (2 p + 1) X`, `p < r`, taken as a list, is the
polynomial `∑ p ≤ r, [r choose p] v ^ (r p) X ^ p`. -/
theorem list_prod_one_add_mul_X_eq_sum_qBinomial (r : ℕ) :
    ((List.range r).map fun p : ℕ =>
        (1 + C ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) * X : R[X])).prod =
      ∑ p ∈ Finset.range (r + 1),
        C (qBinomial v r p * ((v ^ ((r : ℤ) * (p : ℤ)) : Rˣ) : R)) * X ^ p := by
  have h := prod_one_add_zpow_mul_eq_sum_qBinomial (Units.map ((C : R →+* R[X]) : R →* R[X]) v) r
    (C ((v ^ (r : ℤ) : Rˣ) : R) * X)
  have hl : ((List.range r).map fun p : ℕ =>
        (1 + C ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) * X : R[X])).prod =
      ∏ p ∈ Finset.range r, (1 + C ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) * X : R[X]) := by
    rw [← List.toFinset_range, List.prod_toFinset _ (List.nodup_range)]
  rw [hl, ← Finset.prod_range_reflect]
  have e1 : ∀ p ∈ Finset.range r,
      (1 + C ((v ^ (2 * ((r - 1 - p : ℕ) : ℤ) + 1) : Rˣ) : R) * X : R[X]) =
      1 + ((Units.map ((C : R →+* R[X]) : R →* R[X]) v ^ ((r : ℤ) - 1 - 2 * (p : ℤ)) : R[X]ˣ) : R[X]) *
        (C ((v ^ (r : ℤ) : Rˣ) : R) * X) := by
    intro p hp
    have hp' : p < r := Finset.mem_range.mp hp
    rw [← map_zpow, Units.coe_map, ← mul_assoc]
    simp only [MonoidHom.coe_coe]
    rw [← C_mul, unit_zpow_mul_zpow v]
    have : ((r - 1 - p : ℕ) : ℤ) = (r : ℤ) - 1 - p := by omega
    rw [this]
    ring
  rw [Finset.prod_congr rfl e1, h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [qBinomial_map_eq, mul_pow, ← C_pow, ← mul_assoc]
  rw [← C_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

/-- The expansion (4.10) of Berenstein and Zelevinsky in any algebra: if `b * y = v ^ (-2 r) y * b`
then `(1 + v b) (1 + v ^ 3 b) ⋯ (1 + v ^ (2 r - 1) b) y = ∑ p ≤ r, [r choose p] v ^ (-r p) y b ^ p`.
In the quantum torus, for `b` and `y` the basis elements of `b` and of `e`, the left side is the
image of `y` under the automorphism of the source and `v ^ (-r p) y b ^ p` is the basis element
of `e + p b`. -/
theorem list_prod_one_add_smul_mul_eq_sum_qBinomial {A : Type*} [Ring A] [Algebra R A] (r : ℕ)
    (b y : A) (h : b * y = ((v ^ (-(2 * (r : ℤ))) : Rˣ) : R) • (y * b)) :
    ((List.range r).map fun p : ℕ => 1 + ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) • b).prod * y =
      ∑ p ∈ Finset.range (r + 1),
        (qBinomial v r p * ((v ^ (-((r : ℤ) * (p : ℤ))) : Rˣ) : R)) • (y * b ^ p) := by
  have hb : ∀ p : ℕ, b ^ p * y = ((v ^ (-(2 * (r : ℤ) * (p : ℤ))) : Rˣ) : R) • (y * b ^ p) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : ((v ^ (-(2 * (r : ℤ))) : Rˣ) : R) * ((v ^ (-(2 * (r : ℤ) * (p : ℤ))) : Rˣ) : R) =
          ((v ^ (-(2 * (r : ℤ) * ((p + 1 : ℕ) : ℤ))) : Rˣ) : R) :=
        unit_zpow_mul_zpow v (by push_cast; ring)
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, e,
        mul_assoc y, ← pow_succ]
  have hP := congrArg (Polynomial.aeval b) (list_prod_one_add_mul_X_eq_sum_qBinomial v r)
  rw [map_list_prod, List.map_map, map_sum] at hP
  have hf : (Polynomial.aeval b ∘ fun p : ℕ =>
      (1 + Polynomial.C ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) * Polynomial.X : Polynomial R)) =
      fun p : ℕ => 1 + ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) • b := by
    funext p
    simp [Algebra.smul_def]
  rw [hf] at hP
  rw [hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : ((v ^ ((r : ℤ) * (p : ℤ)) : Rˣ) : R) * ((v ^ (-(2 * (r : ℤ) * (p : ℤ))) : Rˣ) : R) =
      ((v ^ (-((r : ℤ) * (p : ℤ))) : Rˣ) : R) :=
    unit_zpow_mul_zpow v (by ring)
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def, smul_mul_assoc,
    hb, smul_smul, mul_assoc, e]

end General

section Field

variable {K : Type*} [Field K] (v : Kˣ)

/-- Over a field in which `v - v⁻¹` does not vanish, the quantum integer is the quotient
`(v ^ n - v ^ (-n)) / (v - v⁻¹)` of the sources. -/
theorem qInt_eq_div_sub_inv (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℤ) :
    qInt v n = ((v : K) ^ n - (v : K) ^ (-n)) / ((v : K) - (v : K)⁻¹) := by
  rw [eq_div_iff hv, mul_comm]
  have h := sub_inv_mul_qInt_eq v n
  simpa using h

/-- Over a field in which `v - v⁻¹` does not vanish, the quantum factorial is the quotient of the
product of the `v ^ l - v ^ (-l)`, `1 ≤ l ≤ n`, by `(v - v⁻¹) ^ n`. -/
theorem qFactorial_eq_prod_div (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℕ) :
    qFactorial v n =
      (∏ l ∈ Finset.range n, ((v : K) ^ ((l : ℤ) + 1) - (v : K) ^ (-((l : ℤ) + 1)))) /
        ((v : K) - (v : K)⁻¹) ^ n := by
  rw [eq_div_iff (pow_ne_zero n hv), mul_comm]
  have h := sub_inv_pow_mul_qFactorial_eq v n
  simpa using h

/-- Over a field, the Gaussian binomial coefficient of `n` over `k ≤ n` is the quotient
`[n]! / ([k]! * [n - k]!)` of the sources, as soon as the denominator does not vanish. -/
theorem qBinomial_eq_qFactorial_div {n k : ℕ} (h : k ≤ n)
    (h0 : qFactorial v k * qFactorial v (n - k) ≠ 0) :
    qBinomial v n k = qFactorial v n / (qFactorial v k * qFactorial v (n - k)) := by
  rw [eq_div_iff h0, qBinomial_mul_qFactorial_eq v h]

/-- Over a field in which `v - v⁻¹` does not vanish, `[n] = 0` exactly when `v ^ (2 * n) = 1`:
quantum integers vanish only at roots of unity. -/
theorem qInt_eq_zero_iff_zpow_eq_one (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℤ) :
    qInt v n = 0 ↔ v ^ (2 * n) = 1 := by
  rw [qInt_eq_div_sub_inv v hv, div_eq_zero_iff]
  simp only [hv, or_false]
  rw [sub_eq_zero, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj]
  constructor
  · intro h
    rw [two_mul, zpow_add]
    nth_rewrite 2 [h]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  · intro h
    rw [two_mul, zpow_add] at h
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h

/-- Over a field in which `v - v⁻¹` does not vanish, `[n]! = 0` exactly when `v ^ (2 * k) = 1`
for some `1 ≤ k ≤ n`: at a root of unity the quantum factorials vanish from some point on, and
otherwise none of them vanishes. -/
theorem qFactorial_eq_zero_iff_exists_pow_eq_one (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℕ) :
    qFactorial v n = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ v ^ (2 * k) = 1 := by
  rw [qFactorial, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, h0⟩
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), Finset.mem_range.mp hk, ?_⟩
    have h := (qInt_eq_zero_iff_zpow_eq_one v hv ((k : ℤ) + 1)).mp h0
    rw [← zpow_natCast]
    push_cast
    exact h
  · rintro ⟨k, hk1, hkn, h1⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    refine ⟨j, Finset.mem_range.mpr hkn, ?_⟩
    refine (qInt_eq_zero_iff_zpow_eq_one v hv ((j : ℤ) + 1)).mpr ?_
    rw [← zpow_natCast] at h1
    push_cast at h1
    exact h1

/-- At a root of unity of a field, `v ^ (2 * l) = 1` with `l ≥ 1` and `v ≠ v⁻¹`, every quantum
factorial `[n]!` with `n ≥ l` vanishes. -/
theorem qFactorial_eq_zero_of_pow_eq_one (hv : (v : K) - (v : K)⁻¹ ≠ 0) {l n : ℕ} (hl : 1 ≤ l)
    (h : v ^ (2 * l) = 1) (hn : l ≤ n) : qFactorial v n = 0 :=
  (qFactorial_eq_zero_iff_exists_pow_eq_one v hv n).mpr ⟨l, hl, hn, h⟩

/-- Over a field the Gaussian binomial coefficient is the quotient
`((v ^ r - v ^ (-r)) ⋯ (v ^ (r - p + 1) - v ^ (-(r - p + 1)))) / ((v ^ p - v ^ (-p)) ⋯ (v - v⁻¹))`
as soon as the factors of the denominator do not vanish. -/
theorem qBinomial_eq_prod_div_prod (r p : ℕ)
    (hv : ∀ j ∈ Finset.range p,
      ((v ^ ((j : ℤ) + 1) : Kˣ) : K) - ((v ^ (-((j : ℤ) + 1)) : Kˣ) : K) ≠ 0) :
    qBinomial v r p =
      (∏ j ∈ Finset.range p,
        (((v ^ ((r : ℤ) - (j : ℤ)) : Kˣ) : K) - ((v ^ (-((r : ℤ) - (j : ℤ))) : Kˣ) : K))) /
        ∏ j ∈ Finset.range p,
          (((v ^ ((j : ℤ) + 1) : Kˣ) : K) - ((v ^ (-((j : ℤ) + 1)) : Kˣ) : K)) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr hv), mul_comm]
  exact prod_sub_mul_qBinomial_eq v r p

end Field

section Values

/-! ### Values over the rationals at `v = 2` -/

/-- Over `ℚ` at `v = 2`: `[2] = 5 / 2`. -/
theorem qInt_two_rat : qInt (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 5 / 2 := by
  rw [qInt_two_eq]
  norm_num

/-- Over `ℚ` at `v = 2` the quantum integer `[2]` is not the integer `2`. -/
theorem qInt_two_rat_ne_two : qInt (Units.mk0 (2 : ℚ) two_ne_zero) 2 ≠ 2 := by
  rw [qInt_two_rat]
  norm_num

/-- Over `ℚ` at `v = 2`: `[3] = 21 / 4`. -/
theorem qInt_three_rat : qInt (Units.mk0 (2 : ℚ) two_ne_zero) 3 = 21 / 4 := by
  rw [qInt_three_eq]
  norm_num

/-- Over `ℚ` at `v = 2`: `[3]! = 105 / 8`. -/
theorem qFactorial_three_rat : qFactorial (Units.mk0 (2 : ℚ) two_ne_zero) 3 = 105 / 8 := by
  rw [qFactorial_three_eq]
  norm_num

/-- Over `ℚ` at `v = 2`: the coefficient of `4` over `2` is `357 / 16`. -/
theorem qBinomial_four_two_rat : qBinomial (Units.mk0 (2 : ℚ) two_ne_zero) 4 2 = 357 / 16 := by
  rw [qBinomial_four_two_eq]
  norm_num

/-- Over the rationals at `v = 2` no factor `2 ^ (j + 1) - 2 ^ (-(j + 1))` vanishes, so every
Gaussian binomial coefficient there is given by the quotient formula. -/
theorem qBinomial_rat_eq_prod_div_prod (r p : ℕ) :
    qBinomial (Units.mk0 (2 : ℚ) two_ne_zero) r p =
      (∏ j ∈ Finset.range p,
        ((2 : ℚ) ^ ((r : ℤ) - (j : ℤ)) - (2 : ℚ) ^ (-((r : ℤ) - (j : ℤ))))) /
        ∏ j ∈ Finset.range p, ((2 : ℚ) ^ ((j : ℤ) + 1) - (2 : ℚ) ^ (-((j : ℤ) + 1))) := by
  have hz : ∀ a : ℤ, (((Units.mk0 (2 : ℚ) two_ne_zero) ^ a : ℚˣ) : ℚ) = (2 : ℚ) ^ a := by
    intro a
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have h := qBinomial_eq_prod_div_prod (Units.mk0 (2 : ℚ) two_ne_zero) r p ?_
  · simpa only [hz] using h
  · intro j _
    rw [hz, hz, sub_ne_zero]
    have h1 : (1 : ℚ) < (2 : ℚ) ^ ((j : ℤ) + 1) :=
      one_lt_zpow₀ (by norm_num) (by positivity)
    have h2 : (2 : ℚ) ^ (-((j : ℤ) + 1)) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num) (by linarith [Int.natCast_nonneg j])
    exact ne_of_gt (lt_trans h2 h1)

/-! ### Values over the integers at `v = -1` -/

/-- Over `ℤ` at `v = -1`: `[2] = -2`. -/
theorem qInt_two_int_neg_one : qInt (-1 : ℤˣ) 2 = -2 := by
  decide

/-- Over `ℤ` at `v = -1`: `[3] = 3`. -/
theorem qInt_three_int_neg_one : qInt (-1 : ℤˣ) 3 = 3 := by
  decide

/-- Over `ℤ` at `v = -1`: `[-3] = -3`. -/
theorem qInt_neg_three_int_neg_one : qInt (-1 : ℤˣ) (-3) = -3 := by
  decide

/-- Over `ℤ` at `v = -1`: `[3]! = -6`. -/
theorem qFactorial_three_int_neg_one : qFactorial (-1 : ℤˣ) 3 = -6 := by
  decide

/-- Over `ℤ` at `v = -1`: the coefficient of `2` over `1` is `-2`. -/
theorem qBinomial_two_one_int_neg_one : qBinomial (-1 : ℤˣ) 2 1 = -2 := by
  decide

/-- Over `ℤ` at `v = -1`: the coefficient of `4` over `2` is `6`. -/
theorem qBinomial_four_two_int_neg_one : qBinomial (-1 : ℤˣ) 4 2 = 6 := by
  decide

/-- Over `ℤ` at `v = -1`: the coefficient of `3` over `5` is `0`. -/
theorem qBinomial_three_five_int_neg_one : qBinomial (-1 : ℤˣ) 3 5 = 0 := by
  decide

/-! ### Values in `ℤ/5` at `v = 2`, a primitive fourth root of unity -/

/-- In `ℤ/5` at `v = 2`, where `v ^ 2 = -1`: `[2] = 0`, although `2 ≠ 0` there. -/
theorem qInt_two_zmod_five : qInt (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 2 = 0 := by
  decide

/-- In `ℤ/5` at `v = 2`: `[3] = 4`. -/
theorem qInt_three_zmod_five : qInt (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 3 = 4 := by
  decide

/-- In `ℤ/5` at `v = 2`: `[2]! = 0`. -/
theorem qFactorial_two_zmod_five :
    qFactorial (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 2 = 0 := by
  decide

/-- In `ℤ/5` at `v = 2` the coefficient of `4` over `2` is `2`: it is defined and not zero
although `[2]! = 0` there. -/
theorem qBinomial_four_two_zmod_five :
    qBinomial (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 4 2 = 2 := by
  decide

/-- In `ℤ/5` at `v = 2` the coefficient of `2` over `1` is `[2] = 0`. -/
theorem qBinomial_two_one_zmod_five :
    qBinomial (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 2 1 = 0 := by
  decide

/-- In `ℤ/5` at `v = 2` the coefficient of `3` over `2` is `[3] = 4`. -/
theorem qBinomial_three_two_zmod_five :
    qBinomial (Units.mk (2 : ZMod 5) 3 (by decide) (by decide)) 3 2 = 4 := by
  decide

/-! ### Values in `ℤ/7` at `v = 3`, a primitive sixth root of unity -/

/-- In `ℤ/7` at `v = 3` the quantum integer `[2]` is `1`. -/
theorem qInt_two_zmod_seven : qInt (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 2 = 1 := by
  decide

/-- In `ℤ/7` at `v = 3` the quantum integer `[3]` vanishes. -/
theorem qInt_three_zmod_seven : qInt (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 3 = 0 := by
  decide

/-- In `ℤ/7` at `v = 3` the quantum integer `[-2]` is `-1`. -/
theorem qInt_neg_two_zmod_seven :
    qInt (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) (-2) = 6 := by
  decide

/-- In `ℤ/7` at `v = 3` the quantum factorial `[4]!` vanishes. -/
theorem qFactorial_four_zmod_seven :
    qFactorial (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 4 = 0 := by
  decide

/-- In `ℤ/7` at `v = 3` the coefficient of `2` over `1` is `1`. -/
theorem qBinomial_two_one_zmod_seven :
    qBinomial (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 2 1 = 1 := by
  decide

/-- In `ℤ/7` at `v = 3` the coefficient of `5` over `2` is `1`. -/
theorem qBinomial_five_two_zmod_seven :
    qBinomial (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 5 2 = 1 := by
  decide

/-- In `ℤ/7` at `v = 3` the coefficient of `6` over `3` is `-2`, although `[3]! = 0` there. -/
theorem qBinomial_six_three_zmod_seven :
    qBinomial (Units.mk (3 : ZMod 7) 5 (by decide) (by decide)) 6 3 = 5 := by
  decide

/-! ### Values in the ring of Laurent polynomials, where `v` is the variable -/

open LaurentPolynomial in
/-- The variable `T` of the ring of Laurent polynomials over `ℤ`, as a unit with inverse `T⁻¹`. -/
noncomputable def laurentVar : (LaurentPolynomial ℤ)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

open LaurentPolynomial in
/-- The powers of the variable are the monomials `T ^ a`. -/
theorem laurentVar_zpow (a : ℤ) :
    ((laurentVar ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, T_add]
    rfl
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
    rfl

open LaurentPolynomial in
/-- In Laurent polynomials `[n] = T ^ (n - 1) + T ^ (n - 3) + ⋯ + T ^ (1 - n)`. -/
theorem qInt_laurentVar (n : ℕ) :
    qInt laurentVar (n : ℤ) =
      ∑ i ∈ Finset.range n, (T ((n : ℤ) - 1 - 2 * (i : ℤ)) : LaurentPolynomial ℤ) := by
  rw [qInt_natCast_eq_sum]
  exact Finset.sum_congr rfl fun i _ => laurentVar_zpow _

open LaurentPolynomial in
/-- In Laurent polynomials `[2] = T + T⁻¹`. -/
theorem qInt_two_laurentVar : qInt laurentVar 2 = T 1 + T (-1) := by
  rw [qInt_two_eq]
  rfl

open LaurentPolynomial in
/-- In Laurent polynomials `[3] = T ^ 2 + 1 + T ^ (-2)`. -/
theorem qInt_three_laurentVar : qInt laurentVar 3 = T 2 + 1 + T (-2) := by
  rw [qInt_three_eq, laurentVar_zpow, laurentVar_zpow]

open LaurentPolynomial in
/-- In Laurent polynomials the quantum integer `[2]` is not the integer `2`. -/
theorem qInt_two_laurentVar_ne_two : qInt laurentVar 2 ≠ 2 := by
  rw [qInt_two_laurentVar]
  intro h
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h
  have h2 : ((2 : LaurentPolynomial ℤ)).coeff 1 = 0 := by
    rw [show (2 : LaurentPolynomial ℤ) = C 2 by simp]
    simp
  simp only [h2] at h1
  simp at h1

open LaurentPolynomial in
/-- In Laurent polynomials the coefficient of `4` over `2` is
`T ^ 4 + T ^ 2 + 2 + T ^ (-2) + T ^ (-4)`. -/
theorem qBinomial_four_two_laurentVar :
    qBinomial laurentVar 4 2 = T 4 + T 2 + 2 + T (-2) + T (-4) := by
  rw [qBinomial_four_two_eq, laurentVar_zpow, laurentVar_zpow, laurentVar_zpow, laurentVar_zpow]

open LaurentPolynomial in
/-- In Laurent polynomials the coefficient of `3` over `2` is the quantum integer `[3]`, that
is `T ^ 2 + 1 + T ^ (-2)`: it equals the coefficient of `3` over `1`. -/
theorem qBinomial_three_two_laurentVar :
    qBinomial laurentVar 3 2 = T 2 + 1 + T (-2) := by
  have h := qBinomial_symm_eq laurentVar (show 1 ≤ 3 by norm_num)
  rw [show (3 - 1 : ℕ) = 2 from rfl] at h
  rw [h, qBinomial_one_right_eq]
  exact qInt_three_laurentVar

open LaurentPolynomial in
/-- In Laurent polynomials `T ^ a - T ^ (-a)` is not zero for `a ≠ 0`. -/
theorem T_sub_T_neg_ne_zero (a : ℤ) (h : a ≠ 0) : (T a : LaurentPolynomial ℤ) - T (-a) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff a) h0
  have : ¬ (-a = a) := by omega
  simp [this] at h1

open LaurentPolynomial in
/-- In the ring of Laurent polynomials the Gaussian binomial coefficient of `r` over `p` is the
only element whose product with `∏ j < p, (T ^ (j + 1) - T ^ (-(j + 1)))` is
`∏ j < p, (T ^ (r - j) - T ^ (-(r - j)))`: the quotient of these two products is a Laurent
polynomial, and it is this coefficient. -/
theorem eq_qBinomial_laurentVar_iff (r p : ℕ) (f : LaurentPolynomial ℤ) :
    (∏ j ∈ Finset.range p, ((T ((j : ℤ) + 1) : LaurentPolynomial ℤ) - T (-((j : ℤ) + 1)))) * f =
        ∏ j ∈ Finset.range p,
          ((T ((r : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ) - T (-((r : ℤ) - (j : ℤ)))) ↔
      f = qBinomial laurentVar r p := by
  have key := prod_sub_mul_qBinomial_eq laurentVar r p
  simp only [laurentVar_zpow] at key
  have hne : (∏ j ∈ Finset.range p,
      ((T ((j : ℤ) + 1) : LaurentPolynomial ℤ) - T (-((j : ℤ) + 1)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => T_sub_T_neg_ne_zero _ (by omega)
  constructor
  · intro h
    exact mul_left_cancel₀ hne (h.trans key.symm)
  · rintro rfl
    exact key

open LaurentPolynomial in
/-- Evaluation at a unit `v` of a commutative ring sends the variable of the ring of Laurent
polynomials to `v`. -/
theorem map_eval_laurentVar {R : Type*} [CommRing R] (v : Rˣ) :
    Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom R) v : LaurentPolynomial ℤ →+* R) :
      LaurentPolynomial ℤ →* R) laurentVar = v := by
  ext
  rw [Units.coe_map]
  change LaurentPolynomial.eval₂ (Int.castRingHom R) v (T 1) = _
  rw [eval₂_T, zpow_one]

/-- Every quantum integer is the value at `v` of one Laurent polynomial with integer
coefficients, the quantum integer of the variable. -/
theorem qInt_eq_eval_laurentVar {R : Type*} [CommRing R] (v : Rˣ) (n : ℤ) :
    qInt v n = LaurentPolynomial.eval₂ (Int.castRingHom R) v (qInt laurentVar n) := by
  rw [← qInt_map_eq, map_eval_laurentVar]

/-- Every quantum factorial is the value at `v` of one Laurent polynomial with integer
coefficients, the quantum factorial of the variable. -/
theorem qFactorial_eq_eval_laurentVar {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    qFactorial v n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) v (qFactorial laurentVar n) := by
  rw [← qFactorial_map_eq, map_eval_laurentVar]

/-- Every Gaussian binomial coefficient is the value at `v` of one Laurent polynomial with
integer coefficients, the Gaussian binomial coefficient of the variable. -/
theorem qBinomial_eq_eval_laurentVar {R : Type*} [CommRing R] (v : Rˣ) (n k : ℕ) :
    qBinomial v n k =
      LaurentPolynomial.eval₂ (Int.castRingHom R) v (qBinomial laurentVar n k) := by
  rw [← qBinomial_map_eq, map_eval_laurentVar]

end Values

section Balanced

/-! ### The balanced numbers of `U_h(sl₂)`

`balancedInt`, `balancedFactorial` and `balancedBinomial` are the same quantum numbers; the last one
takes integers as upper entries. -/

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Link: the quantum integer is `balancedInt`. -/
theorem qInt_eq_balancedInt (n : ℤ) : qInt v n = balancedInt v n := rfl

/-- Link: the quantum factorial is `balancedFactorial`. -/
theorem qFactorial_eq_balancedFactorial (n : ℕ) : qFactorial v n = balancedFactorial v n := rfl

/-- Link: the Gaussian binomial coefficient is `balancedBinomial` at a natural upper entry. -/
theorem qBinomial_eq_balancedBinomial (n k : ℕ) : qBinomial v n k = balancedBinomial v n k := by
  have bal : ∀ a b : ℕ, balancedBinomial v (a : ℤ) b =
      ((v ^ (-((b : ℤ) * ((a : ℤ) - b))) : Rˣ) : R) * qBinomialNat (v ^ 2) a b := fun _ _ => rfl
  induction n generalizing k with
  | zero => cases k <;> rw [bal] <;> simp [qBinomialNat, qBinomial]
  | succ n ih =>
    cases k with
    | zero => rw [bal]; simp [qBinomialNat, qBinomial]
    | succ k =>
      rw [bal, qBinomialNat, qBinomial_succ_succ_eq', ih, ih, bal, bal, mul_add, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_natCast v 2, ← zpow_natCast (v ^ ((2 : ℕ) : ℤ)), ← zpow_mul, ← zpow_add,
        ← zpow_add, ← zpow_add, add_comm]
      congr 4 <;> push_cast <;> ring

end Balanced

end QuantumGroup
