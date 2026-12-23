import Canon.Skein.Quantum.Integer
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace QuantumNat.Sanity

open Finset

/-- `(0)_a = 0`: the empty sum, at every parameter. -/
theorem quantumNat_zero_eq {R : Type*} [CommSemiring R] (a : R) : quantumNat a 0 = 0 := by
  simp [quantumNat]

/-- `(1)_a = 1` at every parameter; the sum starts at the constant term `a^0`. -/
theorem quantumNat_one_eq {R : Type*} [CommSemiring R] (a : R) : quantumNat a 1 = 1 := by
  simp [quantumNat]

/-- `(2)_a = 1 + a`. -/
theorem quantumNat_two_eq {R : Type*} [CommSemiring R] (a : R) : quantumNat a 2 = 1 + a := by
  simp [quantumNat, sum_range_succ]

/-- The recursion `(n+1)_a = (n)_a + a^n`: the top term of `(n+1)_a` is `a^n`. -/
theorem quantumNat_succ_eq {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    quantumNat a (n + 1) = quantumNat a n + a ^ n := by
  simp [quantumNat, sum_range_succ]

/-- The other recursion `(n+1)_a = 1 + a (n)_a`. -/
theorem quantumNat_succ_eq_one_add {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    quantumNat a (n + 1) = 1 + a * quantumNat a n := by
  simp [quantumNat, sum_range_succ', mul_sum, pow_succ', add_comm]

/-- At `a = 1` the quantum integer is the ordinary integer `n`. -/
theorem quantumNat_at_one {R : Type*} [CommSemiring R] (n : ℕ) : quantumNat (1 : R) n = n := by
  simp [quantumNat]

/-- At `a = 0` (outside the parameters of the source) the value is `1` for every `n ≥ 1`. -/
theorem quantumNat_at_zero {R : Type*} [CommSemiring R] (n : ℕ) :
    quantumNat (0 : R) (n + 1) = 1 := by
  rw [quantumNat_succ_eq_one_add]; simp

/-- Integer values: `(3)_2 = 7`, `(4)_3 = 40`, `(2)_{-1} = 0`, `(3)_{-1} = 1`, `(5)_{-2} = 11`. -/
theorem quantumNat_int_values :
    quantumNat (2 : ℤ) 3 = 7 ∧ quantumNat (3 : ℤ) 4 = 40 ∧ quantumNat (-1 : ℤ) 2 = 0 ∧
      quantumNat (-1 : ℤ) 3 = 1 ∧ quantumNat (-2 : ℤ) 5 = 11 := by
  simp [quantumNat, sum_range_succ]

/-- `(a - 1) (n)_a = a^n - 1` in every commutative ring. -/
theorem sub_one_mul_quantumNat {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (a - 1) * quantumNat a n = a ^ n - 1 := by
  induction n with
  | zero => simp [quantumNat]
  | succ n ih => rw [quantumNat_succ_eq, mul_add, ih]; ring

/-- The closed form of the source: for a complex parameter `a ≠ 1`,
`(n)_a = (a^n - 1)/(a - 1)`. -/
theorem quantumNat_eq_div (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    quantumNat a n = (a ^ n - 1) / (a - 1) := by
  rw [eq_div_iff (sub_ne_zero.2 ha), mul_comm, sub_one_mul_quantumNat]

/-- The quantum integers `(k)_{A^4}` of the source, at a complex `A` with `A^4 ≠ 1`:
`(k)_{A^4} = (A^{4k} - 1)/(A^4 - 1)`. -/
theorem quantumNat_pow_four_eq_div (A : ℂ) (hA : A ^ 4 ≠ 1) (k : ℕ) :
    quantumNat (A ^ 4) k = (A ^ (4 * k) - 1) / (A ^ 4 - 1) := by
  rw [quantumNat_eq_div _ hA, pow_mul]

/-- Generic parameter: if no positive power of `a` is `1`, then `(k)_a ≠ 0` for every `k ≥ 1`,
so the quantum factorials are invertible. -/
theorem quantumNat_ne_zero_of_generic (a : ℂ) (ha : ∀ m : ℕ, 0 < m → a ^ m ≠ 1) (k : ℕ)
    (hk : 0 < k) : quantumNat a k ≠ 0 := by
  intro h0
  have h := sub_one_mul_quantumNat a k
  rw [h0, mul_zero] at h
  exact ha k hk (sub_eq_zero.1 h.symm)

/-- Root of unity: if `a` is a primitive `N`-th root of unity with `N ≥ 2`, then `(N)_a = 0`. -/
theorem quantumNat_eq_zero_of_isPrimitiveRoot (a : ℂ) (N : ℕ) (hN : 2 ≤ N)
    (ha : IsPrimitiveRoot a N) : quantumNat a N = 0 := by
  have h := sub_one_mul_quantumNat a N
  rw [ha.pow_eq_one, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (ha.ne_one (by omega)))

/-- Root of unity: if `a` is a primitive `N`-th root of unity, then `(k)_a ≠ 0` for
`0 < k < N`; with the previous test, `N` is the first index at which the quantum integer
vanishes. -/
theorem quantumNat_ne_zero_of_lt_of_isPrimitiveRoot (a : ℂ) (N k : ℕ) (hk : 0 < k) (hkN : k < N)
    (ha : IsPrimitiveRoot a N) : quantumNat a k ≠ 0 := by
  intro h0
  have h := sub_one_mul_quantumNat a k
  rw [h0, mul_zero] at h
  exact ha.pow_ne_one_of_pos_of_lt hk.ne' hkN (sub_eq_zero.1 h.symm)

/-- The smallest root-of-unity case, `a = -1`: `(n)_{-1}` is `0` for even `n` and `1` for odd
`n`. -/
theorem quantumNat_neg_one (n : ℕ) :
    quantumNat (-1 : ℤ) (2 * n) = 0 ∧ quantumNat (-1 : ℤ) (2 * n + 1) = 1 := by
  induction n with
  | zero => simp [quantumNat]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have o : Odd (2 * n + 1) := ⟨n, rfl⟩
    have h2 : quantumNat (-1 : ℤ) (2 * (n + 1)) = 0 := by
      rw [e, quantumNat_succ_eq, h1, o.neg_one_pow]; ring
    refine ⟨h2, ?_⟩
    rw [quantumNat_succ_eq, h2, zero_add, Even.neg_one_pow ⟨n + 1, by ring⟩]

/-- Relation with the second, balanced, type of quantum integer of the source:
`a^{-(n-1)} (n)_{a²} = (a^n - a^{-n})/(a - a^{-1})` for a complex `a` with `a ≠ 0`, `a² ≠ 1`. -/
theorem quantumNat_sq_eq_balanced (a : ℂ) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1) (n : ℕ) :
    (a ^ n)⁻¹ * a * quantumNat (a ^ 2) n = (a ^ n - (a ^ n)⁻¹) / (a - a⁻¹) := by
  have h1 : a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ha2
  have h2 : a - a⁻¹ ≠ 0 := by
    intro h
    apply h1
    have : a ^ 2 - 1 = a * (a - a⁻¹) := by field_simp
    rw [this, h, mul_zero]
  have han : a ^ n ≠ 0 := pow_ne_zero n ha
  rw [quantumNat_eq_div _ ha2, ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp

/-- The unbalanced quantum integer is not the balanced one: at `a = 2`, `(2)_2 = 3`, while
`[2]_2 = (2^2 - 2^{-2})/(2 - 2^{-1}) = 5/2`. -/
theorem quantumNat_two_two_ne_balanced :
    quantumNat (2 : ℚ) 2 = 3 ∧ ((2 : ℚ) ^ 2 - (2 ^ 2)⁻¹) / (2 - 2⁻¹) = 5 / 2 ∧
      quantumNat (2 : ℚ) 2 ≠ ((2 : ℚ) ^ 2 - (2 ^ 2)⁻¹) / (2 - 2⁻¹) := by
  rw [quantumNat_two_eq]
  norm_num

/-- `(n)_a` is not `n` away from `a = 1`, and not the single power `a^{n-1}`:
`(3)_2 = 7`, which is neither `3` nor `4`. -/
theorem quantumNat_two_three_ne : quantumNat (2 : ℤ) 3 ≠ 3 ∧ quantumNat (2 : ℤ) 3 ≠ 2 ^ 2 := by
  simp [quantumNat, sum_range_succ]

/-- The sum `(m+n)_a = (m)_a + a^m (n)_a`. -/
theorem quantumNat_add {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    quantumNat a (m + n) = quantumNat a m + a ^ m * quantumNat a n := by
  induction n with
  | zero => simp [quantumNat_zero_eq]
  | succ n ih => rw [← add_assoc, quantumNat_succ_eq, ih, quantumNat_succ_eq, pow_add]; ring

/-- The product `(mn)_a = (m)_a (n)_{a^m}`. -/
theorem quantumNat_mul {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    quantumNat a (m * n) = quantumNat a m * quantumNat (a ^ m) n := by
  induction n with
  | zero => simp [quantumNat_zero_eq]
  | succ n ih => rw [mul_add, mul_one, quantumNat_add, ih, quantumNat_succ_eq, ← pow_mul]; ring

/-- A ring homomorphism carries `(n)_a` to `(n)_{f a}`. -/
theorem map_quantumNat {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (a : R)
    (n : ℕ) : f (quantumNat a n) = quantumNat (f a) n := by
  simp [quantumNat]

end QuantumNat.Sanity
