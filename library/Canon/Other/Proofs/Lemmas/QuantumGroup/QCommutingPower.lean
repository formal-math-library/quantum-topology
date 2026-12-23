import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The q-binomial theorem

Powers and divided powers of the sum of two q-commuting elements.
-/

namespace Canon

section Ring

variable {k B : Type*} [CommRing k] [Ring B] [Algebra k B] (p : kˣ) {x y : B}

private lemma mul_pow_qcomm (h : y * x = ((p ^ (-2 : ℤ) : kˣ) : k) • (x * y)) :
    ∀ j : ℕ, y * x ^ j = ((p ^ (-2 * (j : ℤ)) : kˣ) : k) • (x ^ j * y)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, ← mul_assoc, mul_pow_qcomm h j, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The q-binomial theorem: if `y x = p⁻² x y` then `(x + y)^n` is the sum of
`p^(-j(n-j)) [n, j] x^j y^(n-j)`. -/
lemma add_pow_of_qcomm (h : y * x = ((p ^ (-2 : ℤ) : kˣ) : k) • (x * y)) : ∀ n : ℕ,
    (x + y) ^ n = ∑ j ∈ Finset.range (n + 1),
      (((p ^ (-((j : ℤ) * ((n : ℤ) - j))) : kˣ) : k) * qBinom p n j) • (x ^ j * y ^ (n - j))
  | 0 => by simp
  | n + 1 => by
    set c : ℕ → ℕ → k := fun n j =>
      ((p ^ (-((j : ℤ) * ((n : ℤ) - j))) : kˣ) : k) * qBinom p n j with hc
    change (x + y) ^ (n + 1) = ∑ j ∈ Finset.range (n + 1 + 1), c (n + 1) j • _
    have ih : (x + y) ^ n = ∑ j ∈ Finset.range (n + 1), c n j • (x ^ j * y ^ (n - j)) :=
      add_pow_of_qcomm h n
    have hrec : ∀ j, c (n + 1) (j + 1) =
        c n j + ((p ^ (-2 * ((j + 1 : ℕ) : ℤ)) : kˣ) : k) * c n (j + 1) := by
      intro j
      simp only [hc, qBinom_succ_succ', mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      rw [add_comm]
      congr 4 <;> push_cast <;> ring
    have h1 : x * (x + y) ^ n =
        ∑ j ∈ Finset.range (n + 1), c n j • (x ^ (j + 1) * y ^ (n + 1 - (j + 1))) := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, ← mul_assoc, pow_succ', Nat.succ_sub_succ]
    have h2 : y * (x + y) ^ n = ∑ j ∈ Finset.range (n + 1 + 1),
        (((p ^ (-2 * (j : ℤ)) : kˣ) : k) * c n j) • (x ^ j * y ^ (n + 1 - j)) := by
      rw [ih, Finset.mul_sum, Finset.sum_range_succ _ (n + 1)]
      have hz : c n (n + 1) = 0 := by simp [hc, qBinom_eq_zero_of_lt]
      rw [hz, mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [mul_smul_comm, ← mul_assoc, mul_pow_qcomm p h, smul_mul_assoc, smul_smul, mul_comm,
        mul_assoc, ← pow_succ', Nat.succ_sub hj']
    rw [pow_succ', add_mul, h1, h2, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1), ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [hrec, add_smul]
    · simp [hc]

end Ring

section Field

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] (p : kˣ) {x y : B}

/-- The q-binomial theorem for divided powers. -/
lemma inv_qFactorial_smul_add_pow (h : y * x = ((p ^ (-2 : ℤ) : kˣ) : k) • (x * y)) (n : ℕ)
    (hn : ∀ m ≤ n, qFactorial p m ≠ 0) :
    (qFactorial p n)⁻¹ • (x + y) ^ n = ∑ j ∈ Finset.range (n + 1),
      ((p ^ (-((j : ℤ) * ((n : ℤ) - j))) : kˣ) : k) •
        (((qFactorial p j)⁻¹ • x ^ j) * ((qFactorial p (n - j))⁻¹ • y ^ (n - j))) := by
  rw [add_pow_of_qcomm p h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e := qBinom_mul_qFactorial p j (n - j)
  rw [Nat.add_sub_cancel' hj'] at e
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have := hn n le_rfl
  have := hn j hj'
  have := hn (n - j) (Nat.sub_le _ _)
  field_simp
  linear_combination e

end Field

end Canon
