import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Identities for quantum integers and Gaussian binomial coefficients

The two Pascal recursions, symmetry, invariance under `q ↦ q⁻¹`, compatibility with ring maps and
the relation with quantum factorials.
-/

namespace Canon

variable {R : Type*} [CommRing R] (q : Rˣ)

lemma qNat_zero : qNat q 0 = 0 := by simp [qNat]

lemma qNat_one : qNat q 1 = 1 := by simp [qNat]

lemma qNat_two : qNat q 2 = (q : R) + ((q⁻¹ : Rˣ) : R) := by
  simp [qNat, Finset.sum_range_succ]

@[simp] lemma qInt_natCast (n : ℕ) : qInt q (n : ℤ) = qNat q n := by simp [qInt]

@[simp] lemma qInt_neg (n : ℤ) : qInt q (-n) = -qInt q n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [qInt, if_pos (by omega), qInt, if_neg (by omega), Int.natAbs_neg, neg_neg]
  · simp [qInt, qNat]
  · rw [qInt, if_neg (by omega), qInt, if_pos (by omega), Int.natAbs_neg]

lemma qNat_inv (n : ℕ) : qNat q⁻¹ n = qNat q n := by
  rw [qNat, ← Finset.sum_range_reflect, qNat]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [inv_zpow, ← zpow_neg]
  congr 3
  omega

lemma qInt_inv (n : ℤ) : qInt q⁻¹ n = qInt q n := by simp [qInt, qNat_inv]

/-- `(q - q⁻¹) [n] = q ^ n - q ^ (-n)`. -/
lemma sub_inv_mul_qNat (n : ℕ) :
    ((q : R) - ((q⁻¹ : Rˣ) : R)) * qNat q n =
      ((q ^ (n : ℤ) : Rˣ) : R) - ((q ^ (-(n : ℤ)) : Rˣ) : R) := by
  have h : ∀ j : ℕ, ((q : R) - ((q⁻¹ : Rˣ) : R)) * ((q ^ ((n : ℤ) - 1 - 2 * j) : Rˣ) : R) =
      ((q ^ ((n : ℤ) - 2 * j) : Rˣ) : R) - ((q ^ ((n : ℤ) - 2 * (j + 1 : ℕ)) : Rˣ) : R) := by
    intro j
    have e₁ : q ^ ((n : ℤ) - 2 * j) = q * q ^ ((n : ℤ) - 1 - 2 * j) := by
      rw [mul_comm q, ← zpow_add_one]; congr 1; ring
    have e₂ : q ^ ((n : ℤ) - 2 * (j + 1 : ℕ)) = q⁻¹ * q ^ ((n : ℤ) - 1 - 2 * j) := by
      rw [mul_comm q⁻¹, ← zpow_sub_one]; congr 1; push_cast; ring
    rw [e₁, e₂, Units.val_mul, Units.val_mul]; ring
  rw [qNat, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_range_sub' (fun j : ℕ => ((q ^ ((n : ℤ) - 2 * j) : Rˣ) : R))]
  rw [Nat.cast_zero, mul_zero, sub_zero, show (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) by ring]

lemma qNat_add (a b : ℕ) : qNat q (a + b) =
    ((q ^ (b : ℤ) : Rˣ) : R) * qNat q a + ((q ^ (-(a : ℤ)) : Rˣ) : R) * qNat q b := by
  simp only [qNat, Finset.mul_sum, Finset.sum_range_add, ← Units.val_mul, ← zpow_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> congr 2 <;> push_cast <;> ring

lemma qFactorial_zero : qFactorial q 0 = 1 := by simp [qFactorial]

lemma qFactorial_succ (n : ℕ) : qFactorial q (n + 1) = qFactorial q n * qNat q (n + 1) := by
  rw [qFactorial, Finset.prod_range_succ, ← qFactorial, qInt_natCast]

lemma qFactorial_inv (n : ℕ) : qFactorial q⁻¹ n = qFactorial q n := by
  simp only [qFactorial, qInt_natCast, qNat_inv]

@[simp] lemma qBinom_zero_right (n : ℕ) : qBinom q n 0 = 1 := by cases n <;> simp [qBinom]

lemma qBinom_zero_succ (k : ℕ) : qBinom q 0 (k + 1) = 0 := by simp [qBinom]

lemma qBinom_succ_succ (n k : ℕ) : qBinom q (n + 1) (k + 1) =
    ((q ^ ((k : ℤ) + 1) : Rˣ) : R) * qBinom q n (k + 1) +
      ((q ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom q n k := by
  simp [qBinom]

lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom q n k = 0
  | 0, k + 1, _ => qBinom_zero_succ q k
  | n + 1, k + 1, h => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt (by omega), qBinom_eq_zero_of_lt (by omega)]
    simp

@[simp] lemma qBinom_self : ∀ n : ℕ, qBinom q n n = 1
  | 0 => qBinom_zero_right q 0
  | n + 1 => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), qBinom_self n]
    simp

/-- The mirrored Pascal recursion. -/
lemma qBinom_succ_succ' : ∀ n k : ℕ, qBinom q (n + 1) (k + 1) =
    ((q ^ (-((k : ℤ) + 1)) : Rˣ) : R) * qBinom q n (k + 1) +
      ((q ^ ((n : ℤ) - k) : Rˣ) : R) * qBinom q n k
  | 0, k => by
    rcases k with _ | k
    · simp [qBinom]
    · simp [qBinom]
  | n + 1, 0 => by
    have h₁ := qBinom_succ_succ' n 0
    have h₂ := qBinom_succ_succ q n 0
    have h₃ := qBinom_succ_succ q (n + 1) 0
    simp only [qBinom_zero_right, mul_one, zero_add] at *
    rw [h₃]
    nth_rw 1 [h₁]
    nth_rw 1 [h₂]
    simp only [mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf
  | n + 1, k + 1 => by
    have h₁ := qBinom_succ_succ' n (k + 1)
    have h₂ := qBinom_succ_succ' n k
    have h₃ := qBinom_succ_succ q n (k + 1)
    have h₄ := qBinom_succ_succ q n k
    rw [qBinom_succ_succ q (n + 1) (k + 1)]
    nth_rw 1 [h₁]
    nth_rw 1 [h₂]
    nth_rw 1 [h₃]
    nth_rw 1 [h₄]
    simp only [mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf

/-- The difference of the two Pascal recursions. -/
lemma qBinom_sub_mul (n k : ℕ) :
    (((q ^ ((k : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((k : ℤ) + 1)) : Rˣ) : R)) * qBinom q n (k + 1) =
      (((q ^ ((n : ℤ) - k) : Rˣ) : R) - ((q ^ ((k : ℤ) - n) : Rˣ) : R)) * qBinom q n k := by
  linear_combination (qBinom_succ_succ' q n k) - (qBinom_succ_succ q n k)

lemma qBinom_inv : ∀ n k : ℕ, qBinom q⁻¹ n k = qBinom q n k
  | _, 0 => by simp
  | 0, k + 1 => by simp [qBinom_zero_succ]
  | n + 1, k + 1 => by
    rw [qBinom_succ_succ, qBinom_succ_succ' q, qBinom_inv n k, qBinom_inv n (k + 1)]
    simp only [inv_zpow, ← zpow_neg, neg_sub]

lemma qBinom_symm : ∀ {n k : ℕ}, k ≤ n → qBinom q n (n - k) = qBinom q n k
  | n, 0, _ => by simp
  | n + 1, k + 1, h => by
    rcases (Nat.succ_le_succ_iff.1 h).eq_or_lt with rfl | hk
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + m + 1 - (k + 1) = m + 1 by omega, qBinom_succ_succ, qBinom_succ_succ' q _ k]
      have h₁ := qBinom_symm (n := k + 1 + m) (k := k) (by omega)
      have h₂ := qBinom_symm (n := k + 1 + m) (k := k + 1) (by omega)
      rw [show k + 1 + m - k = m + 1 by omega] at h₁
      rw [show k + 1 + m - (k + 1) = m by omega] at h₂
      rw [h₁, h₂, add_comm]
      congr 3 <;> congr 1 <;> push_cast <;> ring

/-- `[k + 1] [n, k + 1] = [n - k] [n, k]`. -/
lemma qNat_mul_qBinom : ∀ n k : ℕ,
    qNat q (k + 1) * qBinom q n (k + 1) = qNat q (n - k) * qBinom q n k
  | 0, k => by simp [qBinom_zero_succ, qNat_zero]
  | n + 1, k => by
    rcases lt_or_ge n k with h | h
    · simp [qBinom_eq_zero_of_lt q (show n + 1 < k + 1 by omega), qNat_zero,
        show n + 1 - k = 0 by omega]
    · have key : qNat q (k + 1) * qBinom q (n + 1) (k + 1) = qNat q (n + 1) * qBinom q n k := by
        have hA := qNat_add q (n - k) (k + 1)
        have hB := qNat_mul_qBinom n k
        rw [show n - k + (k + 1) = n + 1 by omega, Nat.cast_sub h] at hA
        rw [qBinom_succ_succ, hA, show -((n : ℤ) - k) = (k : ℤ) - n by ring]
        push_cast
        linear_combination (((q ^ ((k : ℤ) + 1) : Rˣ) : R)) * hB
      rw [key]
      rcases k with _ | k
      · simp
      · have hA := qNat_add q (n - k) (k + 1)
        have hB := qNat_mul_qBinom n k
        rw [show n - k + (k + 1) = n + 1 by omega, Nat.cast_sub (by omega : k ≤ n),
          show -((n : ℤ) - k) = (k : ℤ) - n by ring] at hA
        rw [show n + 1 - (k + 1) = n - k by omega, qBinom_succ_succ, hA]
        push_cast
        linear_combination (((q ^ ((k : ℤ) - n) : Rˣ) : R)) * hB

/-- The alternating q-binomial sum `∑ (-1)^s z^s [r, s]` vanishes at `z = q ^ (1 - r)`. -/
lemma sum_neg_one_pow_mul_qBinom {r : ℕ} (hr : 1 ≤ r) :
    ∑ s ∈ Finset.range (r + 1),
      (-1 : R) ^ s * ((q ^ (-((s : ℤ) * ((r : ℤ) - 1))) : Rˣ) : R) * qBinom q r s = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let g : ℕ → R := fun s => (-1 : R) ^ s * ((q ^ (-((s : ℤ) * (n + 1))) : Rˣ) : R) * qBinom q n s
  have hg : ∀ s, (-1 : R) ^ (s + 1) *
      ((q ^ (-(((s + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1))) : Rˣ) : R) *
        qBinom q (n + 1) (s + 1) = g (s + 1) - g s := by
    intro s
    simp only [g, qBinom_succ_succ', mul_add, ← mul_assoc]
    rw [mul_assoc ((-1 : R) ^ (s + 1)) _ ((q ^ (-((s : ℤ) + 1)) : Rˣ) : R),
      mul_assoc ((-1 : R) ^ (s + 1)) _ ((q ^ ((n : ℤ) - s) : Rˣ) : R),
      ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, pow_succ]
    push_cast
    ring_nf
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun s _ => hg s, Finset.sum_range_sub g]
  simp [g, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]

/-- The form of `sum_neg_one_pow_mul_qBinom` with the opposite power of `q`. -/
lemma sum_neg_one_pow_mul_qBinom' {r : ℕ} (hr : 1 ≤ r) :
    ∑ s ∈ Finset.range (r + 1),
      (-1 : R) ^ s * ((q ^ ((s : ℤ) * ((r : ℤ) - 1)) : Rˣ) : R) * qBinom q r s = 0 := by
  simpa [qBinom_inv, inv_zpow'] using sum_neg_one_pow_mul_qBinom q⁻¹ hr

/-- `[n, k] [k]! [n - k]! = [n]!`, written without subtraction. -/
lemma qBinom_mul_qFactorial : ∀ a b : ℕ,
    qBinom q (a + b) a * qFactorial q a * qFactorial q b = qFactorial q (a + b)
  | 0, b => by simp [qFactorial_zero]
  | a + 1, 0 => by simp [qFactorial_zero]
  | a + 1, b + 1 => by
    have h₁ := qBinom_mul_qFactorial (a + 1) b
    have h₂ := qBinom_mul_qFactorial a (b + 1)
    rw [qFactorial_succ] at h₁ h₂
    rw [show a + (b + 1) = a + 1 + b by ring] at h₂
    rw [show a + 1 + (b + 1) = a + 1 + b + 1 by ring, qBinom_succ_succ q _ a, qFactorial_succ,
      qFactorial_succ q b, qFactorial_succ q (a + 1 + b)]
    rw [show qNat q (a + 1 + b + 1) = qNat q (b + 1 + (a + 1)) by congr 1; ring,
      qNat_add q (b + 1) (a + 1)]
    have e : ((a : ℤ) - ((a + 1 + b : ℕ) : ℤ)) = -((b + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    push_cast at *
    linear_combination (((q ^ ((a : ℤ) + 1) : Rˣ) : R) * qNat q (b + 1)) * h₁ +
      (((q ^ (-((b : ℤ) + 1)) : Rˣ) : R) * qNat q (a + 1)) * h₂

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

lemma map_qNat (n : ℕ) : φ (qNat q n) = qNat (Units.map (φ : R →* S) q) n := by
  simp [qNat, map_sum, ← map_zpow]

lemma map_qInt (n : ℤ) : φ (qInt q n) = qInt (Units.map (φ : R →* S) q) n := by
  unfold qInt
  split_ifs <;> simp [map_qNat]

lemma map_qFactorial (n : ℕ) : φ (qFactorial q n) = qFactorial (Units.map (φ : R →* S) q) n := by
  simp only [qFactorial, qInt_natCast, map_prod, map_qNat]

lemma map_qBinom : ∀ n k : ℕ, φ (qBinom q n k) = qBinom (Units.map (φ : R →* S) q) n k
  | _, 0 => by simp
  | 0, k + 1 => by simp [qBinom_zero_succ]
  | n + 1, k + 1 => by
    simp [qBinom_succ_succ, ← map_qBinom n k, ← map_qBinom n (k + 1), ← map_zpow]

end Map

end Canon
