import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutator

/-!
# Iterated q-commutators of products and powers

The iterated q-commutator with a fixed element is a twisted derivation, so it satisfies a
q-Leibniz rule. If the `(r + 1)`-st iterate on `y` vanishes, the top iterate on `y ^ n` is the
`n`-th power of the top iterate on `y`, up to quantum factorials.

## Main statements

* `Canon.qCommIter_mul`: the q-Leibniz rule.
* `Canon.qFactorial_pow_smul_qCommIter_pow`: the top iterate on a power.
-/

namespace Canon

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] (p : kˣ)

/-- The q-Leibniz rule for iterated q-commutators. -/
theorem qCommIter_mul (μ ν : ℤ) (e x z : B) : ∀ m : ℕ,
    qCommIter p (μ + ν) e (x * z) m = ∑ a ∈ Finset.range (m + 1),
      (((p ^ ((μ + a) * ((m : ℤ) - a)) : kˣ) : k) * qBinom p m a) •
        (qCommIter p μ e x a * qCommIter p ν e z (m - a))
  | 0 => by simp
  | m + 1 => by
    let C : ℕ → ℕ → k := fun m a =>
      ((p ^ ((μ + a) * ((m : ℤ) - a)) : kˣ) : k) * qBinom p m a
    let T : ℕ → B := fun a => qCommIter p μ e x a * qCommIter p ν e z (m + 1 - a)
    have hterm : ∀ a ∈ Finset.range (m + 1),
        e * (C m a • (qCommIter p μ e x a * qCommIter p ν e z (m - a))) -
            ((p ^ (μ + ν + 2 * m) : kˣ) : k) •
              (C m a • (qCommIter p μ e x a * qCommIter p ν e z (m - a)) * e) =
          C m a • T (a + 1) + (((p ^ (μ + 2 * a) : kˣ) : k) * C m a) • T a := by
      intro a ha
      have ha' : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hp : ((p ^ (μ + ν + 2 * m) : kˣ) : k) = ((p ^ (μ + 2 * a) : kˣ) : k) *
          ((p ^ (ν + 2 * ((m - a : ℕ) : ℤ)) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add, Nat.cast_sub ha']
        congr 2
        ring
      simp only [T, Nat.succ_sub_succ, show m + 1 - a = m - a + 1 by omega, qCommIter_succ, hp]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul]
      module
    have hrec : ∀ a ∈ Finset.range (m + 1), C (m + 1) (a + 1) =
        C m a + ((p ^ (μ + 2 * (a + 1 : ℕ)) : kˣ) : k) * C m (a + 1) := by
      intro a _
      simp only [C, qBinom_succ_succ, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      push_cast
      rw [add_comm]
      congr 4 <;> ring
    have h0 : C (m + 1) 0 = ((p ^ (μ + 2 * (0 : ℕ)) : kˣ) : k) * C m 0 := by
      simp only [C, qBinom_zero_right, mul_one, ← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    have htop : C m (m + 1) = 0 := by simp [C, qBinom_eq_zero_of_lt p (Nat.lt_succ_self m)]
    let S : ℕ → B := fun a => (((p ^ (μ + 2 * (a : ℕ)) : kˣ) : k) * C m a) • T a
    have hS : ∑ a ∈ Finset.range (m + 1), S a = ∑ a ∈ Finset.range (m + 1), S (a + 1) + S 0 := by
      rw [← Finset.sum_range_succ' S (m + 1), Finset.sum_range_succ S (m + 1)]
      simp [S, htop]
    have hC : ∑ a ∈ Finset.range (m + 1), C (m + 1) (a + 1) • T (a + 1) =
        ∑ a ∈ Finset.range (m + 1), C m a • T (a + 1) +
          ∑ a ∈ Finset.range (m + 1), S (a + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => by rw [hrec a ha, add_smul]
    change _ = ∑ a ∈ Finset.range (m + 1 + 1), C (m + 1) a • T a
    rw [qCommIter_succ, qCommIter_mul μ ν e x z m, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hS,
      Finset.sum_range_succ' _ (m + 1), hC, h0, add_assoc]

lemma qCommIter_eq_zero_of_le {μ : ℤ} {e x : B} {r : ℕ} (h : qCommIter p μ e x r = 0) {m : ℕ}
    (hm : r ≤ m) : qCommIter p μ e x m = 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => simp [qCommIter_succ, ih]

variable {p} {e y : B} {r : ℕ}

/-- Iterates of length beyond `r n` vanish on `y ^ n`. -/
lemma qCommIter_pow_eq_zero (hy : qCommIter p (-(r : ℤ)) e y (r + 1) = 0) : ∀ {n m : ℕ},
    r * n < m → qCommIter p (-((r * n : ℕ) : ℤ)) e (y ^ n) m = 0
  | 0, m, hm => qCommIter_eq_zero_of_le p (r := 1) (by simp [qCommIter_succ]) (by omega)
  | n + 1, m, hm => by
    rw [pow_succ', show -((r * (n + 1) : ℕ) : ℤ) = -(r : ℤ) + -((r * n : ℕ) : ℤ) by push_cast; ring,
      qCommIter_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases Nat.lt_or_ge r a with ha | ha
    · rw [qCommIter_eq_zero_of_le p hy ha, zero_mul, smul_zero]
    · rw [qCommIter_pow_eq_zero hy (show r * n < m - a by rw [Nat.mul_succ] at hm; omega),
        mul_zero, smul_zero]

/-- The top iterate on `y ^ n` is the power of the top iterate on `y`, up to factorials. -/
theorem qFactorial_pow_smul_qCommIter_pow (hy : qCommIter p (-(r : ℤ)) e y (r + 1) = 0) :
    ∀ n : ℕ, qFactorial p r ^ n • qCommIter p (-((r * n : ℕ) : ℤ)) e (y ^ n) (r * n) =
      qFactorial p (r * n) • qCommIter p (-(r : ℤ)) e y r ^ n
  | 0 => by simp [qFactorial_zero]
  | n + 1 => by
    rw [pow_succ' y, show -((r * (n + 1) : ℕ) : ℤ) = -(r : ℤ) + -((r * n : ℕ) : ℤ) by
      push_cast; ring, qCommIter_mul, Nat.mul_succ, add_comm (r * n) r,
      Finset.sum_eq_single r (fun a ha hne => ?_) (by simp)]
    · rw [neg_add_cancel, zero_mul, zpow_zero, Units.val_one, one_mul, Nat.add_sub_cancel_left,
        ← qBinom_mul_qFactorial p r (r * n), pow_succ, pow_succ' (qCommIter p _ e y r)]
      simp only [mul_smul, ← mul_smul_comm (_ : k) (qCommIter p (-(r : ℤ)) e y r),
        ← qFactorial_pow_smul_qCommIter_pow hy n]
      simp only [mul_smul_comm, smul_smul]
      ring_nf
    · rcases Nat.lt_or_ge r a with h | h
      · rw [qCommIter_eq_zero_of_le p hy h, zero_mul, smul_zero]
      · rw [qCommIter_pow_eq_zero hy (show r * n < r + r * n - a by omega), mul_zero, smul_zero]

end Canon
