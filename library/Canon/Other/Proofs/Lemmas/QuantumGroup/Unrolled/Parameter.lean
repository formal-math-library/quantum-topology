import Canon.Other.Proofs.QuantumGroup.Unrolled.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutingPower

/-!
# Arithmetic of the root of unity `exp (π i / r)`
-/

noncomputable section

open Complex

namespace Canon

variable (r : ℕ)

/-- The root of unity `q` as a unit, to use the quantum integers of a unit. -/
def qRoot : ℂˣ := Units.mk0 (qPow r 1) (qPow_ne_zero r 1)

@[simp] lemma coe_qRoot : (qRoot r : ℂ) = qPow r 1 := rfl

lemma qPow_sub (x y : ℂ) : qPow r (x - y) = qPow r x / qPow r y := by
  rw [sub_eq_add_neg, qPow_add, qPow_neg, div_eq_mul_inv]

lemma qPow_mul_neg (x : ℂ) : qPow r x * qPow r (-x) = 1 := by
  rw [← qPow_add, add_neg_cancel, qPow_zero]

lemma qPow_nat_mul (n : ℕ) (x : ℂ) : qPow r (n * x) = qPow r x ^ n := by
  rw [qPow, qPow, ← exp_nat_mul]; congr 1; ring

lemma qPow_int_mul (n : ℤ) (x : ℂ) : qPow r (n * x) = qPow r x ^ n := by
  rw [qPow, qPow, ← exp_int_mul]; congr 1; ring

lemma qRoot_zpow (n : ℤ) : ((qRoot r ^ n : ℂˣ) : ℂ) = qPow r n := by
  rw [Units.val_zpow_eq_zpow_val, coe_qRoot, ← qPow_int_mul, mul_one]

@[simp] lemma qBracket_zero : qBracket r 0 = 0 := by simp [qBracket]

variable {r}

lemma qPow_eq_one_iff (hr : r ≠ 0) {x : ℂ} : qPow r x = 1 ↔ ∃ n : ℤ, x = 2 * r * n := by
  rw [qPow, exp_eq_one_iff]
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hc : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine exists_congr fun n => ?_
  rw [div_eq_iff hr']
  constructor
  · intro h
    refine mul_left_cancel₀ hc ?_
    rw [h]; ring
  · rintro rfl; ring

lemma qBracket_eq_zero_iff (hr : r ≠ 0) {x : ℂ} : qBracket r x = 0 ↔ ∃ n : ℤ, x = r * n := by
  rw [qBracket, sub_eq_zero]
  have h : qPow r x = qPow r (-x) ↔ qPow r (2 * x) = 1 := by
    rw [two_mul, qPow_add, qPow_neg, ← mul_eq_one_iff_eq_inv₀ (qPow_ne_zero r x)]
  rw [h, qPow_eq_one_iff hr]
  exact exists_congr fun n => ⟨fun e => by linear_combination e / 2, fun e => by rw [e]; ring⟩

lemma qBracket_natCast_ne_zero {j : ℕ} (h0 : 0 < j) (hj : j < r) : qBracket r j ≠ 0 := by
  rw [ne_eq, qBracket_eq_zero_iff (by omega)]
  rintro ⟨n, hn⟩
  have : (j : ℤ) = r * n := by exact_mod_cast hn
  rcases lt_trichotomy n 0 with h | h | h
  · nlinarith
  · subst h; omega
  · nlinarith

lemma qBracket_one_ne_zero [r.AtLeastTwo] : qBracket r 1 ≠ 0 := by
  simpa using qBracket_natCast_ne_zero (r := r) (j := 1) one_pos Nat.AtLeastTwo.prop

lemma qPow_self [r.AtLeastTwo] : qPow r (r : ℂ) = -1 := by
  rw [qPow, mul_div_assoc, div_self (Nat.cast_ne_zero.2 (NeZero.ne r)), mul_one, exp_pi_mul_I]

lemma sub_inv_qRoot : (qRoot r : ℂ) - ((qRoot r)⁻¹ : ℂˣ) = qBracket r 1 := by
  rw [Units.val_inv_eq_inv_val, coe_qRoot, qBracket, qPow_neg]

lemma qBracket_one_mul_qNat (n : ℕ) : qBracket r 1 * qNat (qRoot r) n = qBracket r n := by
  rw [← sub_inv_qRoot, sub_inv_mul_qNat, qRoot_zpow, qRoot_zpow, qBracket]; simp

lemma qNat_qRoot_ne_zero {j : ℕ} (h0 : 0 < j) (hj : j < r) : qNat (qRoot r) j ≠ 0 := by
  intro h
  exact qBracket_natCast_ne_zero h0 hj (by rw [← qBracket_one_mul_qNat, h, mul_zero])

lemma qNat_self [r.AtLeastTwo] : qNat (qRoot r) r = 0 := by
  have h : qBracket r (r : ℂ) = 0 := (qBracket_eq_zero_iff (NeZero.ne r)).2 ⟨1, by simp⟩
  rw [← qBracket_one_mul_qNat] at h
  exact (mul_eq_zero.1 h).resolve_left qBracket_one_ne_zero

lemma qFactorial_qRoot_ne_zero {n : ℕ} (hn : n < r) : qFactorial (qRoot r) n ≠ 0 := by
  rw [qFactorial, Finset.prod_ne_zero_iff]
  intro j hj
  rw [qInt_natCast]
  exact qNat_qRoot_ne_zero j.succ_pos (by have := Finset.mem_range.1 hj; omega)

lemma qBinom_self_eq_zero [r.AtLeastTwo] : ∀ {j : ℕ}, 0 < j → j < r → qBinom (qRoot r) r j = 0
  | j + 1, _, hj => by
    have h : qNat (qRoot r) (r - j) * qBinom (qRoot r) r j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simp [qNat_self]
      · rw [qBinom_self_eq_zero h0 (by omega), mul_zero]
    rw [← qNat_mul_qBinom] at h
    exact (mul_eq_zero.1 h).resolve_left (qNat_qRoot_ne_zero j.succ_pos hj)

variable {B : Type*} [Ring B] [Algebra ℂ B] {x y : B}

/-- If `y x = q² x y` then the `r`-th power is additive on `x` and `y`. -/
lemma add_pow_self_of_qcomm [r.AtLeastTwo] (h : y * x = qPow r 2 • (x * y)) :
    (x + y) ^ r = x ^ r + y ^ r := by
  have h' : y * x = (((qRoot r)⁻¹ ^ (-2 : ℤ) : ℂˣ) : ℂ) • (x * y) := by
    rw [h, inv_zpow, ← zpow_neg, qRoot_zpow]; norm_num
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [add_pow_of_qcomm _ h', Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro j hj hj0
    rw [qBinom_inv, qBinom_self_eq_zero (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj),
      mul_zero, zero_smul]
  · intro h0; exact absurd (Finset.mem_range.2 hr) h0

/-- Powers of a product of two q-commuting elements. -/
lemma exists_mul_pow_of_qcomm {c : ℂ} (h : y * x = c • (x * y)) :
    ∀ n : ℕ, ∃ d : ℂ, (x * y) ^ n = d • (x ^ n * y ^ n)
  | 0 => ⟨1, by simp⟩
  | n + 1 => by
    have hy : ∀ m : ℕ, y ^ m * x = c ^ m • (x * y ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
          mul_assoc, ← pow_succ']
    obtain ⟨d, hd⟩ := exists_mul_pow_of_qcomm h n
    refine ⟨d * c ^ n, ?_⟩
    rw [pow_succ, hd, smul_mul_assoc, mul_assoc, ← mul_assoc (y ^ n), hy, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc, ← pow_succ, mul_assoc (x ^ (n + 1)),
      ← pow_succ]

end Canon
