/-
Two finite q-series identities at a root of unity.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums

/-!
# Finite q-series identities at a root of unity

At a primitive `N`-th root of unity `q` the symbols `(q)ₙ`, `n < N`, do not vanish.  The inner
sums of the state sums of the small knots collapse by two identities: the q-binomial theorem
divided by `(q)_M`, and the transformation that expands a product in the second sum by the first.

## Main results

* `VolumeConjecture.Expansion.sum_div_qPochhammer_eq_prod`: the q-binomial theorem.
* `VolumeConjecture.Expansion.sum_div_qPochhammer_eq_quotient`: its case `z = q ^ (c + 1)`.
* `VolumeConjecture.Expansion.sum_div_qPochhammer_eq_one`: its case `z = q`.
* `VolumeConjecture.Expansion.sum_sq_div_qPochhammer_eq`: the transformation.
* `VolumeConjecture.Expansion.sum_sq_div_qPochhammer_eq_single`: its case of one term.
-/

noncomputable section

open Finset Canon

namespace VolumeConjecture.Expansion

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- **The q-binomial theorem** at a root of unity. -/
theorem sum_div_qPochhammer_eq_prod (hq : IsPrimitiveRoot q N) {M : ℕ} (hM : M < N) (z : K) :
    ∑ a ∈ range (M + 1),
        (-1) ^ a * q ^ a.choose 2 * z ^ a / (qPochhammer q a * qPochhammer q (M - a)) =
      (∏ r ∈ range M, (1 - z * q ^ r)) / qPochhammer q M := by
  have h : ∀ a ∈ range (M + 1),
      (-1) ^ a * q ^ a.choose 2 * z ^ a / (qPochhammer q a * qPochhammer q (M - a)) =
        MelvinMorton.gaussian q M a * q ^ a.choose 2 * (-z) ^ a / qPochhammer q M := by
    intro a ha
    rw [mem_range] at ha
    rw [div_eq_div_iff (mul_ne_zero (Kashaev.qPochhammer_ne_zero hq (by omega))
      (Kashaev.qPochhammer_ne_zero hq (by omega))) (Kashaev.qPochhammer_ne_zero hq hM),
      ← Kashaev.gaussian_mul_qPochhammer q M a (by omega), neg_pow z]
    ring
  rw [sum_congr rfl h, ← sum_div, Kashaev.sum_gaussian_mul_pow]
  simp only [neg_mul, ← sub_eq_add_neg]

/-- A symbol continued by further factors. -/
theorem qPochhammer_mul_prod (q : K) (c m : ℕ) :
    qPochhammer q c * ∏ r ∈ range m, (1 - q ^ (c + 1) * q ^ r) = qPochhammer q (c + m) := by
  rw [Kashaev.qPochhammer_add]
  exact congrArg _ (prod_congr rfl fun r _ => by ring)

/-- The q-binomial theorem at a power of `q`. -/
theorem sum_div_qPochhammer_eq_quotient (hq : IsPrimitiveRoot q N) {M : ℕ} (hM : M < N) {c : ℕ}
    (hc : c < N) :
    ∑ a ∈ range (M + 1),
        (-1) ^ a * q ^ a.choose 2 * (q ^ (c + 1)) ^ a / (qPochhammer q a * qPochhammer q (M - a)) =
      qPochhammer q (c + M) / (qPochhammer q c * qPochhammer q M) := by
  rw [sum_div_qPochhammer_eq_prod hq hM, ← qPochhammer_mul_prod q c M,
    mul_div_mul_left _ _ (Kashaev.qPochhammer_ne_zero hq hc)]

/-- The q-binomial theorem at `z = q`. -/
theorem sum_div_qPochhammer_eq_one (hq : IsPrimitiveRoot q N) {M : ℕ} (hM : M < N) :
    ∑ a ∈ range (M + 1),
        (-1) ^ a * q ^ (a + 1).choose 2 / (qPochhammer q a * qPochhammer q (M - a)) = 1 := by
  rw [sum_congr rfl fun a _ => by
      rw [Nat.choose_succ_succ' a, Nat.choose_one_right, add_comm a, pow_add, ← mul_assoc],
    sum_div_qPochhammer_eq_prod hq hM q, div_eq_one_iff_eq (Kashaev.qPochhammer_ne_zero hq hM),
    qPochhammer]
  exact prod_congr rfl fun r _ => by rw [pow_succ']

/-- The exponent of a shifted index. -/
private theorem choose_two_add (a l c : ℕ) :
    (a + l + 1).choose 2 + c * (a + l) =
      (a + 1).choose 2 + c * a + (l.choose 2 + (a + 1 + c) * l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.choose_succ_succ' l, Nat.choose_one_right, ← add_assoc a l 1,
      Nat.choose_succ_succ' (a + l + 1), Nat.choose_one_right]
    linarith

/-- Two consecutive triangular numbers make a square. -/
private theorem choose_two_add_choose_two (a : ℕ) : a.choose 2 + (a + 1).choose 2 = a * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.choose_succ_succ' (a + 1), Nat.choose_succ_succ' a, Nat.choose_one_right,
      Nat.choose_one_right] at *
    linarith

/-- **The transformation of the sum of squares.** A single sum with three symbols below is a sum
with two symbols below and one product above. -/
theorem sum_sq_div_qPochhammer_eq (hq : IsPrimitiveRoot q N) {M c : ℕ} (hM : M + c < N) (z : K) :
    ∑ a ∈ range (M + 1),
        q ^ (a * a) * z ^ a /
          (qPochhammer q a * qPochhammer q (a + c) * qPochhammer q (M - a)) =
      (∑ j ∈ range (M + 1), (-1) ^ j * q ^ ((j + 1).choose 2 + c * j) *
          (∏ r ∈ range j, (1 - z * (q ^ c)⁻¹ * q ^ r)) /
            (qPochhammer q j * qPochhammer q (M - j))) / qPochhammer q (M + c) := by
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  set u := z * (q ^ c)⁻¹
  have hj : ∀ j ∈ range (M + 1), (-1) ^ j * q ^ ((j + 1).choose 2 + c * j) *
        (∏ r ∈ range j, (1 - u * q ^ r)) / (qPochhammer q j * qPochhammer q (M - j)) =
      ∑ i ∈ range (j + 1), (-1) ^ i * q ^ i.choose 2 * u ^ i /
        (qPochhammer q i * qPochhammer q (j - i)) *
          ((-1) ^ j * q ^ ((j + 1).choose 2 + c * j) / qPochhammer q (M - j)) := by
    intro j hj
    rw [mem_range] at hj
    rw [← sum_mul, sum_div_qPochhammer_eq_prod hq (by omega)]
    ring
  rw [sum_congr rfl hj, sum_comm' (t' := range (M + 1)) (s' := fun i => Ico i (M + 1))
    fun j i => by simp only [mem_range, mem_Ico]; omega, sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hsum : ∑ l ∈ range (M - a + 1), (-1) ^ l * q ^ l.choose 2 * (q ^ (a + 1 + c)) ^ l /
      (qPochhammer q l * qPochhammer q (M - a - l)) =
        qPochhammer q (M + c) / (qPochhammer q (a + c) * qPochhammer q (M - a)) := by
    rw [show a + 1 + c = a + c + 1 by omega,
      sum_div_qPochhammer_eq_quotient hq (by omega) (show a + c < N by omega),
      show a + c + (M - a) = M + c by omega]
  rw [sum_Ico_eq_sum_range, show M + 1 - a = M - a + 1 by omega]
  rw [sum_congr rfl fun l hl => show _ = (-1) ^ a * q ^ a.choose 2 * u ^ a / qPochhammer q a *
      ((-1) ^ a * q ^ ((a + 1).choose 2 + c * a)) *
      ((-1) ^ l * q ^ l.choose 2 * (q ^ (a + 1 + c)) ^ l /
        (qPochhammer q l * qPochhammer q (M - a - l))) by
    rw [choose_two_add, Nat.add_sub_cancel_left, Nat.sub_add_eq, pow_add (-1 : K), pow_add q, ← pow_mul,
      pow_add q (l.choose 2)]
    ring, ← mul_sum, hsum]
  have h1 : ((-1 : K) ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [show u ^ a = z ^ a * (q ^ (c * a))⁻¹ by rw [mul_pow, inv_pow, ← pow_mul], ← choose_two_add_choose_two, pow_add,
    pow_add q ((a + 1).choose 2)]
  have := hp _ hM
  have := hp a (by omega)
  have := hp (a + c) (by omega)
  have := hp (M - a) (by omega)
  field_simp
  rw [h1, mul_one]

/-- The transformation leaves one term when `z = q ^ c`. -/
theorem sum_sq_div_qPochhammer_eq_single (hq : IsPrimitiveRoot q N) {M c : ℕ} (hM : M + c < N) :
    ∑ a ∈ range (M + 1), q ^ (a * a) * (q ^ c) ^ a /
        (qPochhammer q a * qPochhammer q (a + c) * qPochhammer q (M - a)) =
      (qPochhammer q M * qPochhammer q (M + c))⁻¹ := by
  rw [sum_sq_div_qPochhammer_eq hq hM, sum_eq_single_of_mem 0 (by simp)]
  · simp [qPochhammer, div_eq_mul_inv, mul_comm]
  · intro j _ hj
    rw [mul_inv_cancel₀ (pow_ne_zero _ (hq.ne_zero (by omega))),
      prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero hj)) (by simp)]
    simp

end VolumeConjecture.Expansion

end
