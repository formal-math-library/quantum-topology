/-
Values of the recoupling coefficients on two small blocks of the fusion basis.
-/
import Canon.QuantumRep.Models.Fusion
import Canon.Lemmas.TuraevViro.QNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Recoupling coefficients on two blocks

The recoupling coefficients `QuantumRep.FusionModel.recoupling` are quotients of tetrahedral and trihedral
coefficients.  This file evaluates them in the two cases that the infinite order computation in
the model needs:

* four legs of the colour `a` at the level `r = a + 3`, where the inner colour is `0` or `2`: up
  to a common sign the four coefficients are `1 / t`, `-1 / ((t^2 - 1) t^2)`, `-(t^2 - 1)^2` and
  `-1 / t` with `t = [2]` (`QuantumRep.FusionModel.recoupling_top`);
* legs of the colours `1, 2, 2, 1`, where the inner colour is `0` or `2` in one tree and `1` or `3`
  in the other (`QuantumRep.FusionModel.recoupling_mixed`, `QuantumRep.FusionModel.recoupling_mixed'`).

The quantum integers are those of `A ^ 2`.
-/

namespace QuantumRep.FusionModel

open TuraevViro QuantumGroup

variable {K : Type*} [Field K]

/-- `[n + 1]! = [n]! [m]` for an integer `m` equal to `n + 1`. -/
theorem qFactorial_succ_of_eq (v : Kˣ) (n : ℕ) (m : ℤ) (h : m = n + 1) :
    qFactorial v (n + 1) = qFactorial v n * qInt v m := by
  rw [h, qFactorial_succ]

/-- `[n + 1] [n - 1] = [n]^2 - 1`. -/
theorem qInt_succ_mul_pred (v : Kˣ) (n : ℤ) :
    qInt v (n + 1) * qInt v (n - 1) = qInt v n ^ 2 - 1 := by
  have h := qInt_mul_qInt_sub_cyclic v (n + 1) n 1
  have e1 : (1 : ℤ) - (n + 1) = -n := by ring
  have e2 : n + 1 - n = (1 : ℤ) := by ring
  rw [e1, e2, qInt_neg, qInt_one] at h
  linear_combination h

/-- The tetrahedral coefficient, with the half sums over the faces and the quadrilaterals and the
range of summation given by hypotheses. -/
theorem tet_eq_of (A : Kˣ) {i j k l m n T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ lo hi : ℕ}
    (h₁ : (i + j + k) / 2 = T₁) (h₂ : (i + m + n) / 2 = T₂) (h₃ : (j + l + n) / 2 = T₃)
    (h₄ : (k + l + m) / 2 = T₄) (g₁ : (i + j + l + m) / 2 = Q₁) (g₂ : (i + k + l + n) / 2 = Q₂)
    (g₃ : (j + k + m + n) / 2 = Q₃) (hlo : max (max T₁ T₂) (max T₃ T₄) = lo)
    (hhi : min (min Q₁ Q₂) Q₃ = hi) :
    tet A i j k l m n =
      qFactorial (A ^ 2) (Q₁ - T₁) * qFactorial (A ^ 2) (Q₂ - T₁) * qFactorial (A ^ 2) (Q₃ - T₁) *
            (qFactorial (A ^ 2) (Q₁ - T₂) * qFactorial (A ^ 2) (Q₂ - T₂) *
              qFactorial (A ^ 2) (Q₃ - T₂)) *
            (qFactorial (A ^ 2) (Q₁ - T₃) * qFactorial (A ^ 2) (Q₂ - T₃) *
              qFactorial (A ^ 2) (Q₃ - T₃)) *
            (qFactorial (A ^ 2) (Q₁ - T₄) * qFactorial (A ^ 2) (Q₂ - T₄) *
              qFactorial (A ^ 2) (Q₃ - T₄)) /
          (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
            qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n) *
        ∑ z ∈ Finset.Icc lo hi,
          (-1) ^ z * qFactorial (A ^ 2) (z + 1) /
            (qFactorial (A ^ 2) (z - T₁) * qFactorial (A ^ 2) (z - T₂) *
              qFactorial (A ^ 2) (z - T₃) * qFactorial (A ^ 2) (z - T₄) *
              qFactorial (A ^ 2) (Q₁ - z) * qFactorial (A ^ 2) (Q₂ - z) *
              qFactorial (A ^ 2) (Q₃ - z)) := by
  subst h₁ h₂ h₃ h₄ g₁ g₂ g₃ hlo hhi
  simp only [tet, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]

/-! ### The colours `a, a, a, a` with `a = b + 2` -/

/-- `θ(a, a, 0) = (-1)^a [a + 1]` for `a = b + 2`. -/
theorem theta_top_zero (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0) :
    theta A (b + 2) (b + 2) 0 = (-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 3) := by
  have e1 : (b + 2 + (b + 2) + 0) / 2 = b + 2 := by omega
  have e2 : (b + 2 + (b + 2) - 0) / 2 = b + 2 := by omega
  have e3 : (b + 2 + 0 - (b + 2)) / 2 = 0 := by omega
  have e4 : (0 + (b + 2) - (b + 2)) / 2 = 0 := by omega
  have f3 : qFactorial (A ^ 2) (b + 2 + 1) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  rw [theta, e1, e2, e3, e4, qFactorial_zero, f3, pow_add]
  field_simp

/-- `θ(a, a, 2) = (-1)^(a+1) [a + 2] [a + 1] / ([a] [2])` for `a = b + 2`. -/
theorem theta_top_two (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0)
    (h2 : qInt (A ^ 2) 2 ≠ 0) :
    theta A (b + 2) (b + 2) 2 = -((-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 4) *
      qInt (A ^ 2) ((b : ℤ) + 3) / (qInt (A ^ 2) ((b : ℤ) + 2) * qInt (A ^ 2) 2)) := by
  have e1 : (b + 2 + (b + 2) + 2) / 2 = b + 3 := by omega
  have e2 : (b + 2 + (b + 2) - 2) / 2 = b + 1 := by omega
  have e3 : (b + 2 + 2 - (b + 2)) / 2 = 1 := by omega
  have e4 : (2 + (b + 2) - (b + 2)) / 2 = 1 := by omega
  have f2 : qFactorial (A ^ 2) (b + 2) = qFactorial (A ^ 2) (b + 1) *
      qInt (A ^ 2) ((b : ℤ) + 2) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f3 : qFactorial (A ^ 2) (b + 3) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f4 : qFactorial (A ^ 2) (b + 3 + 1) = qFactorial (A ^ 2) (b + 3) *
      qInt (A ^ 2) ((b : ℤ) + 4) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f : qFactorial (A ^ 2) 2 = qInt (A ^ 2) 2 := by rw [qFactorial_two, qInt_two]
  rw [f2] at hb
  have hb0 := left_ne_zero_of_mul hb
  have hb1 := right_ne_zero_of_mul hb
  rw [theta, e1, e2, e3, e4, qFactorial_one, f4, f3, f2, f, pow_add]
  field_simp

/-- The tetrahedral coefficient of `(a, a, 0, a, a, 0)` is `(-1)^a [a + 1]`, for `a = b + 2`. -/
theorem tet_top_zero_zero (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0) :
    tet A (b + 2) (b + 2) 0 (b + 2) (b + 2) 0 = (-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 3) := by
  have s1 : 2 * b + 4 - (b + 2) = b + 2 := by omega
  have f3 : qFactorial (A ^ 2) (b + 2 + 1) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  rw [tet_eq_of A (T₁ := b + 2) (T₂ := b + 2) (T₃ := b + 2) (T₄ := b + 2) (Q₁ := 2 * b + 4)
    (Q₂ := b + 2) (Q₃ := b + 2) (lo := b + 2) (hi := b + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, s1, qFactorial_zero, f3,
    pow_add]
  field_simp

/-- The tetrahedral coefficient of `(a, a, 2, a, a, 0)` is `θ(a, a, 2)`, for `a = b + 2`. -/
theorem tet_top_two_zero (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0)
    (h2 : qInt (A ^ 2) 2 ≠ 0) :
    tet A (b + 2) (b + 2) 2 (b + 2) (b + 2) 0 = -((-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 4) *
      qInt (A ^ 2) ((b : ℤ) + 3) / (qInt (A ^ 2) ((b : ℤ) + 2) * qInt (A ^ 2) 2)) := by
  have s1 : 2 * b + 4 - (b + 3) = b + 1 := by omega
  have s2 : 2 * b + 4 - (b + 2) = b + 2 := by omega
  have s3 : b + 3 - (b + 2) = 1 := by omega
  have f2 : qFactorial (A ^ 2) (b + 2) = qFactorial (A ^ 2) (b + 1) *
      qInt (A ^ 2) ((b : ℤ) + 2) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f3 : qFactorial (A ^ 2) (b + 3) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f4 : qFactorial (A ^ 2) (b + 3 + 1) = qFactorial (A ^ 2) (b + 3) *
      qInt (A ^ 2) ((b : ℤ) + 4) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f : qFactorial (A ^ 2) 2 = qInt (A ^ 2) 2 := by rw [qFactorial_two, qInt_two]
  rw [f2] at hb
  have hb0 := left_ne_zero_of_mul hb
  have hb1 := right_ne_zero_of_mul hb
  rw [tet_eq_of A (T₁ := b + 3) (T₂ := b + 2) (T₃ := b + 2) (T₄ := b + 3) (Q₁ := 2 * b + 4)
    (Q₂ := b + 3) (Q₃ := b + 3) (lo := b + 3) (hi := b + 3) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, s1, s2, s3, qFactorial_zero,
    qFactorial_one, f4, f3, f2, f, pow_add]
  field_simp

/-- The tetrahedral coefficient of `(a, a, 0, a, a, 2)` is `θ(a, a, 2)`, for `a = b + 2`. -/
theorem tet_top_zero_two (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0)
    (h2 : qInt (A ^ 2) 2 ≠ 0) :
    tet A (b + 2) (b + 2) 0 (b + 2) (b + 2) 2 = -((-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 4) *
      qInt (A ^ 2) ((b : ℤ) + 3) / (qInt (A ^ 2) ((b : ℤ) + 2) * qInt (A ^ 2) 2)) := by
  have s1 : 2 * b + 4 - (b + 3) = b + 1 := by omega
  have s2 : 2 * b + 4 - (b + 2) = b + 2 := by omega
  have s3 : b + 3 - (b + 2) = 1 := by omega
  have f2 : qFactorial (A ^ 2) (b + 2) = qFactorial (A ^ 2) (b + 1) *
      qInt (A ^ 2) ((b : ℤ) + 2) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f3 : qFactorial (A ^ 2) (b + 3) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f4 : qFactorial (A ^ 2) (b + 3 + 1) = qFactorial (A ^ 2) (b + 3) *
      qInt (A ^ 2) ((b : ℤ) + 4) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f : qFactorial (A ^ 2) 2 = qInt (A ^ 2) 2 := by rw [qFactorial_two, qInt_two]
  rw [f2] at hb
  have hb0 := left_ne_zero_of_mul hb
  have hb1 := right_ne_zero_of_mul hb
  rw [tet_eq_of A (T₁ := b + 2) (T₂ := b + 3) (T₃ := b + 3) (T₄ := b + 2) (Q₁ := 2 * b + 4)
    (Q₂ := b + 3) (Q₃ := b + 3) (lo := b + 3) (hi := b + 3) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, s1, s2, s3, qFactorial_zero,
    qFactorial_one, f4, f3, f2, f, pow_add]
  field_simp

/-- The tetrahedral coefficient of `(a, a, 2, a, a, 2)` at a level `a + 3`, where `[a + 3] = 0`:
it is `(-1)^(a+1) [a + 2] [a + 1] / ([a]^3 [2]^2)`, for `a = b + 2`. -/
theorem tet_top_two_two (A : Kˣ) (b : ℕ) (hb : qFactorial (A ^ 2) (b + 2) ≠ 0)
    (h2 : qInt (A ^ 2) 2 ≠ 0) (h5 : qInt (A ^ 2) ((b : ℤ) + 5) = 0) :
    tet A (b + 2) (b + 2) 2 (b + 2) (b + 2) 2 = -((-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 4) *
      qInt (A ^ 2) ((b : ℤ) + 3) / (qInt (A ^ 2) ((b : ℤ) + 2) ^ 3 * qInt (A ^ 2) 2 ^ 2)) := by
  have s1 : 2 * b + 4 - (b + 3) = b + 1 := by omega
  have s2 : b + 4 - (b + 3) = 1 := by omega
  have s3 : 2 * b + 4 - (b + 4) = b := by omega
  have f2 : qFactorial (A ^ 2) (b + 2) = qFactorial (A ^ 2) (b + 1) *
      qInt (A ^ 2) ((b : ℤ) + 2) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f3 : qFactorial (A ^ 2) (b + 3) = qFactorial (A ^ 2) (b + 2) *
      qInt (A ^ 2) ((b : ℤ) + 3) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f4 : qFactorial (A ^ 2) (b + 3 + 1) = qFactorial (A ^ 2) (b + 3) *
      qInt (A ^ 2) ((b : ℤ) + 4) := qFactorial_succ_of_eq _ _ _ (by push_cast; ring)
  have f5 : qFactorial (A ^ 2) (b + 4 + 1) = 0 := by
    rw [qFactorial_succ_of_eq (A ^ 2) (b + 4) ((b : ℤ) + 5) (by push_cast; ring), h5, mul_zero]
  have f : qFactorial (A ^ 2) 2 = qInt (A ^ 2) 2 := by rw [qFactorial_two, qInt_two]
  have hI : Finset.Icc (b + 3) (b + 4) = {b + 3, b + 4} := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [f2] at hb
  have hb0 := left_ne_zero_of_mul hb
  have hb1 := right_ne_zero_of_mul hb
  rw [tet_eq_of A (T₁ := b + 3) (T₂ := b + 3) (T₃ := b + 3) (T₄ := b + 3) (Q₁ := 2 * b + 4)
    (Q₂ := b + 4) (Q₃ := b + 4) (lo := b + 3) (hi := b + 4) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI,
    Finset.sum_pair (by omega)]
  simp only [Nat.sub_self, s1, s2, s3, qFactorial_zero, qFactorial_one, f5, f4, f3, f2, f,
    pow_add, mul_zero, zero_div, add_zero]
  field_simp

/-! ### The level `a + 3` -/

/-- `[2] ≠ 0` at a level `r ≥ 3`. -/
theorem qInt_two_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) (hr : 3 ≤ r) :
    qInt (A ^ 2) 2 ≠ 0 := by
  simpa using hA 2 (by omega) (by omega)

/-- `[3] = [2]^2 - 1`. -/
theorem qInt_three (v : Kˣ) : qInt v 3 = qInt v 2 ^ 2 - 1 := by
  have h := qInt_two_mul v 2
  norm_num at h
  linear_combination -h

/-- `[2]^2 - 1 ≠ 0` at a level `r ≥ 4`. -/
theorem qInt_two_sq_sub_one_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) (hr : 4 ≤ r) :
    qInt (A ^ 2) 2 ^ 2 - 1 ≠ 0 := by
  rw [← qInt_three]
  simpa using hA 3 (by omega) (by omega)

/-- The value of an unknotted loop of colour `2` is `[3] = [2]^2 - 1`. -/
theorem loopDim_two (A : Kˣ) : loopDim A 2 = qInt (A ^ 2) 2 ^ 2 - 1 := by
  rw [← qInt_three]
  simp [loopDim]

/-- The recoupling coefficients `{a a i; a a j}`, `i, j ∈ {0, 2}`, of the colour `a = b + 2` at
the level `a + 3`, in terms of `t = [2]`: up to a common sign `η` they are `1 / t`,
`-1 / ((t^2 - 1) t^2)`, `-(t^2 - 1)^2` and `-1 / t`. -/
theorem recoupling_top (A : Kˣ) (b : ℕ) (hA : QIntNeZero (A ^ 2) (b + 5))
    (h5 : qInt (A ^ 2) ((b : ℤ) + 5) = 0) :
    ∃ η : K, (η = 1 ∨ η = -1) ∧
      recoupling A (b + 2) (b + 2) 0 (b + 2) (b + 2) 0 = η / qInt (A ^ 2) 2 ∧
      recoupling A (b + 2) (b + 2) 0 (b + 2) (b + 2) 2 =
        -η / ((qInt (A ^ 2) 2 ^ 2 - 1) * qInt (A ^ 2) 2 ^ 2) ∧
      recoupling A (b + 2) (b + 2) 2 (b + 2) (b + 2) 0 = -η * (qInt (A ^ 2) 2 ^ 2 - 1) ^ 2 ∧
      recoupling A (b + 2) (b + 2) 2 (b + 2) (b + 2) 2 = -η / qInt (A ^ 2) 2 := by
  have ht := qInt_two_ne_zero hA (by omega)
  have hs := qInt_two_sq_sub_one_ne_zero hA (by omega)
  have hF : qFactorial (A ^ 2) (b + 2) ≠ 0 := hA.qFactorial_ne_zero (by omega)
  have hw : qInt (A ^ 2) ((b : ℤ) + 4) ^ 2 = 1 := by
    have h := qInt_succ_mul_pred (A ^ 2) ((b : ℤ) + 4)
    have e1 : (b : ℤ) + 4 + 1 = (b : ℤ) + 5 := by ring
    rw [e1, h5, zero_mul] at h
    linear_combination -h
  have hy : qInt (A ^ 2) ((b : ℤ) + 3) = qInt (A ^ 2) 2 * qInt (A ^ 2) ((b : ℤ) + 4) := by
    have h := qInt_two_mul (A ^ 2) ((b : ℤ) + 4)
    have e1 : (b : ℤ) + 4 + 1 = (b : ℤ) + 5 := by ring
    have e2 : (b : ℤ) + 4 - 1 = (b : ℤ) + 3 := by ring
    rw [e1, e2, h5, zero_add] at h
    exact h.symm
  have hx : qInt (A ^ 2) ((b : ℤ) + 2) =
      (qInt (A ^ 2) 2 ^ 2 - 1) * qInt (A ^ 2) ((b : ℤ) + 4) := by
    have h := qInt_two_mul (A ^ 2) ((b : ℤ) + 3)
    have e1 : (b : ℤ) + 3 + 1 = (b : ℤ) + 4 := by ring
    have e2 : (b : ℤ) + 3 - 1 = (b : ℤ) + 2 := by ring
    rw [e1, e2, hy] at h
    linear_combination -h
  have hw' : qInt (A ^ 2) ((b : ℤ) + 4) = 1 ∨ qInt (A ^ 2) ((b : ℤ) + 4) = -1 := by
    have h : (qInt (A ^ 2) ((b : ℤ) + 4) - 1) * (qInt (A ^ 2) ((b : ℤ) + 4) + 1) = 0 := by
      linear_combination hw
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have hl : loopDim A 0 = 1 := by simp [loopDim]
  refine ⟨(-1) ^ b * qInt (A ^ 2) ((b : ℤ) + 4), ?_, ?_, ?_, ?_, ?_⟩
  · rcases hw' with h | h <;> rcases neg_one_pow_eq_or K b with he | he <;> rw [h, he] <;> simp
  · rw [recoupling, tet_top_zero_zero A b hF, theta_top_zero A b hF, hl, hy]
    rcases hw' with h | h <;> rcases neg_one_pow_eq_or K b with he | he <;> rw [h, he] <;>
      field_simp
  · rw [recoupling, tet_top_zero_two A b hF ht, theta_top_zero A b hF, hl, hy, hx]
    rcases hw' with h | h <;> rcases neg_one_pow_eq_or K b with he | he <;> rw [h, he] <;>
      field_simp
  · rw [recoupling, tet_top_two_zero A b hF ht, theta_top_two A b hF ht, loopDim_two, hy, hx]
    rcases hw' with h | h <;> rcases neg_one_pow_eq_or K b with he | he <;> rw [h, he] <;>
      field_simp
  · rw [recoupling, tet_top_two_two A b hF ht h5, theta_top_two A b hF ht, loopDim_two, hy, hx]
    rcases hw' with h | h <;> rcases neg_one_pow_eq_or K b with he | he <;> rw [h, he] <;>
      field_simp

/-- `[4] = [2] ([2]^2 - 2)`. -/
theorem qInt_four_eq (v : Kˣ) : qInt v 4 = qInt v 2 * (qInt v 2 ^ 2 - 2) := by
  have h := qInt_two_mul v 3
  norm_num at h
  rw [qInt_three] at h
  linear_combination -h

/-- `[2]^2 - 2 ≠ 0` at a level `r ≥ 5`. -/
theorem qInt_two_sq_sub_two_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) (hr : 5 ≤ r) :
    qInt (A ^ 2) 2 ^ 2 - 2 ≠ 0 := by
  have h : qInt (A ^ 2) 4 ≠ 0 := by simpa using hA 4 (by omega) (by omega)
  rw [qInt_four_eq] at h
  exact right_ne_zero_of_mul h

/-! ### The colours `1, 2, 2, 1` -/

/-- The recoupling coefficients `{1 2 x; 2 1 j}` for `x ∈ {0, 2}` and `j ∈ {1, 3}`, in terms of
`t = [2]`: they are `-1 / t`, `(t^2 - 2) / (t^2 - 1)`, `1` and `t / (t^2 - 1)`. -/
theorem recoupling_mixed (A : Kˣ) (h2 : qInt (A ^ 2) 2 ≠ 0) (h3 : qInt (A ^ 2) 2 ^ 2 - 1 ≠ 0)
    (h4 : qInt (A ^ 2) 2 ^ 2 - 2 ≠ 0) :
    recoupling A 1 2 0 2 1 1 = -1 / qInt (A ^ 2) 2 ∧
      recoupling A 1 2 0 2 1 3 = (qInt (A ^ 2) 2 ^ 2 - 2) / (qInt (A ^ 2) 2 ^ 2 - 1) ∧
      recoupling A 1 2 2 2 1 1 = 1 ∧
      recoupling A 1 2 2 2 1 3 = qInt (A ^ 2) 2 / (qInt (A ^ 2) 2 ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp

/-- The recoupling coefficients `{1 1 j; 2 2 x}` for `j ∈ {1, 3}` and `x ∈ {0, 2}`, in terms of
`t = [2]`: they are `-t / (t^2 - 1)`, `(t^2 - 2) / (t^2 - 1)`, `1` and `1 / t`. -/
theorem recoupling_mixed' (A : Kˣ) (h2 : qInt (A ^ 2) 2 ≠ 0) (h3 : qInt (A ^ 2) 2 ^ 2 - 1 ≠ 0)
    (h4 : qInt (A ^ 2) 2 ^ 2 - 2 ≠ 0) :
    recoupling A 1 1 1 2 2 0 = -qInt (A ^ 2) 2 / (qInt (A ^ 2) 2 ^ 2 - 1) ∧
      recoupling A 1 1 1 2 2 2 = (qInt (A ^ 2) 2 ^ 2 - 2) / (qInt (A ^ 2) 2 ^ 2 - 1) ∧
      recoupling A 1 1 3 2 2 0 = 1 ∧
      recoupling A 1 1 3 2 2 2 = 1 / qInt (A ^ 2) 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp
  · norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ,
      Fin.prod_univ_succ]
    rw [qInt_four_eq, qInt_three]
    field_simp

end QuantumRep.FusionModel
