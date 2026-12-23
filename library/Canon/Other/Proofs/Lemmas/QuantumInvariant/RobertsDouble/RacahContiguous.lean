import Canon.Other.Proofs.Lemmas.QuantumGroup.QIntAdd
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Weights

/-!
# A contiguous relation of the quantum Racah sum

The alternating sum `∑ (-1)^z [z+1]! / (∏ [z-Tₐ]! ∏ [Q_b-z]!)` with `T₀ + ⋯ + T₃ = Q₀ + Q₁ + Q₂`
satisfies a three-term relation under lowering the parameters, proved by telescoping. It gives the
recurrence that removes one strand from a corner of a coloured tetrahedral network.

## Main results

* `Canon.RobertsDouble.racahSum_contiguous`
-/

namespace Canon.RobertsDouble

open Finset

/-- The product formula `[a+s] [b+s] = [a] [b] + [s] [a+b+s]`. -/
theorem qInt_add_mul_qInt_add_self {R : Type*} [CommRing R] (q : Rˣ) (a b s : ℤ) :
    qInt q (a + s) * qInt q (b + s) = qInt q a * qInt q b + qInt q s * qInt q (a + b + s) := by
  have hb := qInt_add q (-s) (b + s)
  rw [show -s + (b + s) = b by ring, neg_neg, qInt_neg] at hb
  have habs := qInt_add q a (b + s)
  rw [← add_assoc] at habs
  rw [habs, qInt_add q a s, hb]
  ring

variable {K : Type*} [Field K] (q : Kˣ)

/-- The inverse of the quantum factorial of an integer, zero at negative integers. -/
noncomputable def invFactorial (n : ℤ) : K := if 0 ≤ n then (qFactorial q n.toNat)⁻¹ else 0

theorem invFactorial_of_neg {n : ℤ} (h : n < 0) : invFactorial q n = 0 := if_neg (not_le.2 h)

theorem invFactorial_natCast (n : ℕ) : invFactorial q (n : ℤ) = (qFactorial q n)⁻¹ := by
  simp [invFactorial]

/-- The inverse factorials obey `1/[n-1]! = [n]/[n]!` as long as `[n] ≠ 0` for positive `n`. -/
theorem invFactorial_sub_one {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) {n : ℤ}
    (hn : n < r) : invFactorial q (n - 1) = qInt q n * invFactorial q n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [invFactorial_of_neg q h, invFactorial_of_neg q (by omega), mul_zero]
  · rw [invFactorial_of_neg q (by omega)]
    simp [qInt, qNat]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    have hm : qInt q (m + 1 : ℕ) ≠ 0 := hq _ (Nat.succ_pos m) (by omega)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, invFactorial_natCast,
      invFactorial_natCast, qFactorial, qFactorial, prod_range_succ, mul_inv,
      mul_left_comm, mul_inv_cancel₀ hm, mul_one]

/-- The summand of index `z` of the Racah sum with lower parameters `T` and upper ones `Q`. -/
noncomputable def racahTerm (T : Fin 4 → ℤ) (Q : Fin 3 → ℤ) (z : ℕ) : K :=
  (-1) ^ z * qFactorial q (z + 1) *
    ((∏ a, invFactorial q (z - T a)) * ∏ b, invFactorial q (Q b - z))

theorem racahTerm_eq_zero_of_lt {T : Fin 4 → ℤ} {Q : Fin 3 → ℤ} {z : ℕ}
    (h : (∃ a, (z : ℤ) < T a) ∨ ∃ b, Q b < z) : racahTerm q T Q z = 0 := by
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [racahTerm, prod_eq_zero (mem_univ a) (invFactorial_of_neg q (by omega))]
    simp
  · rw [racahTerm, prod_eq_zero (mem_univ b) (invFactorial_of_neg q (by omega))]
    simp

variable (T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ : ℤ)

/-- The telescoping quantity of the contiguous relation. -/
noncomputable def racahBoundary (z : ℕ) : K :=
  (-1) ^ z * qFactorial q z *
    (invFactorial q (z - T₀) * invFactorial q (z - 1 - T₁) * invFactorial q (z - 1 - T₂) *
      invFactorial q (z - 1 - T₃)) *
    (invFactorial q (Q₀ - z) * invFactorial q (Q₁ - z) * invFactorial q (Q₂ - z))

/-- The summand of the third term of the contiguous relation, shifted by one. -/
noncomputable def racahShifted (z : ℕ) : K :=
  (-1) ^ z * qFactorial q z *
    (invFactorial q (z - T₀) * invFactorial q (z - T₁) * invFactorial q (z - T₂) *
      invFactorial q (z - 1 - T₃)) *
    (invFactorial q (Q₀ - z) * invFactorial q (Q₁ - z) * invFactorial q (Q₂ - z))

theorem racahShifted_succ (z : ℕ) : racahShifted q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ (z + 1) =
    -racahTerm q ![T₀ - 1, T₁ - 1, T₂ - 1, T₃] ![Q₀ - 1, Q₁ - 1, Q₂ - 1] z := by
  simp only [racahShifted, racahTerm, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_succ]
  push_cast
  ring_nf

variable {T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂}

/-- The summands of the contiguous relation differ by consecutive boundary terms. -/
theorem racahTerm_telescope {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (hsum : T₀ + T₁ + T₂ + T₃ = Q₀ + Q₁ + Q₂)
    (hr : ∀ T ∈ [T₀, T₁, T₂, T₃], ∀ Q ∈ [Q₀, Q₁, Q₂], Q - T + 1 < (r : ℤ)) (z : ℕ) :
    qInt q (Q₁ + Q₂ - T₀ - T₃ + 1) * qInt q (Q₀ - T₃) *
          racahTerm q ![T₀, T₁, T₂, T₃] ![Q₀, Q₁, Q₂] z -
        qInt q (Q₁ - T₀ + 1) * qInt q (Q₂ - T₀ + 1) *
          racahTerm q ![T₀ - 1, T₁, T₂, T₃] ![Q₀ - 1, Q₁, Q₂] z -
        qInt q (T₁ + 1) * qInt q (T₂ + 1) * racahShifted q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ z =
      racahBoundary q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ (z + 1) - racahBoundary q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ z := by
  simp only [racahShifted, racahBoundary, racahTerm, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨⟨r00, r01, r02⟩, ⟨r10, r11, r12⟩, ⟨r20, r21, r22⟩, r30, r31, r32⟩ := hr
  by_cases hz : (T₀ ≤ z + 1 ∧ T₁ ≤ z + 1 ∧ T₂ ≤ z + 1 ∧ T₃ ≤ z + 1) ∧
      ((z : ℤ) ≤ Q₀ ∧ (z : ℤ) ≤ Q₁ ∧ (z : ℤ) ≤ Q₂)
  · obtain ⟨⟨h0, h1, h2, h3⟩, g0, g1, g2⟩ := hz
    have eT₀ : invFactorial q ((z : ℤ) - T₀) =
        qInt q ((z : ℤ) + 1 - T₀) * invFactorial q ((z : ℤ) + 1 - T₀) := by
      rw [← invFactorial_sub_one q hq (by omega), show (z : ℤ) + 1 - T₀ - 1 = z - T₀ by ring]
    have eT₁ : invFactorial q ((z : ℤ) - 1 - T₁) =
        qInt q ((z : ℤ) - T₁) * invFactorial q ((z : ℤ) - T₁) := by
      rw [← invFactorial_sub_one q hq (by omega), show (z : ℤ) - T₁ - 1 = z - 1 - T₁ by ring]
    have eT₂ : invFactorial q ((z : ℤ) - 1 - T₂) =
        qInt q ((z : ℤ) - T₂) * invFactorial q ((z : ℤ) - T₂) := by
      rw [← invFactorial_sub_one q hq (by omega), show (z : ℤ) - T₂ - 1 = z - 1 - T₂ by ring]
    have eT₃ : invFactorial q ((z : ℤ) - 1 - T₃) =
        qInt q ((z : ℤ) - T₃) * invFactorial q ((z : ℤ) - T₃) := by
      rw [← invFactorial_sub_one q hq (by omega), show (z : ℤ) - T₃ - 1 = z - 1 - T₃ by ring]
    have eQ₀ : invFactorial q (Q₀ - 1 - (z : ℤ)) =
        qInt q (Q₀ - z) * invFactorial q (Q₀ - z) := by
      rw [← invFactorial_sub_one q hq (by omega), show Q₀ - (z : ℤ) - 1 = Q₀ - 1 - z by ring]
    have eQ₁ : invFactorial q (Q₁ - ((z : ℤ) + 1)) =
        qInt q (Q₁ - z) * invFactorial q (Q₁ - z) := by
      rw [← invFactorial_sub_one q hq (by omega), sub_sub]
    have eQ₂ : invFactorial q (Q₂ - ((z : ℤ) + 1)) =
        qInt q (Q₂ - z) * invFactorial q (Q₂ - z) := by
      rw [← invFactorial_sub_one q hq (by omega), sub_sub]
    have eQ₀' : invFactorial q (Q₀ - ((z : ℤ) + 1)) = invFactorial q (Q₀ - 1 - (z : ℤ)) := by
      ring_nf
    -- the product identities that make the bracket vanish
    have p₁ := qInt_add_mul_qInt_add_self q (Q₁ - z) (Q₂ - z) (z + 1 - T₀)
    have p₂ := qInt_add_mul_qInt_add_self q ((z : ℤ) - T₁) (z - T₂) (-(z + 1))
    have p₃ := qInt_add_mul_qInt_add_self q (Q₀ - z) (Q₁ + Q₂ - T₀ + 1 - z) ((z : ℤ) - T₃)
    rw [show Q₁ - (z : ℤ) + (z + 1 - T₀) = Q₁ - T₀ + 1 by ring,
      show Q₂ - (z : ℤ) + (z + 1 - T₀) = Q₂ - T₀ + 1 by ring,
      show Q₁ - (z : ℤ) + (Q₂ - z) + (z + 1 - T₀) = Q₁ + Q₂ - T₀ + 1 - z by ring] at p₁
    rw [show (z : ℤ) - T₁ + -(z + 1) = -(T₁ + 1) by ring,
      show (z : ℤ) - T₂ + -(z + 1) = -(T₂ + 1) by ring,
      show (z : ℤ) - T₁ + (z - T₂) + -(z + 1) = z - 1 - T₁ - T₂ by ring] at p₂
    rw [show Q₀ - (z : ℤ) + (z - T₃) = Q₀ - T₃ by ring,
      show Q₁ + Q₂ - T₀ + 1 - (z : ℤ) + (z - T₃) = Q₁ + Q₂ - T₀ - T₃ + 1 by ring,
      show Q₀ - (z : ℤ) + (Q₁ + Q₂ - T₀ + 1 - z) + (z - T₃) = -(z - 1 - T₁ - T₂) by omega] at p₃
    simp only [qInt_neg, neg_mul, mul_neg, neg_neg] at p₂ p₃
    push_cast
    rw [show (z : ℤ) - (T₀ - 1) = z + 1 - T₀ by ring, show (z : ℤ) + 1 - 1 - T₁ = z - T₁ by ring,
      show (z : ℤ) + 1 - 1 - T₂ = z - T₂ by ring, show (z : ℤ) + 1 - 1 - T₃ = z - T₃ by ring,
      eT₀, eT₁, eT₂, eT₃, eQ₀', eQ₀, eQ₁, eQ₂, qFactorial, qFactorial, prod_range_succ, pow_succ]
    push_cast
    linear_combination
      (((-1 : K) ^ z * ∏ j ∈ range z, qInt q ((j : ℤ) + 1)) *
        (invFactorial q ((z : ℤ) + 1 - T₀) * invFactorial q ((z : ℤ) - T₁) *
          invFactorial q ((z : ℤ) - T₂) * invFactorial q ((z : ℤ) - T₃)) *
        (invFactorial q (Q₀ - z) * invFactorial q (Q₁ - z) * invFactorial q (Q₂ - z))) *
      (-(qInt q ((z : ℤ) + 1) * qInt q (Q₀ - z)) * p₁
        - qInt q ((z : ℤ) - T₃) * qInt q ((z : ℤ) + 1 - T₀) * p₂
        + qInt q ((z : ℤ) + 1) * qInt q ((z : ℤ) + 1 - T₀) * p₃)
  · -- outside the window every summand has a negative argument
    rw [not_and_or] at hz
    push_cast
    rcases hz with hz | hz <;> simp only [not_and_or, not_le] at hz
    · rcases hz with h | h | h | h <;> simp (disch := omega) [invFactorial_of_neg]
    · rcases hz with h | h | h <;> simp (disch := omega) [invFactorial_of_neg]

/-- The contiguous relation of the Racah sum. -/
theorem racahSum_contiguous {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (hsum : T₀ + T₁ + T₂ + T₃ = Q₀ + Q₁ + Q₂)
    (hr : ∀ T ∈ [T₀, T₁, T₂, T₃], ∀ Q ∈ [Q₀, Q₁, Q₂], Q - T + 1 < (r : ℤ))
    (hT : 0 ≤ T₃) {M : ℕ} (hM : Q₀ < M) :
    qInt q (Q₁ + Q₂ - T₀ - T₃ + 1) * qInt q (Q₀ - T₃) *
        ∑ z ∈ range M, racahTerm q ![T₀, T₁, T₂, T₃] ![Q₀, Q₁, Q₂] z =
      qInt q (Q₁ - T₀ + 1) * qInt q (Q₂ - T₀ + 1) *
          ∑ z ∈ range M, racahTerm q ![T₀ - 1, T₁, T₂, T₃] ![Q₀ - 1, Q₁, Q₂] z -
        qInt q (T₁ + 1) * qInt q (T₂ + 1) *
          ∑ z ∈ range M, racahTerm q ![T₀ - 1, T₁ - 1, T₂ - 1, T₃] ![Q₀ - 1, Q₁ - 1, Q₂ - 1] z := by
  have htele := sum_congr rfl fun z (_ : z ∈ range M) => racahTerm_telescope q hq hsum hr z
  rw [sum_range_sub, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at htele
  have hb0 : racahBoundary q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ 0 = 0 := by
    simp (disch := omega) [racahBoundary, invFactorial_of_neg]
  have hbM : racahBoundary q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ M = 0 := by
    simp (disch := omega) [racahBoundary, invFactorial_of_neg]
  have hs0 : racahShifted q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ 0 = 0 := by
    simp (disch := omega) [racahShifted, invFactorial_of_neg]
  have hsM : racahShifted q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂ M = 0 := by
    simp (disch := omega) [racahShifted, invFactorial_of_neg]
  have hshift := (sum_range_succ' (racahShifted q T₀ T₁ T₂ T₃ Q₀ Q₁ Q₂) M).symm.trans
    (sum_range_succ _ M)
  simp only [racahShifted_succ, sum_neg_distrib, hs0, hsM, add_zero] at hshift
  rw [hb0, hbM, sub_zero] at htele
  linear_combination htele - qInt q (T₁ + 1) * qInt q (T₂ + 1) * hshift

end Canon.RobertsDouble
