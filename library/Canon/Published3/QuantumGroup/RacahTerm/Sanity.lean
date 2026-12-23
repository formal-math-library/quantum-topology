/-
Tests of reciprocal quantum factorials and of the summands of Racah's sum.
-/
import Canon.Published3.QuantumGroup.RacahTerm
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah

/-!
# Tests of reciprocal quantum factorials and of the terms of Racah's sum

* The reciprocal factorials obey `1 / [n - 1]! = [n] / [n]!` for all integers `n`.
* The sum of the terms over all numbers is the quantum `6j`-symbol.
* Values at `q = 1`: the reciprocal of `3!`, and the two terms `-24` and `120` of the symbol with
  all six colours equal to `2`.
-/

namespace Published3.RacahTermSanity

open Finset QuantumGroup

variable {k : Type*} [Field k] (q : kˣ)

/-! ### Reciprocal factorials -/

/-- For a natural number this is the reciprocal of its quantum factorial. -/
theorem reciprocalFactorial_natCast (n : ℕ) :
    reciprocalFactorial q n = (balancedFactorial q n)⁻¹ := by
  simp [reciprocalFactorial]

/-- For a negative integer it is `0`. -/
theorem reciprocalFactorial_of_neg (n : ℤ) (h : n < 0) : reciprocalFactorial q n = 0 :=
  if_neg h.not_ge

/-- The reciprocal factorials obey one recurrence over all integers. -/
theorem reciprocalFactorial_sub_one (hq : ∀ d : ℕ, 0 < d → balancedInt q d ≠ 0) (n : ℤ) :
    reciprocalFactorial q (n - 1) = balancedInt q n * reciprocalFactorial q n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [reciprocalFactorial_of_neg q _ (by omega), reciprocalFactorial_of_neg q _ h, mul_zero]
  · rw [reciprocalFactorial_of_neg q _ (by omega), balancedInt, Int.sign_zero, Int.cast_zero,
      zero_mul, zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, reciprocalFactorial_natCast,
      reciprocalFactorial_natCast, balancedFactorial, balancedFactorial, prod_range_succ, mul_inv,
      mul_left_comm, ← Nat.cast_succ, mul_inv_cancel₀ (hq _ m.succ_pos), mul_one]

/-- At `q = 1` the reciprocal factorial of `3` is `1 / 6`. -/
theorem reciprocalFactorial_three : reciprocalFactorial (1 : ℚˣ) 3 = 1 / 6 := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, reciprocalFactorial_natCast]
  norm_num [balancedFactorial, balancedInt, prod_range_succ, sum_range_succ]

/-! ### Racah's sum -/

/-- A term vanishes unless its number lies between the lower and the upper parameters. -/
theorem racahTerm_eq_zero (T : Fin 4 → ℤ) (Q : Fin 3 → ℤ) (z : ℕ)
    (h : (∃ a, (z : ℤ) < T a) ∨ ∃ b, Q b < z) : racahTerm q T Q z = 0 := by
  rw [racahTerm]
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [prod_eq_zero (mem_univ a) (reciprocalFactorial_of_neg q _ (by omega)), zero_mul, mul_zero]
  · rw [prod_eq_zero (mem_univ b) (reciprocalFactorial_of_neg q _ (by omega)), mul_zero, mul_zero]

/-- **The terms add up to the quantum `6j`-symbol.** -/
theorem sum_racahTerm (q : ℂˣ) (i j k l m n N : ℕ) (hN : (i + j + l + m) / 2 < N) :
    ∑ z ∈ range N, racahTerm q (fun a => racahFaceSum i j k l m n a)
      (fun b => racahQuadSum i j k l m n b) z = sixJSymbol q i j k l m n := by
  have h0 : racahQuadSum i j k l m n 0 = (i + j + l + m) / 2 := rfl
  rw [sixJSymbol, racahSum]
  generalize racahFaceSum i j k l m n = T at *
  generalize racahQuadSum i j k l m n = Q at *
  refine (sum_subset_zero_on_sdiff (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_).symm
  · simp only [mem_Icc, le_min_iff] at hz
    exact mem_range.2 (by omega)
  · simp only [mem_sdiff, mem_Icc, max_le_iff, le_min_iff, not_and_or, not_le] at hz
    refine racahTerm_eq_zero q _ _ z ?_
    rcases hz.2 with (((h | h) | h | h) | h | h | h)
    exacts [.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩, .inl ⟨3, by omega⟩,
      .inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, .inr ⟨2, by omega⟩]
  · simp only [mem_Icc, max_le_iff, le_min_iff] at hz
    have hT : ∀ a, T a ≤ z := by
      intro a
      fin_cases a <;> simp <;> omega
    have hQ : ∀ b, z ≤ Q b := by
      intro b
      fin_cases b <;> simp <;> omega
    rw [racahTerm, div_eq_mul_inv, mul_inv, ← prod_inv_distrib, ← prod_inv_distrib]
    refine congrArg₂ (fun x y => _ * (x * y)) (prod_congr rfl fun a _ => ?_)
      (prod_congr rfl fun b _ => ?_)
    · rw [← Nat.cast_sub (hT a), reciprocalFactorial_natCast]
    · rw [← Nat.cast_sub (hQ b), reciprocalFactorial_natCast]

/-- The first of the two terms for six colours equal to `2`, at `q = 1`. -/
theorem racahTerm_three : racahTerm (1 : ℚˣ) (fun _ => 3) (fun _ => 4) 3 = -24 := by
  norm_num [racahTerm, reciprocalFactorial, balancedFactorial, balancedInt, prod_range_succ,
    sum_range_succ]

/-- The second one. -/
theorem racahTerm_four : racahTerm (1 : ℚˣ) (fun _ => 3) (fun _ => 4) 4 = 120 := by
  norm_num [racahTerm, reciprocalFactorial, balancedFactorial, balancedInt, prod_range_succ,
    sum_range_succ]

end Published3.RacahTermSanity
