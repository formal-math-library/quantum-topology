/-
Tests for the sawtooth function and the Dedekind–Rademacher sums.
-/
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Published3.NumberTheory.DedekindRademacherSum

/-!
# Tests for `Published3.sawtooth` and `Published3.dedekindRademacherSum`

* The sawtooth function vanishes at the integers, is odd, has period `1`, and is `x - 1/2` between
  `0` and `1`.
* The sums for `x = y = 0` are the Dedekind sums; they do not depend on the choice of the residues;
  two values.
-/

namespace Published3

namespace DedekindRademacherSumSanity

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-! ### The sawtooth function -/

/-- At the integers the value is `0`, the mean of the two one-sided limits. -/
theorem sawtooth_intCast (n : ℤ) : sawtooth (n : α) = 0 := by
  simp [sawtooth, Int.sawtooth]

omit [IsStrictOrderedRing α] in
/-- Off the integers the value is `x - ⌊x⌋ - 1/2`. -/
theorem sawtooth_of_ne {x : α} (h : ∀ n : ℤ, x ≠ n) : sawtooth x = x - ⌊x⌋ - 1 / 2 := by
  rw [sawtooth, Int.sawtooth, if_neg, Int.fract]
  exact fun h0 => h ⌊x⌋ (sub_eq_zero.1 h0)

/-- Between `0` and `1` the function is `x - 1/2`. -/
theorem sawtooth_of_mem_Ioo {x : α} (h : x ∈ Set.Ioo 0 1) : sawtooth x = x - 1 / 2 := by
  have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨h.1.le, h.2⟩
  rw [sawtooth, Int.sawtooth, hf, if_neg h.1.ne']

/-- The function has period `1`. -/
theorem sawtooth_add_one (x : α) : sawtooth (x + 1) = sawtooth x := by
  simp [sawtooth, Int.sawtooth]

/-- The function is odd. -/
theorem sawtooth_neg (x : α) : sawtooth (-x) = -sawtooth x := by
  by_cases hx : Int.fract x = 0
  · simp [sawtooth, Int.sawtooth, hx, Int.fract_neg_eq_zero]
  · rw [sawtooth, sawtooth, Int.sawtooth, Int.sawtooth, if_neg hx,
      if_neg fun h => hx (Int.fract_neg_eq_zero.1 h), Int.fract_neg hx]
    ring

/-- Some values. -/
theorem sawtooth_quarters :
    ([0, 1 / 4, 1 / 2, 3 / 4, 1] : List ℚ).map sawtooth = [0, -1 / 4, 0, 1 / 4, 0] := by
  norm_num [sawtooth, Int.sawtooth]

/-! ### The sums -/

/-- The Dedekind sum `s(h, k)` adds up the products `((r / k)) ((h r / k))`. -/
theorem dedekindSum_eq (h : ℤ) (k : ℕ) :
    dedekindSum h k =
      ∑ r ∈ Finset.Ico 1 k, sawtooth ((r : ℚ) / k) * sawtooth ((h * r : ℚ) / k) := rfl

/-- Without shifts the sum is the Dedekind sum. -/
theorem dedekindRademacherSum_zero_zero (h : ℤ) (k : ℕ) :
    dedekindRademacherSum h k (0 : ℚ) 0 = dedekindSum h k := by
  rw [dedekindSum_eq_sum_range_residues]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [add_zero, add_zero, mul_comm, sawtooth, sawtooth, ← mul_div_assoc]
  push_cast
  rfl

/-- The residues `1, …, k` give the same sum as `0, …, k - 1`. -/
theorem dedekindRademacherSum_add_one (h : ℤ) (k : ℕ) (x y : α) :
    dedekindRademacherSum h k x (y + 1) = dedekindRademacherSum h k x y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  have hk0 : (k : α) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hs (z : α) (n : ℤ) : sawtooth (z + n) = sawtooth z := by simp [sawtooth, Int.sawtooth]
  set F : ℕ → α := fun μ => sawtooth (h * ((μ + y) / k) + x) * sawtooth ((μ + y) / k) with hF
  have e : F k = F 0 := by
    have e1 : (k + y : α) / k = ((0 : ℕ) + y) / k + (1 : ℤ) := by
      push_cast
      field_simp
      ring
    have e2 : (h * (((0 : ℕ) + y) / k + (1 : ℤ)) + x : α) = h * (((0 : ℕ) + y) / k) + x + h := by
      push_cast
      ring
    simp only [hF, e1, e2, hs]
  have h1 : dedekindRademacherSum h k x (y + 1) = ∑ μ ∈ Finset.range k, F (μ + 1) :=
    Finset.sum_congr rfl fun μ _ => by
      simp only [hF, Nat.cast_add, Nat.cast_one, add_assoc, add_comm y 1]
  have h2 := (Finset.sum_range_succ' F k).symm.trans (Finset.sum_range_succ F k)
  rw [e] at h2
  exact h1.trans (add_right_cancel h2)

/-- The value `s(2, 3; 1/6, 0) = -1/18`. -/
theorem dedekindRademacherSum_two_three :
    dedekindRademacherSum 2 3 (1 / 6 : ℚ) 0 = -1 / 18 := by
  norm_num [dedekindRademacherSum, sawtooth, Int.sawtooth, Finset.sum_range_succ]

/-- The value `s(1, 2; 0, 1/2) = 1/8`. -/
theorem dedekindRademacherSum_one_two :
    dedekindRademacherSum 1 2 (0 : ℚ) (1 / 2) = 1 / 8 := by
  norm_num [dedekindRademacherSum, sawtooth, Int.sawtooth, Finset.sum_range_succ]

end DedekindRademacherSumSanity

end Published3
