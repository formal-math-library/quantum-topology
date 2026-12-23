/-
Tests for the orthonormal coordinates of type B.
-/
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Published3.RootSystem.TypeB

/-!
# Tests for the orthonormal coordinates of type `B`

* Twice the scalar product of the coordinates is the invariant form of the Cartan datum of type
  `B_n`, and the short positive roots are the sums `α_i + ⋯ + α_(n-1)`.
* Values: the fundamental weights of type `B_3`.
* A weight with the coefficients `x` pairs with the coroot of `α_i` to `x i`, and the sum of the
  fundamental weights is `(n - 1/2, …, 3/2, 1/2)`.
-/

namespace Published3.TypeBSanity

open TypeB QuantumGroup QuantumGroup.CartanDatum

variable {n : ℕ}

/-- The simple roots, as in the table of the Cartan data of finite type. -/
theorem simpleRoot_eq (i l : Fin n) :
    ClassicalSeries.B.simpleRoot n i l = FiniteTypes.coordB n l i := by
  have := i.2
  have := l.2
  simp only [ClassicalSeries.simpleRoot, FiniteTypes.coordB, FiniteTypes.stdVec]
  split_ifs <;> first | rfl | omega

/-- Twice the scalar product of the coordinates is the form of the Cartan datum. -/
theorem form_rootLatticeEquiv (x y : Fin n → ℤ) :
    2 * ∑ l, rootLatticeEquiv n x l * rootLatticeEquiv n y l =
      ∑ i, ∑ j, x i * (FiniteTypes.typeB n).pairing i j * y j := by
  have h (i j : Fin n) : (FiniteTypes.typeB n).pairing i j =
      2 * ∑ l, FiniteTypes.coordB n l i * FiniteTypes.coordB n l j := FiniteTypes.coordB_form n i j
  have h' (x : Fin n → ℤ) (l : Fin n) :
      rootLatticeEquiv n x l = ∑ i, x i * FiniteTypes.coordB n l i :=
    show ∑ i : Fin n, x i * ClassicalSeries.B.simpleRoot n i l = _ by simp only [simpleRoot_eq]
  simp only [h, h', Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The short positive root `e_i` is the sum of the simple roots from the index `i` on. -/
theorem rootLatticeEquiv_symm_single (i j : Fin n) :
    (rootLatticeEquiv n).symm (Pi.single i 1) j = if i ≤ j then 1 else 0 := by
  change ∑ l ∈ Finset.Iic j, (Pi.single i 1 : Fin n → ℤ) l = _
  simp [Pi.single_apply]

/-- The fundamental weights of type `B_3`. -/
theorem fundamentalWeight_three :
    fundamentalWeight 3 = ![![1, 0, 0], ![1, 1, 0], ![1 / 2, 1 / 2, 1 / 2]] := by
  funext i l
  fin_cases i <;> fin_cases l <;> simp [fundamentalWeight]

/-- The pairing of a weight with the coroot of a simple root is the coefficient. -/
theorem two_mul_sum_simpleRoot_mul_weightCoordinates (x : Fin n → ℤ) (i : Fin n) :
    2 * ∑ l, (ClassicalSeries.B.simpleRoot n i l : ℚ) * weightCoordinates n x l =
      (∑ l, (ClassicalSeries.B.simpleRoot n i l : ℚ) ^ 2) * x i := by
  have hw (l : Fin n) : weightCoordinates n x l = ∑ j, x j * fundamentalWeight n j l := rfl
  by_cases hi : (i : ℕ) + 1 < n
  · have h (l : Fin n) : (ClassicalSeries.B.simpleRoot n i l : ℚ) =
        (if l = i then 1 else 0) - (if l = ⟨i + 1, hi⟩ then 1 else 0) := by
      simp only [ClassicalSeries.simpleRoot, Fin.ext_iff, if_pos hi]
      push_cast
      rfl
    have h2 (l : Fin n) : (ClassicalSeries.B.simpleRoot n i l : ℚ) ^ 2 =
        (if l = i then 1 else 0) + (if l = ⟨i + 1, hi⟩ then 1 else 0) := by
      rw [h]
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have h3 (j : Fin n) : fundamentalWeight n j i - fundamentalWeight n j ⟨i + 1, hi⟩ =
        if j = i then 1 else 0 := by
      simp only [fundamentalWeight, Fin.ext_iff, Fin.le_def]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have h4 : weightCoordinates n x i - weightCoordinates n x ⟨i + 1, hi⟩ = x i := by
      rw [hw, hw, ← Finset.sum_sub_distrib]
      simp [← mul_sub, h3]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [h, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, h4]
    norm_num
  · have h (l : Fin n) : (ClassicalSeries.B.simpleRoot n i l : ℚ) = if l = i then 1 else 0 := by
      have := i.2
      have := l.2
      simp only [ClassicalSeries.simpleRoot, Fin.ext_iff, if_neg hi]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have h3 (j : Fin n) : fundamentalWeight n j i = if j = i then 1 / 2 else 0 := by
      have := i.2
      have := j.2
      simp only [fundamentalWeight, Fin.ext_iff, Fin.le_def]
      split_ifs <;> first | (exfalso; omega) | norm_num
    simp only [h, hw, h3, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ite_pow, one_pow, zero_pow two_ne_zero]
    ring

/-- The half sum of the positive roots. -/
theorem weightCoordinates_one (l : Fin n) : weightCoordinates n 1 l = n - 1 / 2 - (l : ℕ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt l.2)
  change ∑ j, ((1 : ℤ) : ℚ) * fundamentalWeight (n + 1) j l = _
  have h (j : Fin n) : ((1 : ℤ) : ℚ) * fundamentalWeight (n + 1) j.castSucc l =
      if (l : ℕ) ≤ (j : ℕ) then 1 else 0 := by
    simp [fundamentalWeight, Fin.le_def, j.2.ne]
  have h' : {j ∈ Finset.range n | (l : ℕ) ≤ j} = Finset.Ico (l : ℕ) n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun j _ => h j,
    Fin.sum_univ_eq_sum_range (fun j => if (l : ℕ) ≤ j then (1 : ℚ) else 0), Finset.sum_boole, h',
    Nat.card_Ico, Nat.cast_sub (Nat.le_of_lt_succ l.2)]
  simp only [fundamentalWeight, Fin.val_last, if_true]
  push_cast
  ring

end Published3.TypeBSanity
