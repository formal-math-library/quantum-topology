/-
Tests for the quantum 6j-symbols and for the trihedral and tetrahedral coefficients.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Widening.Agreement
import Canon.TuraevViro.Coefficient
import Canon.TuraevViro.Coefficient.Sanity
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.TuraevViro.QNumber
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the quantum `6j`-symbols

The module under test holds six numbers attached to colours at a unit `q` of `ℂ`:

* the bare `6j`-symbol `QuantumGroup.sixJSymbol`, the alternating sum of Racah;
* the tetrahedral and trihedral coefficients `QuantumGroup.tetrahedralCoefficient` and
  `QuantumGroup.trihedralCoefficient` of Kauffman and Lins;
* the triangle coefficient `QuantumGroup.spinTriangleCoefficient` and the normalised `6j`-symbol
  `QuantumGroup.spinSixJSymbol` of half-integer colours;
* the `6j`-symbol `QuantumGroup.turaevViroSixJSymbol` of even colours at `q = e^{2πi/r}`.

The tests give their values at small colours for every `q`, at `q = 2` and at roots of unity
(the level `3`, and `r = 5`, where the values are in `ℚ(√5)` or imaginary), their symmetries, what
they become when a colour is `0`, and the values that the formulas take outside the admissible
colours. The first three are compared with the coefficients `TuraevViro.sixJ`, `TuraevViro.tet` and
`TuraevViro.theta` of the Turaev–Viro state sums, the triangle normalisation
the triangle coefficient at the root with the spin triangle coefficient, and the `6j`-symbol of even
colours with the normalised `6j`-symbol of the halved colours.
-/

namespace QuantumGroup.SixJSymbolSanity

open Finset

/-! ### Quantum integers -/

/-- Every unit of `ℂ` is a square. -/
theorem exists_sq_eq (q : ℂˣ) : ∃ A : ℂˣ, A ^ 2 = q := by
  have ha : ((q : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = (q : ℂ) := Complex.cpow_nat_inv_pow _ two_ne_zero
  have ha0 : (q : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹) ≠ 0 := by
    intro h
    rw [h] at ha
    exact q.ne_zero (by simpa using ha.symm)
  exact ⟨Units.mk0 _ ha0, Units.ext (by simp)⟩

/-- The unit `2` of `ℂ`, which is not a root of unity. -/
noncomputable def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- At a primitive cube root of unity `q`, which is a root of unity of level `3`, `[2] = -1`. -/
theorem balancedInt_two_of_isPrimitiveRoot_three {q : ℂˣ} (hq : IsPrimitiveRoot q 3) :
    balancedInt q 2 = -1 := by
  have h3 : (q : ℂ) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hq.pow_eq_one, Units.val_one]
  have h1 : (q : ℂ) ≠ 1 := by
    intro h
    exact hq.ne_one (by norm_num) (Units.ext (by simpa using h))
  have hx : (q : ℂ) ^ 2 + (q : ℂ) + 1 = 0 := by
    have : ((q : ℂ) - 1) * ((q : ℂ) ^ 2 + (q : ℂ) + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h1
    · exact h
  have hinv : ((q⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ 2 := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h3)
  change QuantumGroup.qInt q 2 = -1
  rw [QuantumGroup.qInt_two, hinv]
  linear_combination hx

/-- `√5² = 5` in `ℂ`. -/
theorem ofReal_sqrt_five_sq : (((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `√5 ≠ 1` in `ℂ`. -/
theorem ofReal_sqrt_five_sub_one_ne_zero : (((Real.sqrt 5 : ℝ) : ℂ)) - 1 ≠ 0 := by
  intro h
  have h1 : ((Real.sqrt 5 : ℝ) : ℂ) = 1 := sub_eq_zero.1 h
  have h2 := ofReal_sqrt_five_sq
  rw [h1] at h2
  norm_num at h2

/-! ### The bare `6j`-symbol -/

/-- The bare `6j`-symbol at `q = A ^ 2` is the `6j`-symbol `TuraevViro.sixJ` of the Turaev–Viro
state sums at `A`: the two definitions are the same alternating sum. -/
theorem sixJSymbol_eq_sixJ (A : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol (A ^ 2) i j k l m n = TuraevViro.sixJ A i j k l m n := by
  simp only [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, TuraevViro.sixJ,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    balancedFactorial_eq_qFactorial, min_assoc]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The `6j`-symbol of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem sixJSymbol_zero (q : ℂˣ) : sixJSymbol q 0 0 0 0 0 0 = 1 := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, TuraevViro.CoefficientSanity.sixJ_zero]

/-- The `6j`-symbol of `(1, 1, 0, 1, 1, 0)` is `-[2] = -(q + q⁻¹)`: the sum has the one term
`z = 1`. -/
theorem sixJSymbol_one_one_zero (q : ℂˣ) :
    sixJSymbol q 1 1 0 1 1 0 = -((q : ℂ) + (q : ℂ)⁻¹) := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, TuraevViro.CoefficientSanity.sixJ_one_one_zero,
    Units.val_inv_eq_inv_val]

/-- The `6j`-symbol of `(0, 0, 0, 1, 1, 1)` is `-[2] = -(q + q⁻¹)`. -/
theorem sixJSymbol_zero_one (q : ℂˣ) :
    sixJSymbol q 0 0 0 1 1 1 = -((q : ℂ) + (q : ℂ)⁻¹) := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, TuraevViro.CoefficientSanity.sixJ_zero_one, Units.val_inv_eq_inv_val]

/-- At the level `3`, that is at a primitive cube root of unity `q`, the `6j`-symbols of the three
admissible 6-tuples `(0, 0, 0, 0, 0, 0)`, `(0, 0, 0, 1, 1, 1)` and `(1, 1, 0, 1, 1, 0)` are `1`. -/
theorem sixJSymbol_level_three {q : ℂˣ} (hq : IsPrimitiveRoot q 3) :
    sixJSymbol q 0 0 0 0 0 0 = 1 ∧ sixJSymbol q 0 0 0 1 1 1 = 1 ∧
      sixJSymbol q 1 1 0 1 1 0 = 1 := by
  have h := balancedInt_two_of_isPrimitiveRoot_three hq
  change QuantumGroup.qInt q 2 = -1 at h
  rw [QuantumGroup.qInt_two, Units.val_inv_eq_inv_val] at h
  refine ⟨sixJSymbol_zero q, ?_, ?_⟩
  · rw [sixJSymbol_zero_one, h, neg_neg]
  · rw [sixJSymbol_one_one_zero, h, neg_neg]

/-- The `6j`-symbol does not change when the first two columns are exchanged. -/
theorem sixJSymbol_swap (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q j i k m l n := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, sixJSymbol_eq_sixJ]
  exact TuraevViro.CoefficientSanity.sixJ_swap A i j k l m n

/-- The `6j`-symbol does not change when the columns are permuted cyclically. -/
theorem sixJSymbol_rotate (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q j k i m n l := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, sixJSymbol_eq_sixJ]
  exact TuraevViro.CoefficientSanity.sixJ_rotate A i j k l m n

/-- The `6j`-symbol does not change when the two rows are exchanged in the first two columns. -/
theorem sixJSymbol_flip (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q l m k i j n := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [sixJSymbol_eq_sixJ, sixJSymbol_eq_sixJ]
  exact TuraevViro.CoefficientSanity.sixJ_flip A i j k l m n

/-- A `6j`-symbol with a colour `0`: for `k ≤ i + j`, `i ≤ j + k`, `j ≤ k + i` and `i + j + k`
even, with `s = (i + j + k) / 2`, the `6j`-symbol of `(i, j, k, 0, k, j)` is
`(-1)^s [s + 1]! / ([(i+j-k)/2]! [(j+k-i)/2]! [(k+i-j)/2]!)`, the inverse of the theta symbol of
the triple. -/
theorem sixJSymbol_zero_colour (q : ℂˣ) {i j k : ℕ} (h1 : k ≤ i + j) (h2 : i ≤ j + k)
    (h3 : j ≤ k + i) (h4 : Even (i + j + k)) :
    sixJSymbol q i j k 0 k j = (thetaSymbol q i j k)⁻¹ := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  have h : TuraevViro.Admissible (i + j + k + 2) i j k :=
    ⟨by omega, by omega, by omega, h1, h2, h3, h4, by omega⟩
  rw [sixJSymbol_eq_sixJ, TuraevViro.CoefficientSanity.sixJ_zero_colour A h]
  congr 1
  simp only [thetaSymbol, TuraevViro.faceSymbol, balancedFactorial_eq_qFactorial]
  ring

/-- At `q = 2`, where `[2] = 5/2`, the `6j`-symbol of `(0, 0, 0, 1, 1, 1)` is `-5/2`. -/
theorem sixJSymbol_two_zero_one : sixJSymbol two 0 0 0 1 1 1 = -(5 / 2 : ℂ) := by
  rw [sixJSymbol_zero_one]
  simp only [two, Units.val_mk0]
  norm_num

/-- At `q = 2`, where `[4]! = 8925/64`, the `6j`-symbol of the 6-tuple `(1, 2, 3, 1, 2, 1)`, whose
colours are not symmetric, is `-[4]! = -8925/64`: the sum has the one term `z = 3`. -/
theorem sixJSymbol_two_asymmetric : sixJSymbol two 1 2 3 1 2 1 = -(8925 / 64 : ℂ) := by
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `q = 2` the `6j`-symbol of `(2, 2, 2, 2, 2, 2)` is `[5]! - [4]! = 2900625/1024`: the sum
has the two terms `z = 3` and `z = 4`. -/
theorem sixJSymbol_two_two : sixJSymbol two 2 2 2 2 2 2 = (2900625 / 1024 : ℂ) := by
  have h : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, h, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- Outside the admissible 6-tuples the formula is kept, with halves rounded down and truncated
subtraction: for `(2, 0, 0, 0, 0, 0)` the range of summation is empty and the value is `0`. -/
theorem sixJSymbol_two_zero_zero (q : ℂˣ) : sixJSymbol q 2 0 0 0 0 0 = 0 := by
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum]

/-! ### The tetrahedral coefficient -/

/-- The tetrahedral coefficient at `q = A ^ 2` is the tetrahedral coefficient `TuraevViro.tet` of
the Turaev–Viro state sums at `A`. -/
theorem tetrahedralCoefficient_eq_tet (A : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient (A ^ 2) i j k l m n = TuraevViro.tet A i j k l m n := by
  rw [tetrahedralCoefficient, sixJSymbol_eq_sixJ]
  rfl

/-- The tetrahedral coefficient of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem tetrahedralCoefficient_zero (q : ℂˣ) : tetrahedralCoefficient q 0 0 0 0 0 0 = 1 := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [tetrahedralCoefficient_eq_tet, TuraevViro.CoefficientSanity.tet_zero]

/-- The tetrahedral coefficient does not change when the first two columns are exchanged. -/
theorem tetrahedralCoefficient_swap (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i j k l m n = tetrahedralCoefficient q j i k m l n := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [tetrahedralCoefficient_eq_tet, tetrahedralCoefficient_eq_tet]
  exact TuraevViro.CoefficientSanity.tet_swap A i j k l m n

/-- The tetrahedral coefficient does not change when the columns are permuted cyclically. -/
theorem tetrahedralCoefficient_rotate (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i j k l m n = tetrahedralCoefficient q j k i m n l := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [tetrahedralCoefficient_eq_tet, tetrahedralCoefficient_eq_tet]
  exact TuraevViro.CoefficientSanity.tet_rotate A i j k l m n

/-- The tetrahedral coefficient does not change when the two rows are exchanged in the first two
columns. -/
theorem tetrahedralCoefficient_flip (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i j k l m n = tetrahedralCoefficient q l m k i j n := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [tetrahedralCoefficient_eq_tet, tetrahedralCoefficient_eq_tet]
  exact TuraevViro.CoefficientSanity.tet_flip A i j k l m n

/-- A tetrahedral coefficient with a colour `0` is a trihedral coefficient: for a triple
`(i, j, k)` with `k ≤ i + j`, `i ≤ j + k`, `j ≤ k + i` and `i + j + k` even, and a unit `q` at
which the quantum integers `[1], …, [i + j + k + 1]` do not vanish, the tetrahedral coefficient of
`(i, j, k, 0, k, j)` is the trihedral coefficient of `(i, j, k)`. -/
theorem tetrahedralCoefficient_zero_colour (q : ℂˣ) {i j k : ℕ} (h1 : k ≤ i + j)
    (h2 : i ≤ j + k) (h3 : j ≤ k + i) (h4 : Even (i + j + k))
    (hq : ∀ n : ℕ, 0 < n → n < i + j + k + 2 → balancedInt q (n : ℤ) ≠ 0) :
    tetrahedralCoefficient q i j k 0 k j = trihedralCoefficient q i j k := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  have h : TuraevViro.Admissible (i + j + k + 2) i j k :=
    ⟨by omega, by omega, by omega, h1, h2, h3, h4, by omega⟩
  rw [tetrahedralCoefficient_eq_tet, TuraevViro.CoefficientSanity.tet_zero_colour hq h]
  simp only [trihedralCoefficient, TuraevViro.theta, balancedFactorial_eq_qFactorial]
  ring

/-- At `q = 2` the tetrahedral coefficient of `(1, 2, 3, 1, 2, 1)` is `-[4] = -85/8`. -/
theorem tetrahedralCoefficient_two_asymmetric :
    tetrahedralCoefficient two 1 2 3 1 2 1 = -(85 / 8 : ℂ) := by
  simp [tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum, racahQuadSum,
    Fin.prod_univ_four, Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ,
    sum_range_succ, two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `q = 2` the tetrahedral coefficient of `(2, 2, 0, 2, 2, 2)` is the trihedral coefficient
`-[3][4]/[2]² = -357/40` of `(2, 2, 2)`. -/
theorem tetrahedralCoefficient_two_two :
    tetrahedralCoefficient two 2 2 0 2 2 2 = -(357 / 40 : ℂ) := by
  simp [tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum, racahQuadSum,
    Fin.prod_univ_four, Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ,
    sum_range_succ, two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- Outside the admissible 6-tuples the formula is kept: the tetrahedral coefficient of
`(2, 0, 0, 0, 0, 0)` is `0`, its sum being empty. -/
theorem tetrahedralCoefficient_two_zero_zero (q : ℂˣ) :
    tetrahedralCoefficient q 2 0 0 0 0 0 = 0 := by
  simp [tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum, racahQuadSum]

/-! ### The trihedral coefficient -/

/-- The trihedral coefficient at `q = A ^ 2` is the trihedral coefficient `TuraevViro.theta` of the
Turaev–Viro state sums at `A`. -/
theorem trihedralCoefficient_eq_theta (A : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient (A ^ 2) i j k = TuraevViro.theta A i j k := by
  simp only [trihedralCoefficient, TuraevViro.theta, balancedFactorial_eq_qFactorial]
  ring

/-- The trihedral coefficient of `(0, 0, 0)` is `1`. -/
theorem trihedralCoefficient_zero (q : ℂˣ) : trihedralCoefficient q 0 0 0 = 1 := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [trihedralCoefficient_eq_theta, TuraevViro.CoefficientSanity.theta_zero]

/-- The trihedral coefficient of `(1, 1, 0)` is `-[2] = -(q + q⁻¹)`. -/
theorem trihedralCoefficient_one_one_zero (q : ℂˣ) :
    trihedralCoefficient q 1 1 0 = -((q : ℂ) + (q : ℂ)⁻¹) := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [trihedralCoefficient_eq_theta, TuraevViro.CoefficientSanity.theta_one_one_zero,
    Units.val_inv_eq_inv_val]

/-- The trihedral coefficient of `(i, i, 0)` is `(-1)^i [i + 1]`, the value of a loop coloured
`i`, at every `q` at which `[i]!` does not vanish. -/
theorem trihedralCoefficient_loop (q : ℂˣ) (i : ℕ) (h : balancedFactorial q i ≠ 0) :
    trihedralCoefficient q i i 0 = (-1) ^ i * balancedInt q (i + 1) := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [trihedralCoefficient_eq_theta]
  exact TuraevViro.CoefficientSanity.theta_loop A i h

/-- The trihedral coefficient does not depend on the order of the first two colours. -/
theorem trihedralCoefficient_comm (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j i k := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [trihedralCoefficient_eq_theta, trihedralCoefficient_eq_theta]
  exact TuraevViro.CoefficientSanity.theta_comm A i j k

/-- The trihedral coefficient is invariant under cyclic permutation of the colours. -/
theorem trihedralCoefficient_rotate (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j k i := by
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  rw [trihedralCoefficient_eq_theta, trihedralCoefficient_eq_theta]
  exact TuraevViro.CoefficientSanity.theta_rotate A i j k

/-- At the level `3`, that is at a primitive cube root of unity `q`, the trihedral coefficients of
the admissible triples `(0, 0, 0)` and `(1, 1, 0)` are `1`. -/
theorem trihedralCoefficient_level_three {q : ℂˣ} (hq : IsPrimitiveRoot q 3) :
    trihedralCoefficient q 0 0 0 = 1 ∧ trihedralCoefficient q 1 1 0 = 1 := by
  have h := balancedInt_two_of_isPrimitiveRoot_three hq
  change QuantumGroup.qInt q 2 = -1 at h
  rw [QuantumGroup.qInt_two, Units.val_inv_eq_inv_val] at h
  exact ⟨trihedralCoefficient_zero q, by rw [trihedralCoefficient_one_one_zero, h, neg_neg]⟩

/-- At `q = 2` the trihedral coefficient of `(0, 2, 2)` is the value `[3] = 21/4` of a loop
coloured `2`. -/
theorem trihedralCoefficient_two_zero_two_two :
    trihedralCoefficient two 0 2 2 = (21 / 4 : ℂ) := by
  simp [trihedralCoefficient, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `q = 2` the trihedral coefficient of `(2, 2, 2)` is `-[3][4]/[2]² = -357/40`. -/
theorem trihedralCoefficient_two_two_two_two :
    trihedralCoefficient two 2 2 2 = -(357 / 40 : ℂ) := by
  simp [trihedralCoefficient, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- Outside the admissible triples the formula is kept, with halves rounded down and truncated
subtraction: the trihedral coefficient of `(1, 0, 0)`, whose sum is odd, is `1`. -/
theorem trihedralCoefficient_one_zero_zero (q : ℂˣ) : trihedralCoefficient q 1 0 0 = 1 := by
  simp [trihedralCoefficient, balancedFactorial, balancedInt]

/-! ### The triangle coefficient -/

/-- The square of the triangle coefficient of an admissible triple: when `x = b₀ + b₁ - b₂`,
`y = b₀ + b₂ - b₁`, `w = b₁ + b₂ - b₀` and `s = b₀ + b₁ + b₂` are natural numbers,
`Δ(b₀, b₁, b₂)² = [x]! [y]! [w]! / [s + 1]!`. -/
theorem spinTriangleCoefficient_sq (v : ℂˣ) {b₀ b₁ b₂ : ℚ} {x y w s : ℕ}
    (hx : (x : ℚ) = b₀ + b₁ - b₂) (hy : (y : ℚ) = b₀ + b₂ - b₁) (hw : (w : ℚ) = b₁ + b₂ - b₀)
    (hs : (s : ℚ) = b₀ + b₁ + b₂) :
    spinTriangleCoefficient v b₀ b₁ b₂ ^ 2 =
      balancedFactorial v x * balancedFactorial v y * balancedFactorial v w /
        balancedFactorial v (s + 1) := by
  rw [spinTriangleCoefficient, cpow_half_sq, ← hx, ← hy, ← hw, ← hs, Nat.floor_natCast,
    Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

/-- The triangle coefficient of `(0, 0, 0)` is `1`. -/
theorem spinTriangleCoefficient_zero (v : ℂˣ) : spinTriangleCoefficient v 0 0 0 = 1 := by
  simp [spinTriangleCoefficient, balancedFactorial, balancedInt]

/-- The triangle coefficient does not depend on the order of the first two colours. -/
theorem spinTriangleCoefficient_comm (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    spinTriangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₁ b₀ b₂ := by
  simp only [spinTriangleCoefficient]
  rw [show b₁ + b₀ - b₂ = b₀ + b₁ - b₂ by ring, show b₁ + b₀ + b₂ = b₀ + b₁ + b₂ by ring]
  congr 2
  ring

/-- The triangle coefficient is invariant under cyclic permutation of the colours. -/
theorem spinTriangleCoefficient_rotate (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    spinTriangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₁ b₂ b₀ := by
  simp only [spinTriangleCoefficient]
  rw [show b₁ + b₀ - b₂ = b₀ + b₁ - b₂ by ring, show b₁ + b₂ + b₀ = b₀ + b₁ + b₂ by ring,
    show b₂ + b₀ - b₁ = b₀ + b₂ - b₁ by ring]
  congr 2
  ring

/-- `Δ(½, ½, 0) = (1 / [2])^{1/2}`, the principal square root of `(v + v⁻¹)⁻¹`. -/
theorem spinTriangleCoefficient_half_half_zero (v : ℂˣ) :
    spinTriangleCoefficient v (1 / 2) (1 / 2) 0 = (((v : ℂ) + (v : ℂ)⁻¹)⁻¹) ^ (1 / 2 : ℂ) := by
  have e1 : ⌊(1 / 2 : ℚ) + 1 / 2 - 0⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 / 2 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num
  have e3 : ⌊(1 / 2 : ℚ) + 1 / 2 + 0⌋₊ = 1 := by norm_num
  rw [spinTriangleCoefficient, e1, e2, e3]
  change (qFactorial v 1 * qFactorial v 0 * qFactorial v 0 / qFactorial v (1 + 1)) ^ (1 / 2 : ℂ) = _
  rw [qFactorial_two, qFactorial_one, qFactorial_zero, Units.val_inv_eq_inv_val]
  norm_num

/-- At `v = 2`, where `[2] = 5/2`, `Δ(½, ½, 0)` is the positive real number `√(2/5)`. -/
theorem spinTriangleCoefficient_two_half_half_zero :
    spinTriangleCoefficient two (1 / 2) (1 / 2) 0 = ((Real.sqrt (2 / 5) : ℝ) : ℂ) := by
  rw [spinTriangleCoefficient_half_half_zero, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by norm_num)]
  simp only [two, Units.val_mk0]
  norm_num

/-- At `v = 2`, where `[4]! = 8925/64`, `Δ(1, 1, 1)` is the positive real number
`√(64/8925)`. -/
theorem spinTriangleCoefficient_two_one_one_one :
    spinTriangleCoefficient two 1 1 1 = ((Real.sqrt (64 / 8925) : ℝ) : ℂ) := by
  have e1 : ⌊(1 : ℚ) + 1 - 1⌋₊ = 1 := by norm_num
  have e2 : ⌊(1 : ℚ) + 1 + 1⌋₊ = 3 := by norm_num
  rw [spinTriangleCoefficient, e1, e2, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  simp [balancedFactorial, balancedInt, prod_range_succ, sum_range_succ, two,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At a primitive cube root of unity `v`, where `[2] = -1`, the radicand of `Δ(½, ½, 0)` is the
negative real number `-1` and the coefficient is `√-1`: the square root of a negative real `x` is
`√|x| · √-1`. -/
theorem spinTriangleCoefficient_cube_root {v : ℂˣ} (hv : IsPrimitiveRoot v 3) :
    spinTriangleCoefficient v (1 / 2) (1 / 2) 0 = Complex.I := by
  have h := balancedInt_two_of_isPrimitiveRoot_three hv
  change QuantumGroup.qInt v 2 = -1 at h
  rw [QuantumGroup.qInt_two, Units.val_inv_eq_inv_val] at h
  rw [spinTriangleCoefficient_half_half_zero, h, inv_neg_one, neg_one_cpow_half]

/-- The spin triangle coefficient is the triangle coefficient `QuantumGroup.triangleCoefficient`,
for every unit and all rational colours. -/
theorem spinTriangleCoefficient_eq_triangleCoefficient (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    spinTriangleCoefficient v b₀ b₁ b₂ = triangleCoefficient v b₀ b₁ b₂ := by
  have key : ∀ n : ℕ, ∏ i ∈ range n, ∑ k ∈ range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) =
      balancedFactorial v n := by
    intro n
    refine prod_congr rfl fun i _ => ?_
    have hn : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    simp only [balancedInt, Int.sign_eq_one_of_pos (show (0 : ℤ) < (i : ℤ) + 1 by omega), hn,
      Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    ring
  simp only [spinTriangleCoefficient, triangleCoefficient, key]

/-- At the root `e^{2πi/r}` the triangle coefficient of halved colours that the `6j`-symbol uses is
the spin triangle coefficient `Δ(a/2, b/2, c/2)`. -/
theorem triangleCoefficient_turaevViroRoot_eq_spin (r a b c : ℕ) :
    triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
      spinTriangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) := by
  have hs : ⌊(a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2⌋₊ = (a + b + c) / 2 := by
    rw [show (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 = ((a + b + c : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  rw [triangleCoefficient_turaevViroRoot]
  simp only [spinTriangleCoefficient, floor_half_add_sub, hs]
  congr 2
  ring

/-- The page's factor of an admissible triple: for `r ≥ 3`, the triangle inequalities and an even
sum, the triangle coefficient is `ζ_r^{1/2} ({x}! {y}! {w}! / {s + 1}!)^{1/2}` with
`{n}! = ∏_{1 ≤ m ≤ n} 2 sin (2mπ/r)`. -/
theorem triangleCoefficient_turaevViroRoot_eq_page (r a b c : ℕ) (hr : 3 ≤ r) (hc : c ≤ a + b)
    (ha : a ≤ b + c) (hb : b ≤ a + c) (he : Even (a + b + c)) :
    triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
      let F : ℕ → ℂ := fun n => ∏ k ∈ range n,
        ((2 * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * Real.pi / r) : ℝ) : ℂ)
      (turaevViroZeta r : ℂ) ^ (1 / 2 : ℂ) *
        (F ((a + b - c) / 2) * F ((b + c - a) / 2) * F ((a + c - b) / 2) /
          F ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ) := by
  have hF : ∀ n : ℕ, ∏ k ∈ range n,
      ((2 * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * Real.pi / r) : ℝ) : ℂ) =
        (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n := by
    intro n
    rw [balancedFactorial, show (turaevViroZeta r : ℂ) ^ n =
      ∏ _k ∈ range n, (turaevViroZeta r : ℂ) by rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [turaevViroZeta_mul_balancedInt_eq_two_sin]
    push_cast
    ring_nf
  dsimp only
  rw [hF, hF, hF, hF, zeta_cpow_half_mul_eq_triangleCoefficient r a b c hr hc ha hb he]

/-! ### The normalised `6j`-symbol of half-integer colours -/

/-- The normalised `6j`-symbol of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem spinSixJSymbol_zero (v : ℂˣ) : spinSixJSymbol v 0 0 0 0 0 0 = 1 := by
  simp [spinSixJSymbol, spinTriangleCoefficient_zero, sixJSymbol_zero]

/-- The normalised `6j`-symbol does not change when the first two columns are exchanged. -/
theorem spinSixJSymbol_swap (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ = spinSixJSymbol v b₁ b₀ b₂ b₄ b₃ b₅ := by
  simp only [spinSixJSymbol]
  rw [sixJSymbol_swap v ⌊2 * b₀⌋₊, spinTriangleCoefficient_comm v b₁ b₀ b₂,
    spinTriangleCoefficient_comm v b₁ b₃ b₅, spinTriangleCoefficient_comm v b₄ b₀ b₅,
    spinTriangleCoefficient_comm v b₄ b₃ b₂,
    show b₁ + b₀ + b₂ + b₄ + b₃ + b₅ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
  ring

/-- The normalised `6j`-symbol does not change when the columns are permuted cyclically. -/
theorem spinSixJSymbol_rotate (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ = spinSixJSymbol v b₁ b₂ b₀ b₄ b₅ b₃ := by
  simp only [spinSixJSymbol]
  rw [sixJSymbol_rotate v ⌊2 * b₀⌋₊, spinTriangleCoefficient_rotate v b₀ b₁ b₂,
    spinTriangleCoefficient_rotate v b₃ b₁ b₅, spinTriangleCoefficient_rotate v b₃ b₄ b₂,
    spinTriangleCoefficient_rotate v b₄ b₂ b₃, spinTriangleCoefficient_rotate v b₀ b₄ b₅,
    spinTriangleCoefficient_rotate v b₄ b₅ b₀,
    show b₁ + b₂ + b₀ + b₄ + b₅ + b₃ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
  ring

/-- The normalised `6j`-symbol does not change when the two rows are exchanged in the first two
columns. -/
theorem spinSixJSymbol_flip (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ = spinSixJSymbol v b₃ b₄ b₂ b₀ b₁ b₅ := by
  simp only [spinSixJSymbol]
  rw [sixJSymbol_flip v ⌊2 * b₀⌋₊,
    show b₃ + b₄ + b₂ + b₀ + b₁ + b₅ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
  ring

/-- The normalised `6j`-symbol does not change when the two rows are exchanged in the last two
columns: `|i j k; l m n| = |i m n; l j k|`. -/
theorem spinSixJSymbol_flip_right (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ = spinSixJSymbol v b₀ b₄ b₅ b₃ b₁ b₂ := by
  rw [spinSixJSymbol_rotate v b₀ b₁ b₂ b₃ b₄ b₅, spinSixJSymbol_flip v b₁ b₂ b₀ b₄ b₅ b₃,
    spinSixJSymbol_rotate v b₄ b₅ b₀ b₁ b₂ b₃, spinSixJSymbol_rotate v b₅ b₀ b₄ b₂ b₃ b₁]

/-- The bare `6j`-symbol with a colour `0` opposite to a colour `2b`: for `b ≤ a` the sum has the
one term `z = a + b`, and the symbol of `(a, a, 0, a, a, 2b)` is
`(-1)^(a+b) [a+b+1]! / ([b]!² [a-b]!)`. -/
theorem sixJSymbol_zero_colour_opposite (v : ℂˣ) {a b : ℕ} (hb : b ≤ a) :
    sixJSymbol v a a 0 a a (2 * b) =
      (-1) ^ (a + b) * balancedFactorial v (a + b + 1) /
        (balancedFactorial v b * balancedFactorial v b * balancedFactorial v (a - b)) := by
  have h1 : (a + a + 0) / 2 = a := by omega
  have h2 : (a + a + 2 * b) / 2 = a + b := by omega
  have h3 : (0 + a + a) / 2 = a := by omega
  have h4 : (a + a + a + a) / 2 = 2 * a := by omega
  have h5 : (a + 0 + a + 2 * b) / 2 = a + b := by omega
  have h6 : max (max a (a + b)) (max (a + b) a) = a + b := by omega
  have h7 : min (2 * a) (min (a + b) (a + b)) = a + b := by omega
  have h8 : a + b - a = b := by omega
  have h9 : 2 * a - (a + b) = a - b := by omega
  simp only [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h1, h2, h3, h4, h5, h6, h7,
    Icc_self, sum_singleton, h8, h9, Nat.sub_self]
  have h0 : balancedFactorial v 0 = 1 := by simp [balancedFactorial]
  rw [h0]
  ring

/-- The normalised `6j`-symbol with a colour `0`: for a natural number `b ≤ a` (so that
`(a/2, a/2, b)` is an admissible triple) and a unit `v` at which the quantum integers
`[1], …, [a + b + 1]` do not vanish, `|a/2 a/2 0; a/2 a/2 b| = (-1)^a / [a + 1]`, whatever `b`. -/
theorem spinSixJSymbol_zero_colour (v : ℂˣ) {a b : ℕ} (hb : b ≤ a)
    (hv : ∀ n : ℕ, 0 < n → n ≤ a + b + 1 → balancedInt v (n : ℤ) ≠ 0) :
    spinSixJSymbol v (a / 2) (a / 2) 0 (a / 2) (a / 2) b =
      (-1) ^ a / balancedInt v ((a : ℤ) + 1) := by
  have hF : ∀ n : ℕ, n ≤ a + b + 1 → balancedFactorial v n ≠ 0 := by
    intro n hn
    unfold balancedFactorial
    refine prod_ne_zero_iff.2 fun k hk => ?_
    exact_mod_cast hv (k + 1) (Nat.succ_pos k) (le_trans (Nat.succ_le_of_lt (mem_range.1 hk)) hn)
  have hΔ₀ := spinTriangleCoefficient_sq v (b₀ := (a : ℚ) / 2) (b₁ := (a : ℚ) / 2) (b₂ := 0)
    (x := a) (y := 0) (w := 0) (s := a) (by ring) (by simp) (by simp) (by ring)
  have hΔ₁ := spinTriangleCoefficient_sq v (b₀ := (a : ℚ) / 2) (b₁ := (a : ℚ) / 2) (b₂ := b)
    (x := a - b) (y := b) (w := b) (s := a + b) (by rw [Nat.cast_sub hb]; ring) (by ring)
    (by ring) (by push_cast; ring)
  have e1 : ⌊(2 : ℚ) * ((a : ℚ) / 2)⌋₊ = a := by
    rw [show (2 : ℚ) * ((a : ℚ) / 2) = a by ring, Nat.floor_natCast]
  have e2 : ⌊(2 : ℚ) * 0⌋₊ = 0 := by simp
  have e3 : ⌊(2 : ℚ) * (b : ℚ)⌋₊ = 2 * b := by
    rw [show (2 : ℚ) * (b : ℚ) = ((2 * b : ℕ) : ℚ) by push_cast; ring, Nat.floor_natCast]
  have e4 : ⌊(2 : ℚ) * ((a : ℚ) / 2 + (a : ℚ) / 2 + 0 + (a : ℚ) / 2 + (a : ℚ) / 2 + b)⌋ =
      ((4 * a + 2 * b : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * ((a : ℚ) / 2 + (a : ℚ) / 2 + 0 + (a : ℚ) / 2 + (a : ℚ) / 2 + b) =
      (((4 * a + 2 * b : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
  have e5 : Complex.I ^ (-((4 * a + 2 * b : ℕ) : ℤ)) = (-1) ^ b := by
    rw [zpow_neg, zpow_natCast, pow_add, pow_mul, pow_mul, Complex.I_pow_four, Complex.I_sq,
      one_pow, one_mul, ← inv_pow, inv_neg_one]
  have e6 : balancedFactorial v (a + 1) = balancedFactorial v a * balancedInt v ((a : ℤ) + 1) := by
    unfold balancedFactorial
    rw [prod_range_succ]
  have h0 : balancedFactorial v 0 = 1 := by simp [balancedFactorial]
  have ha := hF a (by omega)
  have ha1 := hF (a + 1) (by omega)
  have hb' := hF b (by omega)
  have hab := hF (a - b) (by omega)
  have hab1 := hF (a + b + 1) le_rfl
  have hint : balancedInt v ((a : ℤ) + 1) ≠ 0 := by
    exact_mod_cast hv (a + 1) (Nat.succ_pos a) (by omega)
  rw [spinSixJSymbol, e1, e2, e3, e4, e5, sixJSymbol_zero_colour_opposite v hb]
  rw [h0, e6] at hΔ₀
  have key : spinTriangleCoefficient v (a / 2) (a / 2) 0 *
      spinTriangleCoefficient v (a / 2) (a / 2) b * spinTriangleCoefficient v (a / 2) (a / 2) b *
        spinTriangleCoefficient v (a / 2) (a / 2) 0 =
      spinTriangleCoefficient v (a / 2) (a / 2) 0 ^ 2 *
        spinTriangleCoefficient v (a / 2) (a / 2) b ^ 2 := by ring
  rw [key, hΔ₀, hΔ₁, pow_add]
  field_simp
  ring_nf
  rw [mul_comm b 2, pow_mul, neg_one_sq, one_pow]

/-- The same with the colour `0` in the lower row: `|a/2 a/2 b; a/2 a/2 0| = (-1)^a / [a + 1]`. -/
theorem spinSixJSymbol_zero_colour_right (v : ℂˣ) {a b : ℕ} (hb : b ≤ a)
    (hv : ∀ n : ℕ, 0 < n → n ≤ a + b + 1 → balancedInt v (n : ℤ) ≠ 0) :
    spinSixJSymbol v (a / 2) (a / 2) b (a / 2) (a / 2) 0 =
      (-1) ^ a / balancedInt v ((a : ℤ) + 1) := by
  rw [spinSixJSymbol_flip_right, spinSixJSymbol_zero_colour v hb hv]

/-- At `v = 2` the quantum integers `[1], …, [4]` do not vanish. -/
theorem balancedInt_two_ne_zero {n : ℕ} (h0 : 0 < n) (hn : n ≤ 4) :
    balancedInt two (n : ℤ) ≠ 0 := by
  interval_cases n <;>
    simp [balancedInt, sum_range_succ, two, Units.val_zpow_eq_zpow_val] <;> norm_num

/-- At `v = 2`, where `[2] = 5/2`: `|½ ½ 0; ½ ½ 0| = -1/[2] = -2/5`. -/
theorem spinSixJSymbol_two_half_half_zero :
    spinSixJSymbol two (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 = -(2 / 5 : ℂ) := by
  have h := spinSixJSymbol_zero_colour two (a := 1) (b := 0) (by norm_num)
    (fun n h0 hn => balancedInt_two_ne_zero h0 (by omega))
  simp only [Nat.cast_one, Nat.cast_zero] at h
  rw [h]
  simp [balancedInt, sum_range_succ, two, Units.val_zpow_eq_zpow_val,
    (by decide : Int.sign 2 = 1)]
  norm_num

/-- At `v = 2` the value does not depend on the colour opposite to `0`:
`|½ ½ 0; ½ ½ 1| = -1/[2] = -2/5`. -/
theorem spinSixJSymbol_two_half_half_zero_one :
    spinSixJSymbol two (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 1 = -(2 / 5 : ℂ) := by
  have h := spinSixJSymbol_zero_colour two (a := 1) (b := 1) (by norm_num)
    (fun n h0 hn => balancedInt_two_ne_zero h0 (by omega))
  simp only [Nat.cast_one] at h
  rw [h]
  simp [balancedInt, sum_range_succ, two, Units.val_zpow_eq_zpow_val,
    (by decide : Int.sign 2 = 1)]
  norm_num

/-- At `v = 2`, where `[3] = 21/4`: `|1 1 0; 1 1 1| = 1/[3] = 4/21`. -/
theorem spinSixJSymbol_two_one_one_zero :
    spinSixJSymbol two 1 1 0 1 1 1 = (4 / 21 : ℂ) := by
  have h := spinSixJSymbol_zero_colour two (a := 2) (b := 1) (by norm_num)
    (fun n h0 hn => balancedInt_two_ne_zero h0 (by omega))
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  rw [show (2 : ℚ) / 2 = 1 by norm_num] at h
  rw [h]
  simp [balancedInt, sum_range_succ, two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `v = 2` the normalised `6j`-symbol of the regular 6-tuple `(1, 1, 1, 1, 1, 1)` is
`Δ(1, 1, 1)⁴ ([5]! - [4]!) = (64/8925)² · 2900625/1024 = 52/357`. -/
theorem spinSixJSymbol_two_regular : spinSixJSymbol two 1 1 1 1 1 1 = (52 / 357 : ℂ) := by
  have hΔ := spinTriangleCoefficient_sq two (b₀ := 1) (b₁ := 1) (b₂ := 1) (x := 1) (y := 1)
    (w := 1) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF : balancedFactorial two 1 * balancedFactorial two 1 * balancedFactorial two 1 /
      balancedFactorial two (3 + 1) = (64 / 8925 : ℂ) := by
    simp [balancedFactorial, balancedInt, prod_range_succ, sum_range_succ, two,
      Units.val_zpow_eq_zpow_val]
    norm_num
  rw [hF] at hΔ
  have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
  have e2 : ⌊(2 : ℚ) * (1 + 1 + 1 + 1 + 1 + 1)⌋ = 12 := by norm_num
  have e3 : Complex.I ^ (-(12 : ℤ)) = 1 := by
    rw [zpow_neg, show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
      Complex.I_pow_four, one_pow, inv_one]
  rw [spinSixJSymbol, e1, e2, e3, sixJSymbol_two_two,
    show spinTriangleCoefficient two 1 1 1 * spinTriangleCoefficient two 1 1 1 *
      spinTriangleCoefficient two 1 1 1 * spinTriangleCoefficient two 1 1 1 =
      (spinTriangleCoefficient two 1 1 1 ^ 2) ^ 2 by ring, hΔ]
  norm_num

/-- The weight of the tetrahedra of the figure-eight triangulation, `|a a b; a b b|`, at `v = 2` for
`(a, b) = (1, 2)`: the sum has the one term `-[6]!/[2]`, and the value is
`[2]/([4] [5]) = 64/5797`. -/
theorem spinSixJSymbol_two_figureEight : spinSixJSymbol two 1 1 2 1 2 2 = (64 / 5797 : ℂ) := by
  have h₁ := spinTriangleCoefficient_sq two (b₀ := 1) (b₁ := 1) (b₂ := 2) (x := 0) (y := 2)
    (w := 2) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := spinTriangleCoefficient_sq two (b₀ := 1) (b₁ := 2) (b₂ := 2) (x := 1) (y := 1)
    (w := 3) (s := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
  have e2 : ⌊(2 : ℚ) * 2⌋₊ = 4 := by norm_num
  have e3 : ⌊(2 : ℚ) * (1 + 1 + 2 + 1 + 2 + 2)⌋ = 18 := by norm_num
  have e4 : Complex.I ^ (-(18 : ℤ)) = -1 := by
    rw [zpow_neg, show (18 : ℤ) = ((4 * 4 + 2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add,
      pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_sq, inv_neg_one]
  rw [spinSixJSymbol, e1, e2, e3, e4,
    show spinTriangleCoefficient two 1 1 2 * spinTriangleCoefficient two 1 2 2 *
      spinTriangleCoefficient two 1 1 2 * spinTriangleCoefficient two 1 2 2 =
      spinTriangleCoefficient two 1 1 2 ^ 2 * spinTriangleCoefficient two 1 2 2 ^ 2 by ring, h₁, h₂]
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    two, Units.val_zpow_eq_zpow_val]
  norm_num

/-- The sign `√-1^{-2(i+j+k+l+m+n)}` when the sum of the colours is not an integer:
`|½ ½ 0; 0 0 ½| = -√-1 · Δ(½, ½, 0)`, where `√-1^{-3} = √-1` and the sum has the one term
`-[2]`. -/
theorem spinSixJSymbol_half_half_zero_zero_zero_half (v : ℂˣ) :
    spinSixJSymbol v (1 / 2) (1 / 2) 0 0 0 (1 / 2) =
      -(Complex.I * spinTriangleCoefficient v (1 / 2) (1 / 2) 0) := by
  have e1 : ⌊(2 : ℚ) * (1 / 2)⌋₊ = 1 := by norm_num
  have e2 : ⌊(2 : ℚ) * 0⌋₊ = 0 := by norm_num
  have e3 : ⌊(2 : ℚ) * (1 / 2 + 1 / 2 + 0 + 0 + 0 + 1 / 2)⌋ = 3 := by norm_num
  have e4 : Complex.I ^ (-(3 : ℤ)) = Complex.I := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_three,
      inv_neg, Complex.inv_I, neg_neg]
  have e5 : sixJSymbol v 1 1 0 0 0 1 = -((v : ℂ) + (v : ℂ)⁻¹) := by
    rw [sixJSymbol_flip, sixJSymbol_zero_one]
  have e6 : spinTriangleCoefficient v (1 / 2) 0 (1 / 2) =
      spinTriangleCoefficient v (1 / 2) (1 / 2) 0 :=
    (spinTriangleCoefficient_rotate v (1 / 2) (1 / 2) 0).symm
  have e7 : spinTriangleCoefficient v 0 (1 / 2) (1 / 2) =
      spinTriangleCoefficient v (1 / 2) (1 / 2) 0 := by
    rw [← spinTriangleCoefficient_rotate v (1 / 2) 0 (1 / 2), e6]
  rw [spinSixJSymbol, e1, e2, e3, e4, e5, e6, e7, spinTriangleCoefficient_zero]
  have hsq := spinTriangleCoefficient_half_half_zero v
  rcases eq_or_ne ((v : ℂ) + (v : ℂ)⁻¹) 0 with h | h
  · rw [hsq, h, inv_zero, Complex.zero_cpow (by norm_num)]
    ring
  · have h2 : spinTriangleCoefficient v (1 / 2) (1 / 2) 0 ^ 2 = ((v : ℂ) + (v : ℂ)⁻¹)⁻¹ := by
      rw [hsq, cpow_half_sq]
    have h3 : spinTriangleCoefficient v (1 / 2) (1 / 2) 0 ^ 2 * ((v : ℂ) + (v : ℂ)⁻¹) = 1 := by
      rw [h2, inv_mul_cancel₀ h]
    linear_combination (-(Complex.I * spinTriangleCoefficient v (1 / 2) (1 / 2) 0)) * h3

/-- At `v = 2`: `|½ ½ 0; 0 0 ½| = -√-1 · √(2/5)`, an imaginary number. -/
theorem spinSixJSymbol_two_half_half_zero_zero_zero_half :
    spinSixJSymbol two (1 / 2) (1 / 2) 0 0 0 (1 / 2) =
      -(Complex.I * ((Real.sqrt (2 / 5) : ℝ) : ℂ)) := by
  rw [spinSixJSymbol_half_half_zero_zero_zero_half, spinTriangleCoefficient_two_half_half_zero]

/-- At the level `3`, at a primitive cube root of unity `v` (where `[2] = -1` and
`Δ(½, ½, 0) = √-1`), the normalised `6j`-symbols of the admissible 6-tuples `(0, 0, 0, 0, 0, 0)`,
`(½, ½, 0, ½, ½, 0)` and `(½, ½, 0, 0, 0, ½)` are `1`. -/
theorem spinSixJSymbol_level_three {v : ℂˣ} (hv : IsPrimitiveRoot v 3) :
    spinSixJSymbol v 0 0 0 0 0 0 = 1 ∧ spinSixJSymbol v (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 = 1 ∧
      spinSixJSymbol v (1 / 2) (1 / 2) 0 0 0 (1 / 2) = 1 := by
  have h2 := balancedInt_two_of_isPrimitiveRoot_three hv
  refine ⟨spinSixJSymbol_zero v, ?_, ?_⟩
  · have h := spinSixJSymbol_zero_colour v (a := 1) (b := 0) (by norm_num) (fun n h0 hn => by
      have hn' : n = 1 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl
      · simp [balancedInt]
      · rw [Nat.cast_ofNat, h2]
        norm_num)
    simp only [Nat.cast_one, Nat.cast_zero] at h
    rw [h, show ((1 : ℤ) + 1) = 2 by norm_num, h2]
    norm_num
  · rw [spinSixJSymbol_half_half_zero_zero_zero_half, spinTriangleCoefficient_cube_root hv]
    simp

/-! ### The `6j`-symbol of even colours at `e^{2πi/r}` -/

/-- The `6j`-symbol of even colours at `q = e^{2πi/r}` is the normalised `6j`-symbol of the halved
colours at `v = e^{2πi/r}`: for `r ≥ 3` and an admissible 6-tuple `(a₁, …, a₆)`,
`|a₁ a₂ a₃; a₄ a₅ a₆| = |a₁/2 a₂/2 a₃/2; a₄/2 a₅/2 a₆/2|`. The powers of `2 sin (2π/r)` cancel and
`√-1^λ = √-1^{-λ}` since `λ = a₁ + ⋯ + a₆` is even. -/
theorem turaevViroSixJSymbol_eq_spinSixJSymbol (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ) (hr : 3 ≤ r)
    (h₁ : IsAdmissibleTuraevViroTriple r a₁ a₂ a₃) (h₂ : IsAdmissibleTuraevViroTriple r a₂ a₄ a₆)
    (h₃ : IsAdmissibleTuraevViroTriple r a₁ a₅ a₆) (h₄ : IsAdmissibleTuraevViroTriple r a₃ a₄ a₅) :
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      spinSixJSymbol (turaevViroRoot r) (a₁ / 2) (a₂ / 2) (a₃ / 2) (a₄ / 2) (a₅ / 2) (a₆ / 2) := by
  have hζ' : (turaevViroZeta r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne'
  have ev : ∀ {a}, a ∈ turaevViroColors r → Even a := fun h => (mem_filter.1 h).2
  obtain ⟨c₁, c₂, c₃, -, s₁, s₂, s₃⟩ := h₁
  obtain ⟨-, c₄, c₆, -, s₄, s₅, s₆⟩ := h₂
  obtain ⟨-, c₅, -, -, s₇, s₈, s₉⟩ := h₃
  obtain ⟨-, -, -, -, s₁₀, s₁₁, s₁₂⟩ := h₄
  have E₁ : Even (a₁ + a₂ + a₃) := ((ev c₁).add (ev c₂)).add (ev c₃)
  have E₂ : Even (a₂ + a₄ + a₆) := ((ev c₂).add (ev c₄)).add (ev c₆)
  have E₃ : Even (a₁ + a₅ + a₆) := ((ev c₁).add (ev c₅)).add (ev c₆)
  have E₄ : Even (a₃ + a₄ + a₅) := ((ev c₃).add (ev c₄)).add (ev c₅)
  have hfl : ∀ a : ℕ, ⌊(2 : ℚ) * ((a : ℚ) / 2)⌋₊ = a := fun a => by
    rw [show (2 : ℚ) * ((a : ℚ) / 2) = a by ring, Nat.floor_natCast]
  have hsum : ⌊(2 : ℚ) * ((a₁ : ℚ) / 2 + a₂ / 2 + a₃ / 2 + a₄ / 2 + a₅ / 2 + a₆ / 2)⌋ =
      ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * ((a₁ : ℚ) / 2 + a₂ / 2 + a₃ / 2 + a₄ / 2 + a₅ / 2 + a₆ / 2) =
      (((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
  have hI : Complex.I ^ (-((a₁ + a₂ + a₃ + a₄ + a₅ + a₆ : ℕ) : ℤ)) =
      Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) := by
    obtain ⟨k, hk⟩ : Even (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) :=
      (((((ev c₁).add (ev c₂)).add (ev c₃)).add (ev c₄)).add (ev c₅)).add (ev c₆)
    rw [zpow_neg, zpow_natCast, hk, ← two_mul, pow_mul, Complex.I_sq, ← inv_pow, inv_neg_one]
  rw [turaevViroSixJSymbol, spinSixJSymbol,
    racahSum_turaevViro_eq_zeta_mul_sixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ hr E₁ E₃ E₂ E₄,
    triangleCoefficient_turaevViroRoot_eq_spin r a₁ a₂ a₃,
    triangleCoefficient_turaevViroRoot_eq_spin r a₂ a₄ a₆,
    triangleCoefficient_turaevViroRoot_eq_spin r a₁ a₅ a₆,
    triangleCoefficient_turaevViroRoot_eq_spin r a₃ a₄ a₅,
    hfl, hfl, hfl, hfl, hfl, hfl, hsum, hI,
    spinTriangleCoefficient_comm (turaevViroRoot r) (a₂ / 2) (a₄ / 2) (a₆ / 2),
    spinTriangleCoefficient_rotate (turaevViroRoot r) (a₃ / 2) (a₄ / 2) (a₅ / 2)]
  field_simp

/-- The triple `(0, 0, 0)` is admissible at every `r ≥ 3`. -/
theorem isAdmissibleTuraevViroTriple_zero {r : ℕ} (hr : 3 ≤ r) :
    IsAdmissibleTuraevViroTriple r 0 0 0 := by
  have h0 : 0 ∈ turaevViroColors r := by
    simp only [turaevViroColors, mem_filter, mem_range]
    exact ⟨by omega, by decide⟩
  exact ⟨h0, h0, h0, by omega, by omega, by omega, by omega⟩

/-- The triples `(2, 2, 0)`, `(2, 0, 2)` and `(0, 2, 2)` are admissible at every `r ≥ 5`. -/
theorem isAdmissibleTuraevViroTriple_two_two_zero {r : ℕ} (hr : 5 ≤ r) :
    IsAdmissibleTuraevViroTriple r 2 2 0 ∧ IsAdmissibleTuraevViroTriple r 2 0 2 ∧
      IsAdmissibleTuraevViroTriple r 0 2 2 := by
  have h0 : 0 ∈ turaevViroColors r := by
    simp only [turaevViroColors, mem_filter, mem_range]
    exact ⟨by omega, by decide⟩
  have h2 : 2 ∈ turaevViroColors r := by
    simp only [turaevViroColors, mem_filter, mem_range]
    exact ⟨by omega, by decide⟩
  exact ⟨⟨h2, h2, h0, by omega, by omega, by omega, by omega⟩,
    ⟨h2, h0, h2, by omega, by omega, by omega, by omega⟩,
    ⟨h0, h2, h2, by omega, by omega, by omega, by omega⟩⟩

/-- For `r ≥ 3` the `6j`-symbol of `(0, 0, 0, 0, 0, 0)` at `e^{2πi/r}` is `1`. -/
theorem turaevViroSixJSymbol_zero (r : ℕ) (hr : 3 ≤ r) :
    turaevViroSixJSymbol r 0 0 0 0 0 0 = 1 := by
  have h := isAdmissibleTuraevViroTriple_zero hr
  rw [turaevViroSixJSymbol_eq_spinSixJSymbol r 0 0 0 0 0 0 hr h h h h]
  simp only [Nat.cast_zero, zero_div]
  exact spinSixJSymbol_zero _

/-- For odd `r ≥ 5` the `6j`-symbol of `(2, 2, 0, 2, 2, 0)` at `e^{2πi/r}` is `1/[3]`. -/
theorem turaevViroSixJSymbol_two_two_zero (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) :
    turaevViroSixJSymbol r 2 2 0 2 2 0 = (balancedInt (turaevViroRoot r) 3)⁻¹ := by
  obtain ⟨h, -, h'⟩ := isAdmissibleTuraevViroTriple_two_two_zero hr
  rw [turaevViroSixJSymbol_eq_spinSixJSymbol r 2 2 0 2 2 0 (by omega) h h h h']
  have key := spinSixJSymbol_zero_colour (turaevViroRoot r) (a := 2) (b := 0) (by norm_num)
    (fun n h0 hn => balancedInt_turaevViroRoot_ne_zero hodd h0 (by omega))
  simp only [Nat.cast_zero, zero_div] at key ⊢
  rw [key]
  norm_num

/-- The normalised `6j`-symbol of `(1, 1, 0, 0, 0, 1)`, where `√-1^{-6} = -1` and the sum has the
one term `[3]`: at a unit `v` at which `[2]` and `[3]` do not vanish it is `-Δ(1, 1, 0)`. -/
theorem spinSixJSymbol_one_one_zero_zero_zero_one (v : ℂˣ)
    (hv : ∀ n : ℕ, 0 < n → n ≤ 3 → balancedInt v (n : ℤ) ≠ 0) :
    spinSixJSymbol v 1 1 0 0 0 1 = -spinTriangleCoefficient v 1 1 0 := by
  have h2 : balancedInt v 2 ≠ 0 := by exact_mod_cast hv 2 (by norm_num) (by norm_num)
  have h3 : balancedInt v 3 ≠ 0 := by exact_mod_cast hv 3 (by norm_num) (by norm_num)
  have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
  have e2 : ⌊(2 : ℚ) * 0⌋₊ = 0 := by norm_num
  have e3 : ⌊(2 : ℚ) * (1 + 1 + 0 + 0 + 0 + 1)⌋ = 6 := by norm_num
  have e4 : Complex.I ^ (-(6 : ℤ)) = -1 := by
    rw [zpow_neg, show (6 : ℤ) = ((2 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
      Complex.I_sq]
    norm_num
  have h1 : balancedInt v 1 = 1 := by simp [balancedInt]
  have hF2 : balancedFactorial v 2 = balancedInt v 2 := by
    simp [balancedFactorial, prod_range_succ, h1]
  have hF3 : balancedFactorial v 3 = balancedInt v 2 * balancedInt v 3 := by
    simp [balancedFactorial, prod_range_succ, h1]
  have hF0 : balancedFactorial v 0 = 1 := by simp [balancedFactorial]
  have e5 : sixJSymbol v 2 2 0 0 0 2 = balancedInt v 3 := by
    rw [sixJSymbol_flip]
    simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, hF2, hF3, hF0]
    field_simp
  have e6 : spinTriangleCoefficient v 1 0 1 = spinTriangleCoefficient v 1 1 0 :=
    (spinTriangleCoefficient_rotate v 1 1 0).symm
  have e7 : spinTriangleCoefficient v 0 1 1 = spinTriangleCoefficient v 1 1 0 := by
    rw [← spinTriangleCoefficient_rotate v 1 0 1, e6]
  have hΔ := spinTriangleCoefficient_sq v (b₀ := 1) (b₁ := 1) (b₂ := 0) (x := 2) (y := 0)
    (w := 0) (s := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hF2, hF0, hF3] at hΔ
  have hΔ' : spinTriangleCoefficient v 1 1 0 ^ 2 * balancedInt v 3 = 1 := by
    rw [hΔ]
    field_simp
  rw [spinSixJSymbol, e1, e2, e3, e4, e5, e6, e7, spinTriangleCoefficient_zero]
  linear_combination (-spinTriangleCoefficient v 1 1 0) * hΔ'

/-- For odd `r ≥ 5` the `6j`-symbol of `(2, 2, 0, 0, 0, 2)` at `e^{2πi/r}`, where `√-1^λ = -1`,
is the negative of the triangle normalisation of `(2, 2, 0)`. -/
theorem turaevViroSixJSymbol_two_two_zero_zero_zero_two (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) :
    turaevViroSixJSymbol r 2 2 0 0 0 2 = -(triangleCoefficient (turaevViroRoot r)
        (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) := by
  obtain ⟨h, h', -⟩ := isAdmissibleTuraevViroTriple_two_two_zero hr
  have h0 := isAdmissibleTuraevViroTriple_zero (r := r) (by omega)
  rw [turaevViroSixJSymbol_eq_spinSixJSymbol r 2 2 0 0 0 2 (by omega) h h' h' h0,
    triangleCoefficient_turaevViroRoot_eq_spin r 2 2 0]
  simp only [Nat.cast_zero, zero_div, Nat.cast_ofNat, div_self (two_ne_zero' ℚ)]
  exact spinSixJSymbol_one_one_zero_zero_zero_one _
    (fun n h0 hn => balancedInt_turaevViroRoot_ne_zero hodd h0 (by omega))

/-- The triple `(2, 2, 2)` is admissible at every `r ≥ 5`. -/
theorem isAdmissibleTuraevViroTriple_two_two_two {r : ℕ} (hr : 5 ≤ r) :
    IsAdmissibleTuraevViroTriple r 2 2 2 := by
  have h2 : 2 ∈ turaevViroColors r := by
    simp only [turaevViroColors, mem_filter, mem_range]
    exact ⟨by omega, by decide⟩
  exact ⟨h2, h2, h2, by omega, by omega, by omega, by omega⟩

/-- For odd `r ≥ 5` the `6j`-symbol of `(2, 2, 0, 2, 2, 2)` at `e^{2πi/r}`, whose sum has the one
term `z = 3` with the sign `-1`, is `1/[3]` again: the value does not depend on the colour
opposite to `0`. -/
theorem turaevViroSixJSymbol_two_two_zero_two_two_two (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) :
    turaevViroSixJSymbol r 2 2 0 2 2 2 = (balancedInt (turaevViroRoot r) 3)⁻¹ := by
  obtain ⟨h, -, h'⟩ := isAdmissibleTuraevViroTriple_two_two_zero hr
  have h2 := isAdmissibleTuraevViroTriple_two_two_two hr
  rw [turaevViroSixJSymbol_eq_spinSixJSymbol r 2 2 0 2 2 2 (by omega) h h2 h2 h']
  have key := spinSixJSymbol_zero_colour (turaevViroRoot r) (a := 2) (b := 1) (by norm_num)
    (fun n h0 hn => balancedInt_turaevViroRoot_ne_zero hodd h0 (by omega))
  simp only [Nat.cast_zero, zero_div, Nat.cast_one, Nat.cast_ofNat,
    div_self (two_ne_zero' ℚ)] at key ⊢
  rw [key]
  norm_num

/-- At `q = e^{2πi/5}` the inverse of the quantum integer `[3] = -(√5 - 1)/2` is the negative of
the golden ratio. -/
theorem inv_balancedInt_turaevViroRoot_five_three :
    (balancedInt (turaevViroRoot 5) 3)⁻¹ = ((-((1 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [balancedInt_turaevViroRoot_five_three]
  refine inv_eq_of_mul_eq_one_right ?_
  push_cast
  linear_combination (1 / 4 : ℂ) * ofReal_sqrt_five_sq

/-- At `r = 5`, in the colours `{0, 2}`: `|2 2 0; 2 2 0| = 1/[3] = -(1 + √5)/2`, the negative of
the golden ratio. -/
theorem turaevViroSixJSymbol_five_two_two_zero :
    turaevViroSixJSymbol 5 2 2 0 2 2 0 = ((-((1 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [turaevViroSixJSymbol_two_two_zero 5 (by norm_num) (by decide),
    inv_balancedInt_turaevViroRoot_five_three]

/-- At `r = 5` the triangle normalisation of `(2, 2, 0)` is the principal square root of the
negative real number `1/[3] = -(1 + √5)/2`, that is `√-1 · √((1 + √5)/2)`. -/
theorem triangleCoefficient_turaevViroRoot_five_two_two_zero :
    (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
        (((0 : ℕ) : ℚ) / 2)) =
      Complex.I * ((Real.sqrt ((1 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  have h2 : balancedInt (turaevViroRoot 5) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 2)
      (by norm_num) (by norm_num)
  have h1 : balancedInt (turaevViroRoot 5) 1 = 1 := by simp [balancedInt]
  have hF2 : balancedFactorial (turaevViroRoot 5) 2 = balancedInt (turaevViroRoot 5) 2 := by
    simp [balancedFactorial, prod_range_succ, h1]
  have hF3 : balancedFactorial (turaevViroRoot 5) 3 =
      balancedInt (turaevViroRoot 5) 2 * balancedInt (turaevViroRoot 5) 3 := by
    simp [balancedFactorial, prod_range_succ, h1]
  have hF0 : balancedFactorial (turaevViroRoot 5) 0 = 1 := by simp [balancedFactorial]
  have hφ : (0 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by positivity
  rw [triangleCoefficient_turaevViroRoot 5 2 2 0]
  rw [show (2 + 2 - 0) / 2 = 2 from rfl, show (2 + 0 - 2) / 2 = 0 from rfl,
    show (2 + 2 + 0) / 2 + 1 = 3 from rfl, hF2, hF3, hF0,
    show balancedInt (turaevViroRoot 5) 2 * 1 * 1 /
      (balancedInt (turaevViroRoot 5) 2 * balancedInt (turaevViroRoot 5) 3) =
      (balancedInt (turaevViroRoot 5) 3)⁻¹ by field_simp,
    inv_balancedInt_turaevViroRoot_five_three]
  generalize (1 + Real.sqrt 5) / 2 = φ at hφ ⊢
  rw [Complex.ofReal_cpow_of_nonpos (by linarith), Real.sqrt_eq_rpow, Complex.ofReal_cpow hφ,
    show Complex.exp (Real.pi * Complex.I * (1 / 2)) = Complex.I by
      rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]]
  push_cast
  rw [neg_neg, mul_comm]

/-- At `r = 5` the `6j`-symbol of `(2, 2, 0, 0, 0, 2)` is the imaginary number
`-√-1 · √((1 + √5)/2)`: the square root of the negative real `1/[3]` is `√|1/[3]| · √-1`. -/
theorem turaevViroSixJSymbol_five_two_two_zero_zero_zero_two :
    turaevViroSixJSymbol 5 2 2 0 0 0 2 =
      -(Complex.I * ((Real.sqrt ((1 + Real.sqrt 5) / 2) : ℝ) : ℂ)) := by
  rw [turaevViroSixJSymbol_two_two_zero_zero_zero_two 5 (by norm_num) (by decide),
    triangleCoefficient_turaevViroRoot_five_two_two_zero]

/-- Outside the source's `r`: at `r = 0`, where `2 sin (2π/r)` is `0` by the convention
`x / 0 = 0`, every `6j`-symbol is `0`. -/
theorem turaevViroSixJSymbol_level_zero (a₁ a₂ a₃ a₄ a₅ a₆ : ℕ) :
    turaevViroSixJSymbol 0 a₁ a₂ a₃ a₄ a₅ a₆ = 0 := by
  simp [turaevViroSixJSymbol, turaevViroZeta]

/-- Outside the admissible 6-tuples the formula is kept: the `6j`-symbol of `(2, 0, 0, 0, 0, 0)`,
whose sum is empty, is `0` at every `r`. -/
theorem turaevViroSixJSymbol_two_zero_zero (r : ℕ) : turaevViroSixJSymbol r 2 0 0 0 0 0 = 0 := by
  simp [turaevViroSixJSymbol, racahSum, racahFaceSum, racahQuadSum]

/-! ### The level `5` -/

/-- The bare `6j`-symbol of the regular 6-tuple `(2, 2, 2, 2, 2, 2)` is `[5]! - [4]!`: the sum has
the two terms `z = 3` and `z = 4`. -/
theorem sixJSymbol_two_two_two (q : ℂˣ) :
    sixJSymbol q 2 2 2 2 2 2 = balancedFactorial q 5 - balancedFactorial q 4 := by
  have h : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, h, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial_zero, balancedFactorial_one]
  ring

/-- At the level `5`, at `q = e^{2πi/5}`, where `[2] = (√5 - 1)/2`, `[3] = -[2]`, `[4] = -1` and
`[5] = 0`, the `6j`-symbol of the admissible 6-tuple `(2, 2, 2, 2, 2, 2)` is
`-[4]! = -[2]² = -(3 - √5)/2`. -/
theorem sixJSymbol_level_five :
    sixJSymbol (turaevViroRoot 5) 2 2 2 2 2 2 = ((-((3 - Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [sixJSymbol_two_two_two, balancedFactorial_five, balancedFactorial_four,
    balancedInt_turaevViroRoot_five_five, balancedInt_turaevViroRoot_five_four,
    balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
  push_cast
  linear_combination (-(1 / 4 : ℂ)) * ofReal_sqrt_five_sq

/-- At the level `5`, at `q = e^{2πi/5}`, the trihedral coefficient of the admissible triple
`(2, 2, 2)` is `-[3] [4] / [2]² = -1/[2] = -(1 + √5)/2`, the negative of the golden ratio. -/
theorem trihedralCoefficient_level_five :
    trihedralCoefficient (turaevViroRoot 5) 2 2 2 = ((-((1 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [trihedralCoefficient, show (2 + 2 + 2) / 2 = 3 from rfl, show (2 + 2 - 2) / 2 = 1 from rfl,
    show 3 + 1 = 4 from rfl, balancedFactorial_four, balancedFactorial_one,
    balancedFactorial_two, balancedInt_turaevViroRoot_five_four,
    balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
  have h := ofReal_sqrt_five_sq
  have h1 := ofReal_sqrt_five_sub_one_ne_zero
  push_cast
  field_simp
  linear_combination h

/-- At the level `5`, at `q = e^{2πi/5}`, the tetrahedral coefficient of the admissible 6-tuple
`(2, 2, 2, 2, 2, 2)` is `-[4]! / [2]⁶ = -1/[2]⁴ = -(7 + 3 √5)/2`. -/
theorem tetrahedralCoefficient_level_five :
    tetrahedralCoefficient (turaevViroRoot 5) 2 2 2 2 2 2 =
      ((-((7 + 3 * Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [tetrahedralCoefficient, sixJSymbol_level_five]
  simp only [racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (2 + 2 + 2 + 2) / 2 - (2 + 2 + 2) / 2 = 1 from rfl, balancedFactorial_one,
    balancedFactorial_two, balancedInt_turaevViroRoot_five_two]
  have h := ofReal_sqrt_five_sq
  have h1 := ofReal_sqrt_five_sub_one_ne_zero
  push_cast
  field_simp
  linear_combination (37 - 5 * ((Real.sqrt 5 : ℝ) : ℂ) - 10 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
    18 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 3 - 11 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 4 +
    3 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 5) * h

/-- At the level `5`, at `v = e^{2πi/5}`, the normalised `6j`-symbol of the regular 6-tuple
`(1, 1, 1, 1, 1, 1)` is `Δ(1, 1, 1)⁴ ([5]! - [4]!) = -1/[4]! = -1/[2]² = -(3 + √5)/2`. -/
theorem spinSixJSymbol_level_five :
    spinSixJSymbol (turaevViroRoot 5) 1 1 1 1 1 1 = ((-((3 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  have hΔ := spinTriangleCoefficient_sq (turaevViroRoot 5) (b₀ := 1) (b₁ := 1) (b₂ := 1)
    (x := 1) (y := 1) (w := 1) (s := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show 3 + 1 = 4 from rfl, balancedFactorial_one, balancedFactorial_four,
    balancedInt_turaevViroRoot_five_four, balancedInt_turaevViroRoot_five_three,
    balancedInt_turaevViroRoot_five_two] at hΔ
  have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
  have e2 : ⌊(2 : ℚ) * (1 + 1 + 1 + 1 + 1 + 1)⌋ = 12 := by norm_num
  have e3 : Complex.I ^ (-(12 : ℤ)) = 1 := by
    rw [zpow_neg, show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
      Complex.I_pow_four, one_pow, inv_one]
  rw [spinSixJSymbol, e1, e2, e3, sixJSymbol_level_five,
    show spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
      spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
      spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
      spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 =
      (spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 ^ 2) ^ 2 by ring, hΔ]
  have h := ofReal_sqrt_five_sq
  have h1 := ofReal_sqrt_five_sub_one_ne_zero
  push_cast
  field_simp
  linear_combination (9 - ((Real.sqrt 5 : ℝ) : ℂ) - ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
    ((Real.sqrt 5 : ℝ) : ℂ) ^ 3) * h

/-- At `r = 5` the `6j`-symbol of the regular 6-tuple `(2, 2, 2, 2, 2, 2)` of even colours is
`-(3 + √5)/2`, the negative of the square of the golden ratio. -/
theorem turaevViroSixJSymbol_five_regular :
    turaevViroSixJSymbol 5 2 2 2 2 2 2 = ((-((3 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  have h := isAdmissibleTuraevViroTriple_two_two_two (r := 5) (by norm_num)
  rw [turaevViroSixJSymbol_eq_spinSixJSymbol 5 2 2 2 2 2 2 (by norm_num) h h h h]
  simp only [Nat.cast_ofNat, div_self (two_ne_zero' ℚ)]
  exact spinSixJSymbol_level_five

/-! ### Admissible colours of the examples -/

/-- At the level `3` the triples `(0, 0, 0)`, `(1, 1, 0)` and `(0, 1, 1)` are admissible, so that
the 6-tuples `(0, 0, 0, 0, 0, 0)`, `(0, 0, 0, 1, 1, 1)` and `(1, 1, 0, 1, 1, 0)` are; at the level
`5` the triple `(2, 2, 2)` is admissible, and at the level `3` it is not. -/
theorem isAdmissibleColorTriple_examples :
    IsAdmissibleColorTriple 3 0 0 0 ∧ IsAdmissibleColorTriple 3 1 1 0 ∧
      IsAdmissibleColorTriple 3 0 1 1 ∧ IsAdmissibleColorTriple 5 2 2 2 ∧
      ¬ IsAdmissibleColorTriple 3 2 2 2 := by
  unfold IsAdmissibleColorTriple levelColors
  decide

end QuantumGroup.SixJSymbolSanity
