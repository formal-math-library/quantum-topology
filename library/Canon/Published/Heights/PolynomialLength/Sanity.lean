/-
Tests for the length of a polynomial.
-/
import Canon.Published.Heights.PolynomialLength
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm

/-!
# Tests for the length of a polynomial

The length is computed for monomials and for some small polynomials over the integers and the
complex numbers.  It satisfies the triangle inequality, it is submultiplicative, it vanishes only at
the zero polynomial over a normed ring, and it lies between the largest norm of a coefficient, or
the Mahler measure, and the number of coefficients times that norm.
-/

namespace Published.Heights
namespace PolynomialLengthSanity

open scoped Polynomial

open Polynomial (C X monomial)

section Ring

variable {A : Type*} [SeminormedRing A]

/-- The length may be summed over any range that contains the degree. -/
theorem length_eq_sum_range (p : A[X]) {n : ℕ} (h : p.natDegree < n) :
    length p = ∑ i ∈ Finset.range n, ‖p.coeff i‖ := by
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · exact Finset.mem_range.2 ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt h)
  · rw [Polynomial.notMem_support_iff.1 hi, norm_zero]

/-- A monomial has the length of its coefficient. -/
theorem length_monomial (n : ℕ) (a : A) : length (monomial n a) = ‖a‖ := by
  rw [length_eq_sum_range _ (Nat.lt_succ_of_le (Polynomial.natDegree_monomial_le a)),
    Finset.sum_eq_single n]
  · rw [Polynomial.coeff_monomial_same]
  · intro i _ hi
    rw [Polynomial.coeff_monomial_of_ne _ hi, norm_zero]
  · intro h
    exact absurd (Finset.mem_range.2 n.lt_succ_self) h

/-- The triangle inequality. -/
theorem length_add_le (p q : A[X]) : length (p + q) ≤ length p + length q := by
  set n := max p.natDegree q.natDegree + 1 with hn
  rw [length_eq_sum_range (p + q) (n := n)
      ((Polynomial.natDegree_add_le p q).trans_lt (Nat.lt_succ_self _)),
    length_eq_sum_range p (n := n) (by omega), length_eq_sum_range q (n := n) (by omega),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Polynomial.coeff_add]
    exact norm_add_le _ _

/-- The triangle inequality for finite sums. -/
theorem length_sum_le {ι : Type*} (s : Finset ι) (f : ι → A[X]) :
    length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) :=
  Finset.le_sum_of_subadditive length (by simp [length]) length_add_le s f

/-- Multiplication by a monomial. -/
theorem length_monomial_mul_le (n : ℕ) (a : A) (q : A[X]) :
    length (monomial n a * q) ≤ ‖a‖ * length q := by
  have hdeg : (monomial n a * q).natDegree < n + (q.natDegree + 1) :=
    (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add_right (Polynomial.natDegree_monomial_le a) _)).trans_lt (by omega)
  rw [length_eq_sum_range _ hdeg, length_eq_sum_range q q.natDegree.lt_succ_self,
    Finset.sum_range_add, Finset.mul_sum, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [add_comm n i, Polynomial.coeff_monomial_mul]
    exact norm_mul_le _ _
  · intro i hi
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.X_pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', if_neg (by simpa using hi), mul_zero,
      norm_zero]

/-- The length is submultiplicative. -/
theorem length_mul_le (p q : A[X]) : length (p * q) ≤ length p * length q := by
  conv_lhs => rw [p.as_sum_support, Finset.sum_mul]
  refine (length_sum_le _ _).trans ?_
  rw [length, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => length_monomial_mul_le i _ q

/-- The length lies between the largest norm of a coefficient and the number of coefficients times
that norm. -/
theorem supNorm_le_length_le (p : A[X]) :
    p.supNorm ≤ length p ∧ length p ≤ (p.natDegree + 1) * p.supNorm := by
  have h := length_eq_sum_range p p.natDegree.lt_succ_self
  constructor
  · obtain ⟨i, hi⟩ := p.exists_eq_supNorm
    by_cases hp : i ∈ p.support
    · rw [hi]
      exact Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _) hp
    · rw [hi, Polynomial.notMem_support_iff.1 hp, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · rw [h]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => p.le_supNorm i).trans ?_
    simp

end Ring

/-- Over a normed ring only the zero polynomial has length zero. -/
theorem length_eq_zero_iff {A : Type*} [NormedRing A] (p : A[X]) : length p = 0 ↔ p = 0 := by
  rw [length, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _]
  simp only [norm_eq_zero, Polynomial.mem_support_iff]
  refine ⟨fun h => Polynomial.ext fun i => ?_, fun h i hi => absurd (by simp [h]) hi⟩
  by_contra hi
  exact hi (h i hi)

/-- The Mahler measure of a complex polynomial is at most its length. -/
theorem mahlerMeasure_le_length (p : ℂ[X]) : p.mahlerMeasure ≤ length p :=
  p.mahlerMeasure_le_sum_norm_coeff

/-- The integer polynomial `3 X ^ 2 - 2 X + 1` has length `6`: signs do not cancel, in contrast to
the value `2` of the polynomial at `1`. -/
theorem length_int_example : length (3 * X ^ 2 - 2 * X + 1 : ℤ[X]) = 6 := by
  have hd : (3 * X ^ 2 - 2 * X + 1 : ℤ[X]).natDegree < 3 := by
    have : (3 * X ^ 2 - 2 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega
  rw [length_eq_sum_range _ hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Int.norm_eq_abs]
  simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  norm_num

end PolynomialLengthSanity
end Published.Heights
