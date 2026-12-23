/-
Tests for the divisor class group.
-/
import Canon.Lemmas.Links3.FunctionField.LineDivisor
import Canon.Published3.FunctionField.ClassGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the divisor class group

On the line a divisor is principal if and only if its degree is zero, so the class group is the
group of integers.
-/

namespace Published3.FunctionField.ClassGroupSanity

open AlgebraicSet

/-- Two divisors are in the same class if and only if they differ by the divisor of a function. -/
theorem mk_eq_mk_iff {k K : Type*} [Field k] [Field K] [Algebra k K] (D E : Place k K →₀ ℤ) :
    (D : DivisorClass k K) = E ↔ ∃ f : K, f ≠ 0 ∧ E = D + principalDivisor f := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, by rw [h, add_neg_cancel_left]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, (neg_add_cancel_left _ _).symm⟩

/-- A divisor on the line over any field is principal if and only if its degree is zero. -/
theorem mem_principalDivisors_line_iff {k : Type*} [Field k] (D : Place k (RatFunc k) →₀ ℤ) :
    D ∈ principalDivisors k (RatFunc k) ↔ degree D = 0 := by
  constructor
  · rintro ⟨f, -, rfl⟩
    exact degree_principalDivisor_ratFunc f
  · exact exists_principalDivisor_eq

/-- The points `0` and `1` of the complex line are linearly equivalent. -/
theorem single_sub_single_mem :
    Finsupp.single (placeAt 0) 1 - Finsupp.single (placeAt 1) 1 ∈
      principalDivisors ℂ (RatFunc ℂ) := by
  rw [mem_principalDivisors_line_iff, sub_eq_add_neg, ← Finsupp.single_neg, degree_add,
    degree_single, degree_single, placeDegree_placeAt, placeDegree_placeAt]
  norm_num

/-- A point of the complex line is not a principal divisor. -/
theorem single_notMem :
    Finsupp.single (placeAt 0) 1 ∉ principalDivisors ℂ (RatFunc ℂ) := by
  rw [mem_principalDivisors_line_iff, degree_single, placeDegree_placeAt]
  norm_num

/-- **The class group of the complex line** is the group of integers. -/
theorem nonempty_divisorClass_line : Nonempty (DivisorClass ℂ (RatFunc ℂ) ≃+ ℤ) := by
  let φ : (Place ℂ (RatFunc ℂ) →₀ ℤ) →+ ℤ := AddMonoidHom.mk' degree degree_add
  have hφ : Function.Surjective φ := fun n =>
    ⟨Finsupp.single (placeAt 0) n, by
      simp [φ, degree_single, placeDegree_placeAt]⟩
  have h : principalDivisors ℂ (RatFunc ℂ) = φ.ker := by
    ext D
    exact mem_principalDivisors_line_iff D
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)⟩

/-- There are infinitely many classes of divisors on the complex line. -/
theorem infinite_divisorClass_line : Infinite (DivisorClass ℂ (RatFunc ℂ)) :=
  nonempty_divisorClass_line.some.toEquiv.infinite_iff.2 inferInstance

end Published3.FunctionField.ClassGroupSanity
