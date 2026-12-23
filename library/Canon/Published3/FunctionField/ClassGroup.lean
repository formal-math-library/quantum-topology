/-
Principal divisors and the divisor class group of a function field.
-/
import Canon.Published3.FunctionField.Divisor
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The divisor class group of a function field

Two divisors are linearly equivalent if their difference is the divisor of a function.

## Main definitions

* `Published3.FunctionField.principalDivisors k K`: the group of principal divisors.
* `Published3.FunctionField.DivisorClass k K`: the divisor class group.
-/

namespace Published3.FunctionField

open AlgebraicSet

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The subgroup of **principal divisors** in the group of divisors of a function field `K` over
`k`: the divisors `(f)` of the functions `f ≠ 0`. They form a subgroup since `(f g) = (f) + (g)`.

Original citation: Stichtenoth, Algebraic Function Fields and Codes.
See more: standard notion (Clark, Algebraic Curves: An Algebraic Approach, Section 2.1 (Exercise 2.4 and
after); Looijenga, Riemann Surfaces, Definition 4.2; Stein, Algebraic Number Theory, a Computational
Approach)
Convention: defined for every field extension; an element with infinitely many zeros and poles, which a function field of one variable does not have, counts as one with the divisor 0. -/
noncomputable def principalDivisors : AddSubgroup (Place k K →₀ ℤ) where
  carrier := {D | ∃ f : K, f ≠ 0 ∧ principalDivisor f = D}
  zero_mem' := ⟨1, one_ne_zero, by ext x; simp [principalDivisor, Finsupp.ofSupportFinite]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    by_cases hf' : (Function.support fun x : Place k K => x.ord f).Finite
    · by_cases hg' : (Function.support fun x : Place k K => x.ord g).Finite
      · refine ⟨f * g, mul_ne_zero hf hg, ?_⟩
        have h (x : Place k K) : x.ord (f * g) = x.ord f + x.ord g := x.ord_mul hf hg
        have hfg : (Function.support fun x : Place k K => x.ord (f * g)).Finite := by
          simp only [h]
          exact (hf'.union hg').subset (Function.support_add _ _)
        ext x
        rw [principalDivisor, dif_pos hfg, principalDivisor, dif_pos hf', principalDivisor,
          dif_pos hg']
        exact h x
      · exact ⟨f, hf, by rw [principalDivisor.eq_def g, dif_neg hg', add_zero]⟩
    · exact ⟨g, hg, by rw [principalDivisor.eq_def f, dif_neg hf', zero_add]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases hf' : (Function.support fun x : Place k K => x.ord f).Finite
    · refine ⟨f⁻¹, inv_ne_zero hf, ?_⟩
      have h : (Function.support fun x : Place k K => x.ord f⁻¹).Finite := by
        simpa only [Place.ord_inv, Function.support_fun_neg] using hf'
      ext x
      rw [principalDivisor, dif_pos h, principalDivisor, dif_pos hf']
      exact x.ord_inv f
    · exact ⟨f, hf, by rw [principalDivisor, dif_neg hf', neg_zero]⟩

/-- The **divisor class group** of a function field `K` over `k`: the divisors modulo the principal
divisors.

Original citation: Stichtenoth, Algebraic Function Fields and Codes.
See more: standard notion (Clark, Algebraic Curves: An Algebraic Approach, Section 2.1 (Exercise 2.4 and
after); Looijenga, Riemann Surfaces, Definition 4.2; Stein, Algebraic Number Theory, a Computational
Approach) -/
abbrev DivisorClass : Type _ := (Place k K →₀ ℤ) ⧸ principalDivisors k K

end Published3.FunctionField
