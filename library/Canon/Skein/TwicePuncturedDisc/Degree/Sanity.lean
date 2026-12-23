/-
Tests for the left, right and double degree of a monomial in `x₁`, `x₂`, `y`.
-/
import Canon.Skein.TwicePuncturedDisc.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight

/-!
# Tests for the left, right and double degree

The tests compute the three degrees of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` of the polynomial
ring `MvPolynomial (Fin 3) R`, and of the three variables.  The degrees are additive, so that
they add up on products of monomials; they are the weights of the exponents for the weights
`(1, 0, 1)`, `(0, 1, 1)` and `(1, 1, 2)` of the variables `x₁`, `x₂`, `y`.  Exchanging `x₁` and
`x₂` exchanges the left and the right degree and keeps the double degree.  The double degree
is `a₁ + a₂ + 2 b`; it has the parity of `a₁ + a₂`, lies between the total degree and twice the
total degree, and is at most twice the larger of the left and the right degree.
-/

namespace Skein.TwicePuncturedDisc.DegreeSanity

open Finsupp MvPolynomial

/-! ### The degrees of `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` -/

/-- The exponents of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` are `a₁`, `a₂`, `b` at the indices
`0`, `1`, `2`. -/
theorem monomial_eq_iff (R : Type*) [CommSemiring R] [Nontrivial R] (m : Fin 3 →₀ ℕ)
    (a₁ b a₂ : ℕ) :
    monomial m (1 : R) = X 0 ^ a₁ * X 2 ^ b * X 1 ^ a₂ ↔ m 0 = a₁ ∧ m 1 = a₂ ∧ m 2 = b := by
  have h : (X 0 ^ a₁ * X 2 ^ b * X 1 ^ a₂ : MvPolynomial (Fin 3) R) =
      monomial (single 0 a₁ + single 2 b + single 1 a₂) 1 := by
    simp only [X_pow_eq_monomial, monomial_mul, mul_one]
  rw [h]
  constructor
  · intro hm
    have hm' := monomial_left_injective (one_ne_zero : (1 : R) ≠ 0) hm
    rw [hm']
    simp
  · rintro ⟨h0, h1, h2⟩
    have hm : m = single 0 a₁ + single 2 b + single 1 a₂ := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    rw [hm]

/-- The left degree of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` of `R[x₁, x₂, y]` is
`a₁ + b`. -/
theorem leftDegree_of_monomial_eq (R : Type*) [CommSemiring R] [Nontrivial R]
    {m : Fin 3 →₀ ℕ} {a₁ b a₂ : ℕ}
    (h : monomial m (1 : R) = X 0 ^ a₁ * X 2 ^ b * X 1 ^ a₂) : leftDegree m = a₁ + b := by
  obtain ⟨h0, -, h2⟩ := (monomial_eq_iff R m a₁ b a₂).mp h
  rw [leftDegree, h0, h2]

/-- The right degree of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` of `R[x₁, x₂, y]` is
`a₂ + b`. -/
theorem rightDegree_of_monomial_eq (R : Type*) [CommSemiring R] [Nontrivial R]
    {m : Fin 3 →₀ ℕ} {a₁ b a₂ : ℕ}
    (h : monomial m (1 : R) = X 0 ^ a₁ * X 2 ^ b * X 1 ^ a₂) : rightDegree m = a₂ + b := by
  obtain ⟨-, h1, h2⟩ := (monomial_eq_iff R m a₁ b a₂).mp h
  rw [rightDegree, h1, h2]

/-- The double degree of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` of `R[x₁, x₂, y]` is
`a₁ + a₂ + 2 b`. -/
theorem doubleDegree_of_monomial_eq (R : Type*) [CommSemiring R] [Nontrivial R]
    {m : Fin 3 →₀ ℕ} {a₁ b a₂ : ℕ}
    (h : monomial m (1 : R) = X 0 ^ a₁ * X 2 ^ b * X 1 ^ a₂) :
    doubleDegree m = a₁ + a₂ + 2 * b := by
  rw [doubleDegree, leftDegree_of_monomial_eq R h, rightDegree_of_monomial_eq R h]
  ring

/-- The left degrees of `x₁`, `x₂`, `y` are `1`, `0`, `1`. -/
theorem leftDegree_single :
    leftDegree (single 0 1) = 1 ∧ leftDegree (single 1 1) = 0 ∧ leftDegree (single 2 1) = 1 := by
  simp [leftDegree]

/-- The right degrees of `x₁`, `x₂`, `y` are `0`, `1`, `1`. -/
theorem rightDegree_single :
    rightDegree (single 0 1) = 0 ∧ rightDegree (single 1 1) = 1 ∧
      rightDegree (single 2 1) = 1 := by
  simp [rightDegree]

/-- The double degrees of `x₁`, `x₂`, `y` are `1`, `1`, `2`. -/
theorem doubleDegree_single :
    doubleDegree (single 0 1) = 1 ∧ doubleDegree (single 1 1) = 1 ∧
      doubleDegree (single 2 1) = 2 := by
  simp [doubleDegree, leftDegree, rightDegree]

/-- The three degrees of `x₁ ^ 3 * y ^ 2 * x₂` are `5`, `3` and `8`. -/
theorem degrees_example :
    leftDegree (single 0 3 + single 2 2 + single 1 1) = 5 ∧
      rightDegree (single 0 3 + single 2 2 + single 1 1) = 3 ∧
        doubleDegree (single 0 3 + single 2 2 + single 1 1) = 8 := by
  simp [doubleDegree, leftDegree, rightDegree]

/-! ### Products of monomials -/

/-- The left degree of a product of monomials is the sum of their left degrees. -/
theorem leftDegree_add (m m' : Fin 3 →₀ ℕ) :
    leftDegree (m + m') = leftDegree m + leftDegree m' := by
  simp only [leftDegree, add_apply]
  ring

/-- The right degree of a product of monomials is the sum of their right degrees. -/
theorem rightDegree_add (m m' : Fin 3 →₀ ℕ) :
    rightDegree (m + m') = rightDegree m + rightDegree m' := by
  simp only [rightDegree, add_apply]
  ring

/-- The double degree of a product of monomials is the sum of their double degrees. -/
theorem doubleDegree_add (m m' : Fin 3 →₀ ℕ) :
    doubleDegree (m + m') = doubleDegree m + doubleDegree m' := by
  simp only [doubleDegree, leftDegree_add, rightDegree_add]
  ring

/-- The monomial `1` has the three degrees `0`. -/
theorem degrees_zero :
    leftDegree 0 = 0 ∧ rightDegree 0 = 0 ∧ doubleDegree 0 = 0 := by
  simp [doubleDegree, leftDegree, rightDegree]

/-! ### Weights -/

/-- The left degree is the weight of the exponents for the weights `1`, `0`, `1` of the
variables `x₁`, `x₂`, `y`. -/
theorem leftDegree_eq_weight (m : Fin 3 →₀ ℕ) :
    leftDegree m = Finsupp.weight (![1, 0, 1] : Fin 3 → ℕ) m := by
  rw [Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_three, leftDegree]

/-- The right degree is the weight of the exponents for the weights `0`, `1`, `1` of the
variables `x₁`, `x₂`, `y`. -/
theorem rightDegree_eq_weight (m : Fin 3 →₀ ℕ) :
    rightDegree m = Finsupp.weight (![0, 1, 1] : Fin 3 → ℕ) m := by
  rw [Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_three, rightDegree]

/-- The double degree is the weight of the exponents for the weights `1`, `1`, `2` of the
variables `x₁`, `x₂`, `y`. -/
theorem doubleDegree_eq_weight (m : Fin 3 →₀ ℕ) :
    doubleDegree m = Finsupp.weight (![1, 1, 2] : Fin 3 → ℕ) m := by
  rw [Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_three, doubleDegree, leftDegree, rightDegree]
  ring

/-! ### Exchanging `x₁` and `x₂` -/

/-- Exchanging the variables `x₁` and `x₂` turns the right degree into the left degree. -/
theorem leftDegree_mapDomain_swap (m : Fin 3 →₀ ℕ) :
    leftDegree (m.mapDomain (Equiv.swap 0 1)) = rightDegree m := by
  have h0 : m.mapDomain (Equiv.swap (0 : Fin 3) 1) 0 = m 1 := by
    have := mapDomain_apply (Equiv.swap (0 : Fin 3) 1).injective m 1
    rwa [Equiv.swap_apply_right] at this
  have h2 : m.mapDomain (Equiv.swap (0 : Fin 3) 1) 2 = m 2 := by
    have := mapDomain_apply (Equiv.swap (0 : Fin 3) 1).injective m 2
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at this
  rw [leftDegree, rightDegree, h0, h2]

/-- Exchanging the variables `x₁` and `x₂` turns the left degree into the right degree. -/
theorem rightDegree_mapDomain_swap (m : Fin 3 →₀ ℕ) :
    rightDegree (m.mapDomain (Equiv.swap 0 1)) = leftDegree m := by
  have h1 : m.mapDomain (Equiv.swap (0 : Fin 3) 1) 1 = m 0 := by
    have := mapDomain_apply (Equiv.swap (0 : Fin 3) 1).injective m 0
    rwa [Equiv.swap_apply_left] at this
  have h2 : m.mapDomain (Equiv.swap (0 : Fin 3) 1) 2 = m 2 := by
    have := mapDomain_apply (Equiv.swap (0 : Fin 3) 1).injective m 2
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at this
  rw [leftDegree, rightDegree, h1, h2]

/-- Exchanging the variables `x₁` and `x₂` keeps the double degree. -/
theorem doubleDegree_mapDomain_swap (m : Fin 3 →₀ ℕ) :
    doubleDegree (m.mapDomain (Equiv.swap 0 1)) = doubleDegree m := by
  rw [doubleDegree, leftDegree_mapDomain_swap, rightDegree_mapDomain_swap, doubleDegree,
    add_comm]

/-- The left and the right degree are different functions: they differ on `x₁`. -/
theorem leftDegree_ne_rightDegree : leftDegree ≠ rightDegree := by
  intro h
  have h1 := congrFun h (single 0 1)
  simp [leftDegree, rightDegree] at h1

/-! ### The double degree -/

/-- The double degree of `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` is `a₁ + a₂ + 2 b`. -/
theorem doubleDegree_eq (m : Fin 3 →₀ ℕ) : doubleDegree m = m 0 + m 1 + 2 * m 2 := by
  rw [doubleDegree, leftDegree, rightDegree]
  ring

/-- The double degree has the parity of `a₁ + a₂`. -/
theorem even_doubleDegree_iff (m : Fin 3 →₀ ℕ) : Even (doubleDegree m) ↔ Even (m 0 + m 1) := by
  rw [doubleDegree_eq, Nat.even_add, Nat.even_add]
  simp

/-- The left and the right degree are at most the double degree, which is at most twice the
larger of the two. -/
theorem degree_le_doubleDegree (m : Fin 3 →₀ ℕ) :
    leftDegree m ≤ doubleDegree m ∧ rightDegree m ≤ doubleDegree m ∧
      doubleDegree m ≤ 2 * max (leftDegree m) (rightDegree m) := by
  refine ⟨Nat.le_add_right _ _, Nat.le_add_left _ _, ?_⟩
  rw [doubleDegree, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- The double degree lies between the total degree `a₁ + a₂ + b` and twice the total degree, and
it is the total degree exactly for the monomials without `y`. -/
theorem degree_le_doubleDegree_le (m : Fin 3 →₀ ℕ) :
    m 0 + m 1 + m 2 ≤ doubleDegree m ∧ doubleDegree m ≤ 2 * (m 0 + m 1 + m 2) ∧
      (doubleDegree m = m 0 + m 1 + m 2 ↔ m 2 = 0) := by
  rw [doubleDegree_eq]
  refine ⟨by omega, by omega, by omega⟩

end Skein.TwicePuncturedDisc.DegreeSanity
