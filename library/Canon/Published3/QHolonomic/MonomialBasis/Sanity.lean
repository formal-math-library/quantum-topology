/-
Tests for the monomial basis of the q-Weyl algebra.
-/
import Canon.Published3.QHolonomic.MonomialBasis

/-!
# Tests for the monomial basis of the `q`-Weyl algebra

* The basis vectors are the monomials; the unit and the generators are among them.
* The coordinates of products that are not in the normal order, in general and with numbers.
* The multiplication table of the basis.
* Coordinates are read off from the action on discrete functions.
-/

namespace Published3

namespace MonomialBasisSanity

open QHolonomic QHolonomic.QWeylAlgebra QWeyl

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [Fintype ι]

/-- The vectors of the basis are the monomials. -/
theorem monomialBasis_apply (a b : ι → ℕ) : monomialBasis q ι (a, b) = monomial q a b :=
  Module.Basis.mk_apply _ _ _

/-- The unit and the generators are vectors of the basis. -/
theorem monomialBasis_generators [DecidableEq ι] (i : ι) :
    monomialBasis q ι (0, 0) = 1 ∧ monomialBasis q ι (Pi.single i 1, 0) = Q q i ∧
      monomialBasis q ι (0, Pi.single i 1) = E q i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [monomialBasis_apply, monomial, powQ_zero, powE_zero, one_mul]
  · rw [monomialBasis_apply, monomial, powQ_single, powE_zero, pow_one, mul_one]
  · rw [monomialBasis_apply, monomial, powE_single, powQ_zero, pow_one, one_mul]

/-- The product `E i * Q i` is not in the normal order; its only coordinate that can be different
from zero is the coordinate `q` at `Q i * E i`. -/
theorem repr_E_mul_Q [DecidableEq ι] (i : ι) : (monomialBasis q ι).repr (E q i * Q q i) =
    Finsupp.single (Pi.single i 1, Pi.single i 1) q := by
  have h : E q i * Q q i = q • monomialBasis q ι (Pi.single i 1, Pi.single i 1) := by
    rw [monomialBasis_apply, monomial, powQ_single, powE_single, pow_one, pow_one, E_mul_Q]
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- In one variable, over the integers with `q = 2`: the coordinate of `E ^ 2 * Q ^ 3` at the index
`(3, 2)`, that is at `Q ^ 3 * E ^ 2`, is `2 ^ 6`, and its coordinate at `(2, 3)` is `0`. -/
theorem repr_two : (monomialBasis (2 : ℤ) Unit).repr (E 2 () ^ 2 * Q 2 () ^ 3) (3, 2) = 64 ∧
    (monomialBasis (2 : ℤ) Unit).repr (E 2 () ^ 2 * Q 2 () ^ 3) (2, 3) = 0 := by
  have h : Q (2 : ℤ) () ^ 3 * E 2 () ^ 2 = monomialBasis 2 Unit (3, 2) := by
    rw [monomialBasis_apply, monomial, ← powQ_single, ← powE_single]
    rfl
  have h2 : ((3, 2) : (Unit → ℕ) × (Unit → ℕ)) ≠ (2, 3) := by decide
  rw [E_pow_mul_Q_pow, h, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_eq_of_ne' h2]

/-- The multiplication table: moving `E ^ b` to the right of `Q ^ c` costs the factor
`q ^ (b₁ c₁ + ⋯ + bᵣ cᵣ)`. -/
theorem monomialBasis_mul (a b c d : ι → ℕ) :
    monomialBasis q ι (a, b) * monomialBasis q ι (c, d) =
      q ^ (∑ i, b i * c i) • monomialBasis q ι (a + c, b + d) := by
  classical
  have hE (i : ι) (k : ℕ) : E q i ^ k * powQ q c = q ^ (k * c i) • (powQ q c * E q i ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, E_mul_powQ, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
        smul_smul, mul_assoc, ← pow_add, Nat.succ_mul, add_comm]
  have h (s : Finset ι) : powE q (∑ i ∈ s, Pi.single i (b i)) * powQ q c =
      q ^ (∑ i ∈ s, b i * c i) • (powQ q c * powE q (∑ i ∈ s, Pi.single i (b i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, powE_add, powE_single, mul_assoc, ih,
        mul_smul_comm, ← mul_assoc, hE, smul_mul_assoc, smul_smul, mul_assoc, ← pow_add,
        add_comm (b i * c i)]
  have h1 := h Finset.univ
  rw [Finset.univ_sum_single] at h1
  rw [monomialBasis_apply, monomialBasis_apply, monomialBasis_apply, monomial, monomial, monomial,
    mul_assoc, ← mul_assoc (powE q b), h1, smul_mul_assoc, mul_smul_comm, powQ_add, powE_add]
  simp only [mul_assoc]

/-- The coordinates of an operator determine its action on discrete functions: it sends `f` to
`n ↦ ∑ c (a, b) q ^ (a₁ n₁ + ⋯ + aᵣ nᵣ) f (n + b)`. -/
theorem toEnd_eq_sum_repr [DecidableEq ι] (P : QHolonomic.QWeylAlgebra R q ι) (f : (ι → ℕ) → R)
    (n : ι → ℕ) : toEnd R q P f n = ((monomialBasis q ι).repr P).sum fun p c =>
      c * q ^ (∑ i, p.1 i * n i) * f (n + p.2) := by
  conv_lhs => rw [← (monomialBasis q ι).linearCombination_repr P]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, monomialBasis_apply, toEnd_monomial_apply,
    smul_eq_mul, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

end MonomialBasisSanity

end Published3
