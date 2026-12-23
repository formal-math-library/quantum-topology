/-
Tests for the isomorphism between the two normalisations of the Hecke algebra.
-/
import Canon.Published.Hecke.Normalisation
import Mathlib

/-!
# Tests for the two normalisations of the Hecke algebra

* The isomorphism divides a product of `r` generators by `v ^ r`, and its inverse multiplies the
  generators by `v`.
* It carries the factors of one quadratic relation to multiples of those of the other, so that the
  one-dimensional representations with values `v ^ 2` and `-1` correspond to those with values `v`
  and `-v⁻¹`.
* Over the rationals, for `v = 2`, the generator goes to one half of the generator.
-/

namespace Published.Hecke

namespace NormalisationSanity

open HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- Value. The generator `H i` goes to `v⁻¹ T i`. -/
theorem normalisationEquiv_T (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    normalisationEquiv v n (T _ _ i) = (↑v⁻¹ : R) • T _ _ i := lift_T ..

/-- Value. The inverse sends the generator `T i` to `v H i`. -/
theorem normalisationEquiv_symm_T (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (normalisationEquiv v n).symm (T _ _ i) = (v : R) • T _ _ i := lift_T ..

/-- Property. A product of `r` generators is divided by `v ^ r`. -/
theorem normalisationEquiv_prod (v : Rˣ) (n : ℕ) (l : List (Fin (n - 1))) :
    normalisationEquiv v n (l.map (T _ _)).prod =
      (↑v⁻¹ : R) ^ l.length • (l.map (T _ _)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, normalisationEquiv_T, List.map_cons,
      List.prod_cons, smul_mul_smul_comm, List.length_cons, pow_succ' _ l.length]

/-- Property. The factor `H i - v` goes to `v⁻¹ (T i - v ^ 2)`. -/
theorem normalisationEquiv_sub (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    normalisationEquiv v n (T _ _ i - algebraMap R _ v) =
      (↑v⁻¹ : R) • (T _ _ i - algebraMap R _ ((v : R) ^ 2)) := by
  have h : (v : R) = ↑v⁻¹ * (v : R) ^ 2 := by rw [pow_two, ← mul_assoc, v.inv_mul, one_mul]
  rw [map_sub, normalisationEquiv_T, AlgEquiv.commutes, smul_sub,
    Algebra.algebraMap_eq_smul_one ((v : R) ^ 2), smul_smul, ← h, Algebra.algebraMap_eq_smul_one]

/-- Property. The factor `H i + v⁻¹` goes to `v⁻¹ (T i + 1)`. -/
theorem normalisationEquiv_add (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    normalisationEquiv v n (T _ _ i + algebraMap R _ ↑v⁻¹) = (↑v⁻¹ : R) • (T _ _ i + 1) := by
  rw [map_add, normalisationEquiv_T, AlgEquiv.commutes, smul_add, Algebra.algebraMap_eq_smul_one]

/-- Property. In the first algebra the quadratic relation is `(H i - v) (H i + v⁻¹) = 0`. -/
theorem quadratic_first (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (T ((v : R) - ↑v⁻¹) 1 i - algebraMap R (HeckeAlgebraB R _ _ n) v) *
      (T _ _ i + algebraMap R _ ↑v⁻¹) = 0 := by
  simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, T_mul_self, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  match_scalars
  · ring
  · linear_combination -v.inv_mul

/-- Property. In the second algebra the quadratic relation is `(T i - v ^ 2) (T i + 1) = 0`. -/
theorem quadratic_second (v : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (T ((v : R) ^ 2 - 1) ((v : R) ^ 2) i - algebraMap R (HeckeAlgebraB R _ _ n) ((v : R) ^ 2)) *
      (T _ _ i + 1) = 0 := by
  simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, T_mul_self, smul_mul_assoc,
    one_mul, mul_one]
  module

/-- Property. A character of the second algebra with the value `v ^ 2` on a generator gives a
character of the first algebra with the value `v` on it, and the value `-1` gives `-v⁻¹`. -/
theorem character_comp_normalisationEquiv (v : Rˣ) (n : ℕ) (i : Fin (n - 1))
    (χ : HeckeAlgebraB R ((v : R) ^ 2 - 1) ((v : R) ^ 2) n →ₐ[R] R) :
    (χ (T _ _ i) = (v : R) ^ 2 → χ (normalisationEquiv v n (T _ _ i)) = v) ∧
      (χ (T _ _ i) = -1 → χ (normalisationEquiv v n (T _ _ i)) = -↑v⁻¹) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [normalisationEquiv_T, map_smul, h, smul_eq_mul, pow_two, ← mul_assoc, v.inv_mul, one_mul]
  · rw [normalisationEquiv_T, map_smul, h, smul_eq_mul, mul_neg, mul_one]

/-- Value. Over the rationals, on three strands and for `v = 2`, the first generator goes to one
half of the first generator. -/
theorem normalisationEquiv_two :
    normalisationEquiv (Units.mk0 (2 : ℚ) two_ne_zero) 3 (T _ _ 0) = (2 : ℚ)⁻¹ • T _ _ 0 :=
  normalisationEquiv_T _ _ _

end NormalisationSanity

end Published.Hecke
