/-
Tests for the signed canonical basis.
-/
import Canon.Published3.QuantumGroup.SignedCanonicalBasis
import Canon.QuantumGroup.LusztigCanonicalBasis.Sanity

/-!
# Tests for the signed canonical basis

* It is the union of the canonical basis and its negative; it contains `1`, `-1` and the generators
  `θ_i`, and with an element its negative, but not `0`.
* The elements `(1 + q) 1`, which the bar involution does not fix, and `c 1` with
  `c = (1 - q)² / (1 + q)²`, which is not in the integral form, do not lie in it.
-/

namespace Published3.QuantumGroup.SignedCanonicalBasisSanity

open _root_.QuantumGroup _root_.QuantumGroup.LusztigAlgebraB LusztigCanonicalBasisSanity

open Classical RatFunc

variable {I : Type*} (C : CartanDatum I)

/-- The signed basis is the union of the canonical basis and its negative. -/
theorem signedCanonicalBasis_eq_union :
    signedCanonicalBasis C = canonicalBasis C ∪ {x | -x ∈ canonicalBasis C} :=
  signedBasis_eq_union C

/-- With an element the signed basis contains its negative. -/
theorem neg_mem_signedCanonicalBasis {x : LusztigAlgebraB C} (hx : x ∈ signedCanonicalBasis C) :
    -x ∈ signedCanonicalBasis C := by
  rw [signedCanonicalBasis_eq_union] at hx ⊢
  refine hx.symm.imp id fun h => ?_
  rwa [Set.mem_ofPred_eq, neg_neg]

/-- The generators lie in the signed basis. -/
theorem theta_mem_signedCanonicalBasis (i : I) : theta C i ∈ signedCanonicalBasis C :=
  theta_mem_signedBasis C i

/-- The negative of the unit lies in the signed basis. -/
theorem neg_one_mem_signedCanonicalBasis : (-1 : LusztigAlgebraB C) ∈ signedCanonicalBasis C :=
  neg_mem_signedCanonicalBasis C (one_mem_signedBasis C)

/-- The signed basis does not contain zero. -/
theorem zero_notMem_signedCanonicalBasis : (0 : LusztigAlgebraB C) ∉ signedCanonicalBasis C :=
  fun h => zero_not_mem_of_isAlmostOrthonormal C h.2.2.2 rfl

/-- A multiple `a 1` of the unit, where `a` is a power series in `q` with integer coefficients and
the constant term one, lies in the signed basis only for `a = 1`. -/
theorem eq_one_of_smul_one_mem {a : RatFunc ℚ} (ha : IsOnePlusExpansion a)
    (h : a • (1 : LusztigAlgebraB C) ∈ signedCanonicalBasis C) : a = 1 := by
  have hB := (LusztigAlgebraB.isCanonicalBasisUpToSign_canonicalBasis C).2.2.2
  have hf : form C (a • 1) 1 = a := by
    rw [map_smul, LinearMap.smul_apply, form_one_one, smul_eq_mul, mul_one]
  rw [signedCanonicalBasis_eq_union] at h
  rcases h with h | h
  · have h1 := coeff_zero_form_of_isAlmostOrthonormal C hB h
      (LusztigAlgebraB.one_mem_canonicalBasis C)
    rw [hf, ha.coeff_zero] at h1
    split_ifs at h1 with h2
    · rw [← hf, h2, form_one_one]
    · exact absurd h1 one_ne_zero
  · have h1 := coeff_zero_form_of_isAlmostOrthonormal C hB h
      (LusztigAlgebraB.one_mem_canonicalBasis C)
    rw [map_neg, LinearMap.neg_apply, hf, map_neg, HahnSeries.coeff_neg, ha.coeff_zero] at h1
    split_ifs at h1 <;> norm_num at h1

/-- The element `(1 + q) 1` does not lie in the signed basis. -/
theorem one_add_X_smul_notMem :
    (1 + RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ signedCanonicalBasis C := fun h =>
  RatFunc.X_ne_zero (K := ℚ)
    (add_left_cancel ((eq_one_of_smul_one_mem C isOnePlusExpansion_one_add_X h).trans
      (add_zero 1).symm))

/-- The element `(1 - q)² (1 + q)⁻² 1`, which is fixed by the bar involution, does not lie in the
signed basis. -/
theorem sq_div_sq_smul_notMem :
    ((1 - RatFunc.X) ^ 2 * ((1 + RatFunc.X) ^ 2)⁻¹ : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉
      signedCanonicalBasis C := by
  intro h
  have h1 := isOnePlusExpansion_one_sub_X_pow one_ne_zero
  have h2 := isOnePlusExpansion_one_add_X
  rw [pow_one] at h1
  have h3 := eq_one_of_smul_one_mem C (((sq (1 - RatFunc.X : RatFunc ℚ)) ▸ h1.mul h1).mul
    ((sq (1 + RatFunc.X : RatFunc ℚ)) ▸ h2.mul h2).inv) h
  rw [mul_inv_eq_one₀ (pow_ne_zero _ h2.ne_zero)] at h3
  have h4 : (4 : RatFunc ℚ) * RatFunc.X = 0 := by linear_combination -h3
  exact RatFunc.X_ne_zero ((mul_eq_zero.1 h4).resolve_left (by norm_num))

end Published3.QuantumGroup.SignedCanonicalBasisSanity
