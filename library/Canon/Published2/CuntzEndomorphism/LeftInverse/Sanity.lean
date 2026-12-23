import Canon.Published2.CuntzEndomorphism
import Canon.Published2.CuntzEndomorphism.LeftInverse

/-!
# Tests for the standard left inverse of the canonical endomorphism
-/

namespace Published2.CuntzLeftInverseTests

open CuntzEndomorphism

variable {ι A : Type*} [Fintype ι] [Semiring A] [StarRing A] [Algebra ℂ A] {v : ι → A}
  (hv : IsCuntzFamily v)

theorem leftInverse_apply (v : ι → A) (x : A) :
    leftInverse v x = (Fintype.card ι : ℂ)⁻¹ • ∑ i, star (v i) * x * v i := by
  simp [leftInverse]

/-- The map is a left inverse of the canonical endomorphism. -/
theorem leftInverse_endomorphism [Nonempty ι] (x : A) :
    leftInverse v (hv.endomorphism ℂ x) = x := by
  have h (i : ι) : star (v i) * hv.endomorphism ℂ x * v i = x := by
    rw [mul_assoc]
    change star (v i) * ((∑ i, v i * x * star (v i)) * v i) = x
    rw [hv.sum_conj_mul_apply, ← mul_assoc, hv.star_mul_self, one_mul]
  simp [leftInverse_apply, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- The map is a map of bimodules over the range of the canonical endomorphism. -/
theorem leftInverse_mul_mul (a x b : A) :
    leftInverse v (hv.endomorphism ℂ a * x * hv.endomorphism ℂ b) = a * leftInverse v x * b := by
  have h (i : ι) : star (v i) * (hv.endomorphism ℂ a * x * hv.endomorphism ℂ b) * v i =
      a * (star (v i) * x * v i) * b := by
    rw [mul_assoc, mul_assoc (_ * x), mul_assoc (hv.endomorphism ℂ a)]
    change star (v i) * ((∑ i, v i * a * star (v i)) * (x * ((∑ i, v i * b * star (v i)) * v i))) = _
    rw [hv.sum_conj_mul_apply, ← mul_assoc, hv.star_mul_sum_conj]
    simp only [mul_assoc]
  simp only [leftInverse_apply, h, ← Finset.mul_sum, ← Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

include hv in
/-- The value at the matrix unit `v i * star (v j)` is its normalised trace. -/
theorem leftInverse_mul_star [DecidableEq ι] (i j : ι) :
    leftInverse v (v i * star (v j)) = if i = j then (Fintype.card ι : ℂ)⁻¹ • (1 : A) else 0 := by
  have h (k : ι) : star (v k) * (v i * star (v j)) * v k =
      if k = i then if i = j then 1 else 0 else 0 := by
    rw [← mul_assoc, mul_assoc, hv.star_mul_eq_ite, hv.star_mul_eq_ite]
    split_ifs <;> simp_all
  simp [leftInverse_apply, h]

end Published2.CuntzLeftInverseTests
