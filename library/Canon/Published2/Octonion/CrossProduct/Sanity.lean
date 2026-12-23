/-
Tests for the cross product of the imaginary octonions.
-/
import Canon.Published2.Octonion.CrossProduct
import Mathlib.Algebra.Quaternion

/-!
# Tests for the cross product of the imaginary octonions

The seven coordinates of a cross product; the comparison with the product of the octonions, the
pairs of quaternions; the axioms of a vector cross product; the Jacobi identity fails.
-/

namespace Published2.Octonion.CrossProductSanity

open Matrix

variable {K : Type*} [Field K]

/-- Value. The seven coordinates of the cross product. -/
theorem cross_eq (u v : Fin 7 → K) : cross K u v =
    ![u 1 * v 2 - u 2 * v 1 + (u 3 * v 4 - u 4 * v 3) + (u 6 * v 5 - u 5 * v 6),
      u 2 * v 0 - u 0 * v 2 + (u 3 * v 5 - u 5 * v 3) + (u 4 * v 6 - u 6 * v 4),
      u 0 * v 1 - u 1 * v 0 + (u 3 * v 6 - u 6 * v 3) + (u 5 * v 4 - u 4 * v 5),
      u 4 * v 0 - u 0 * v 4 + (u 5 * v 1 - u 1 * v 5) + (u 6 * v 2 - u 2 * v 6),
      u 0 * v 3 - u 3 * v 0 + (u 6 * v 1 - u 1 * v 6) + (u 2 * v 5 - u 5 * v 2),
      u 1 * v 3 - u 3 * v 1 + (u 0 * v 6 - u 6 * v 0) + (u 4 * v 2 - u 2 * v 4),
      u 1 * v 4 - u 4 * v 1 + (u 5 * v 0 - u 0 * v 5) + (u 2 * v 3 - u 3 * v 2)] :=
  octCross_eq u v

/-- Value. The first two imaginary units have the third one as their cross product. -/
theorem cross_single : cross K (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  rw [cross_eq]
  ext a
  fin_cases a <;> simp

/-- The product of the octonions, which are the pairs of quaternions:
`(a, b)(c, d) = (ac - d̄b, bc̄ + da)`. -/
def octMul (p q : Quaternion K × Quaternion K) : Quaternion K × Quaternion K :=
  (p.1 * q.1 - star q.2 * p.2, p.2 * star q.1 + q.2 * p.1)

/-- The seven imaginary coordinates of an octonion. -/
def im (p : Quaternion K × Quaternion K) : Fin 7 → K :=
  ![p.1.imI, p.1.imJ, p.1.imK, p.2.re, p.2.imI, p.2.imJ, p.2.imK]

/-- Property. The real part of the product of two octonions `a + u` and `b + v`, with imaginary
parts `u` and `v`, is `ab - ⟨u, v⟩`. -/
theorem re_octMul (p q : Quaternion K × Quaternion K) :
    (octMul p q).1.re = p.1.re * q.1.re - im p ⬝ᵥ im q := by
  simp [octMul, im, dotProduct, Fin.sum_univ_seven, Quaternion.re_mul]
  ring

/-- Property. The imaginary part of the product of two octonions `a + u` and `b + v`, with imaginary
parts `u` and `v`, is `av + bu + u × v`. For two imaginary octonions it is the cross product. -/
theorem im_octMul (p q : Quaternion K × Quaternion K) :
    im (octMul p q) = p.1.re • im q + q.1.re • im p + cross K (im p) (im q) := by
  rw [cross_eq]
  ext a
  fin_cases a <;> simp [octMul, im, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

/-- Property. The cross product is orthogonal to its first factor. -/
theorem dotProduct_cross (u v : Fin 7 → K) : u ⬝ᵥ cross K u v = 0 := by
  rw [cross_eq]
  simp [dotProduct, Fin.sum_univ_seven]
  ring

/-- Property. The cross product is alternating. -/
theorem cross_self (u : Fin 7 → K) : cross K u u = 0 := by
  rw [cross_eq]
  ext a
  fin_cases a <;> simp <;> ring

/-- Property. The square length of a cross product is the Gram determinant of its factors. -/
theorem cross_dotProduct_cross (u v : Fin 7 → K) :
    cross K u v ⬝ᵥ cross K u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross_eq]
  simp [dotProduct, Fin.sum_univ_seven]
  ring

/-- Property. The double cross product is `u × (u × v) = ⟨u, v⟩u - ⟨u, u⟩v`. -/
theorem cross_cross (u v : Fin 7 → K) :
    cross K u (cross K u v) = (u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v := by
  rw [cross_eq, cross_eq]
  ext a
  fin_cases a <;> simp [dotProduct, Fin.sum_univ_seven] <;> ring

/-- Non-example. The cross product of the imaginary octonions is not a Lie bracket: the Jacobi
identity fails for the units `e₁`, `e₂` and `e₄`. -/
theorem not_jacobi : cross ℚ (Pi.single 0 1) (cross ℚ (Pi.single 1 1) (Pi.single 3 1)) +
    cross ℚ (Pi.single 1 1) (cross ℚ (Pi.single 3 1) (Pi.single 0 1)) +
    cross ℚ (Pi.single 3 1) (cross ℚ (Pi.single 0 1) (Pi.single 1 1)) ≠ 0 := by
  intro h
  have h6 := congrFun h 6
  simp [cross_eq] at h6
  norm_num at h6

/-- Property. The matrix of `u` maps each `x` to `u × x`. -/
theorem crossMatrix_mulVec (u x : Fin 7 → K) : crossMatrix u *ᵥ x = cross K u x :=
  LinearMap.toMatrix'_mulVec _ _

/-- Property. The matrix of `u` is skew-symmetric. -/
theorem crossMatrix_transpose (u : Fin 7 → K) : (crossMatrix u)ᵀ = -crossMatrix u := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply, crossMatrix, LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_apply, cross_eq, cross_eq]
  fin_cases a <;> fin_cases b <;> simp

end Published2.Octonion.CrossProductSanity
