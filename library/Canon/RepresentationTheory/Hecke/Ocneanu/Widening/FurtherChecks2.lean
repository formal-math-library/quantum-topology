import Canon.RepresentationTheory.Hecke.Ocneanu


namespace CoxeterSystem

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem smul_heckeGenerator_sq (i : B) :
    ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) ^ 2 =
      (T (-2) - 1 : ℤ[T;T⁻¹]) • ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) +
        (T (-2) : ℤ[T;T⁻¹]) • (1 : cs.heckeAlgebra) := by
  have key : cs.heckeGenerator i *
      (cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1))) = 1 :=
    (cs.heckeUnit i).mul_inv
  have hsq : cs.heckeGenerator i * cs.heckeGenerator i =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.heckeGenerator i := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def] at key
    rw [← key, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  have h1 : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  have h2 : (T (-2) * (T (-1) - T 1) : ℤ[T;T⁻¹]) = (T (-2) - 1) * T (-1) := by
    rw [mul_sub, sub_mul, ← T_add, ← T_add, one_mul]; norm_num
  rw [sq, smul_mul_smul_comm, hsq, h1, smul_add, smul_smul, h2, ← smul_smul, add_comm]

end CoxeterSystem
