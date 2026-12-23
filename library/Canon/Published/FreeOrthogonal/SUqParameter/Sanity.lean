import Canon.Published.FreeOrthogonal.SUqParameter
import Canon.QuantumGroup.FreeOrthogonal.Sanity

/-!
# Tests for the parameter of `SU_q(2)`

* The free orthogonal quantum group of the matrix is `SU_q(2)`, the constant of the matrix is
  `-q⁻¹`, and its deformation parameter is `q` for `|q| ≤ 1` and `q⁻¹` for `|q| ≥ 1`.
* The determinant and the inverse, and the value at `q = 1`, for which `O⁺(F)` is the group `SU(2)`:
  a unitary matrix of size two satisfies `u F = F ū` exactly when its determinant is `1`.
-/

namespace Published.FreeOrthogonal.SUqParameterTest

open CompactMatrixQuantumGroup

variable {q : ℝ} (hq : q ≠ 0)

/-- The free orthogonal quantum group of the matrix is `SU_q(2)`: the algebras are isomorphic by
their fundamental matrices. -/
theorem exists_starAlgEquiv_SUq :
    ∃ e : (freeOrthogonal (suqParameter q hq)).carrier ≃⋆ₐ[ℂ] (SUq q hq).carrier,
      ∀ i j, e ((freeOrthogonal (suqParameter q hq)).fund i j) = (SUq q hq).fund i j :=
  FreeOrthogonalSanity.exists_starAlgEquiv_SUq q hq _ rfl

/-- It satisfies `F F̄ = -q⁻¹`. -/
theorem isAdmissibleParameter : Matrix.IsAdmissibleParameter (suqParameter q hq) (-q⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suqParameter, Matrix.mul_apply, Complex.conj_ofReal]

/-- The trace of `F* F` is `1 + q⁻²`. -/
theorem trace_conjTranspose_mul :
    ((suqParameter q hq).1.conjTranspose * (suqParameter q hq).1).trace = 1 + (q : ℂ)⁻¹ ^ 2 := by
  simp [suqParameter, Matrix.trace, Matrix.mul_apply, Complex.conj_ofReal]
  ring

/-- For `|q| ≤ 1` the deformation parameter is `q`. -/
theorem isDeformationParameter (hq1 : |q| ≤ 1) :
    Matrix.IsDeformationParameter (suqParameter q hq) (-q⁻¹) q :=
  (FreeOrthogonalSanity.parameters_SUq q (abs_le.mp hq1) hq _ rfl).2

/-- For `|q| ≥ 1` the deformation parameter is `q⁻¹`. -/
theorem isDeformationParameter_inv (hq1 : 1 ≤ |q|) :
    Matrix.IsDeformationParameter (suqParameter q hq) (-q⁻¹) q⁻¹ := by
  refine ⟨abs_le.mp (by rw [abs_inv]; exact inv_le_one_of_one_le₀ hq1), inv_ne_zero hq, ?_⟩
  have h := congrArg Complex.re (trace_conjTranspose_mul hq)
  have h2 : (1 + (q : ℂ)⁻¹ ^ 2).re = 1 + q⁻¹ ^ 2 := by
    norm_cast
  rw [h, h2]
  field_simp
  ring

/-- The determinant is `q⁻¹`. -/
theorem det_suqParameter : (suqParameter q hq).1.det = (q : ℂ)⁻¹ := by
  simp [suqParameter, Matrix.det_fin_two]

/-- For `q = 1` a unitary matrix `u` satisfies the relation `u F = F ū` of `O⁺(F)` exactly when its
determinant is `1`. -/
theorem mul_suqParameter_one_iff (u : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    u * (suqParameter 1 one_ne_zero).1 = (suqParameter 1 one_ne_zero).1 * u.map star ↔
      u.det = 1 := by
  have hu' : u * star u = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun hu' 1) 1
    simp [suqParameter, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h0 h1 h2
    rw [Matrix.det_fin_two, h1, neg_eq_iff_eq_neg.mp h0, ← h2]
    ring
  · intro h
    have h1 : star u = u.adjugate := by
      rw [← one_mul u.adjugate, ← Matrix.mem_unitaryGroup_iff'.mp hu, mul_assoc,
        Matrix.mul_adjugate, h, one_smul, mul_one]
    have e := fun i j => congrFun (congrFun h1 i) j
    rw [Matrix.adjugate_fin_two] at e
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [suqParameter, Matrix.mul_apply, Fin.sum_univ_two] using (e 0 1).symm
    · simpa [suqParameter, Matrix.mul_apply, Fin.sum_univ_two] using (e 1 1).symm
    · simpa [suqParameter, Matrix.mul_apply, Fin.sum_univ_two] using (e 0 0).symm
    · simpa [suqParameter, Matrix.mul_apply, Fin.sum_univ_two, neg_eq_iff_eq_neg] using (e 1 0).symm

end Published.FreeOrthogonal.SUqParameterTest
