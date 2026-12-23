import Canon.Lemmas.Links2.OqSL.Coquasitriangular
import Canon.Published2.ComoduleBraiding.Sanity
import Canon.QuantumGroup.JimboRMatrix
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# Tests for the universal R-form of `O_q(SL_n)`

The values on the generators, the axioms of a coquasitriangular form, and the braiding of the vector
comodule with itself, which is a multiple of Jimbo's R-matrix.
-/

namespace Published2.OqSL.RFormSanity

open scoped TensorProduct

open QuantumGroup.OqSL (x vectorComodule rForm_form_x rCoeff_apply rRep_x)

open ComoduleBraiding

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {c : k} (hc : c ^ n * (q : k) = 1)

/-- The values on the generators. -/
theorem rForm_x_x (i j a b : Fin n) :
    rForm hc (x i j) (x a b) =
      if i = j ∧ a = b then c * (if i = a then (q : k) else 1)
      else if i < j ∧ a = j ∧ b = i then c * ((q : k) - ↑q⁻¹) else 0 := by
  rw [rForm, LinearMap.flip_apply, rForm_form_x, rCoeff_apply, rRep_x, QuantumGroup.rMat_apply]
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_neg fun h : (i = a ∧ a = i) ∧ a < i => h.2.ne h.1.2, add_zero]
    simp only [and_self, if_true, eq_comm]
  · rw [if_neg h, if_neg h, zero_add]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, h⟩

/-- The form is coquasitriangular. -/
theorem isCoquasitriangular : HopfAlgebra.IsCoquasitriangular (rForm hc) :=
  isCoquasitriangular_rForm hc

/-- The braiding of the vector comodule with itself is `c` times Jimbo's R-matrix. -/
theorem comm_comp_rMatrix_vectorComodule :
    (TensorProduct.comm k (Fin n → k) (Fin n → k)).toLinearMap ∘ₗ
        rMatrix (isCoquasitriangular_rForm hc) (vectorComodule q n).toComod
          (vectorComodule q n).toComod =
      c • QuantumGroup.jimboRMatrix q n := by
  refine ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  rw [LinearMap.smul_apply, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis,
    Module.Basis.tensorProduct_apply, LinearMap.comp_apply]
  simp only [Pi.basisFun_apply]
  rw [ComoduleBraidingSanity.rMatrix_tmul _ _ _ (QuantumGroup.OqSL.vectorCoact_single q n i)
    (QuantumGroup.OqSL.vectorCoact_single q n j)]
  have h (a b : Fin n) : rForm hc (x a i) (x b j) =
      (if a = i then if b = j then c * (if i = j then (q : k) else 1) else 0 else 0) +
        if a = j then if b = i then if j < i then c * ((q : k) - ↑q⁻¹) else 0 else 0 else 0 := by
    rw [rForm_x_x]
    split_ifs <;> grind
  simp only [h, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, map_add]
  rcases eq_or_ne i j with rfl | hij
  · simp [smul_smul]
  · by_cases hji : j < i <;> simp [hij, hji, smul_smul]

/-- The monodromy of the vector comodule with itself is `c ^ 2` times the square of Jimbo's
R-matrix. -/
theorem monodromy_vectorComodule :
    monodromy (isCoquasitriangular_rForm hc) (vectorComodule q n).toComod
        (vectorComodule q n).toComod =
      c ^ 2 • QuantumGroup.jimboRMatrix q n ^ 2 := by
  rw [← smul_pow, ← comm_comp_rMatrix_vectorComodule hc, sq]
  rfl

end Published2.OqSL.RFormSanity
