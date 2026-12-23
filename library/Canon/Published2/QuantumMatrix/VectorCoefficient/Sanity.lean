/-
Tests for the matrix coefficients of the vector representation of U_q(gl_n).
-/
import Canon.Lemmas.Hopf.TensorPowerCoefficient
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Published2.QuantumMatrix.VectorCoefficient

/-!
# Tests for the matrix coefficients of the vector representation

The values at the generators, the values at products, two coefficients that do not commute, and the
span of all matrix coefficients of the tensor powers.
-/

namespace Published2.QuantumMatrix.VectorCoefficientSanity

open QuantumGroup
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- Value. The torus element `K μ` has the matrix with `q ^ μ i` on the diagonal. -/
theorem vectorCoefficient_K_eq (μ : Fin n → ℤ) (i j : Fin n) :
    vectorCoefficient q hq i j (Uq.K k q (glLattice n) μ) =
      if i = j then ((q ^ μ i : kˣ) : k) else 0 := by
  change glVectorRep q n hq (Uq.K k q (glLattice n) μ) (Pi.single j 1) i = _
  rcases eq_or_ne i j with rfl | h
  · simp [glVectorRep]
  · simp [glVectorRep, h]

/-- Value. `E l` has the matrix unit in row `l` and column `l + 1`. -/
theorem vectorCoefficient_E (l : Fin (n - 1)) (i j : Fin n) :
    vectorCoefficient q hq i j (Uq.E k q (glLattice n) l) =
      if i.1 = l.1 ∧ j.1 = l.1 + 1 then 1 else 0 := by
  change glVectorRep q n hq (Uq.E k q (glLattice n) l) (Pi.single j 1) i = _
  rw [GlVectorRep.vector_E]
  simp [Pi.single_apply, Fin.ext_iff, ← ite_and, eq_comm]

/-- Value. `F l` has the matrix unit in row `l + 1` and column `l`. -/
theorem vectorCoefficient_F (l : Fin (n - 1)) (i j : Fin n) :
    vectorCoefficient q hq i j (Uq.F k q (glLattice n) l) =
      if i.1 = l.1 + 1 ∧ j.1 = l.1 then 1 else 0 := by
  change glVectorRep q n hq (Uq.F k q (glLattice n) l) (Pi.single j 1) i = _
  rw [GlVectorRep.vector_F]
  simp [Pi.single_apply, Fin.ext_iff, ← ite_and, eq_comm]

/-- Property. The value at a product is an entry of the product of the matrices. -/
theorem vectorCoefficient_apply_mul (i j : Fin n) (u v : Uq k q (glLattice n)) :
    vectorCoefficient q hq i j (u * v) =
      ∑ l, vectorCoefficient q hq i l u * vectorCoefficient q hq l j v := by
  have h := congrFun₂ (map_mul (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (glVectorRep q n hq)) u v) i j
  rw [Matrix.mul_apply] at h
  exact h

/-- Example. Two coefficients in a row do not commute: for `n = 2` the two products of `t 0 0` and
`t 0 1` have the values `1` and `q` at `E`. -/
theorem vectorCoefficient_mul_E :
    (vectorCoefficient q hq (0 : Fin 2) 0 * vectorCoefficient q hq (0 : Fin 2) 1)
        (Uq.E k q (glLattice 2) 0) = 1 ∧
      (vectorCoefficient q hq (0 : Fin 2) 1 * vectorCoefficient q hq (0 : Fin 2) 0)
        (Uq.E k q (glLattice 2) 0) = q := by
  have h1 : ∀ i j : Fin 2, vectorCoefficient q hq i j 1 = if i = j then 1 else 0 := fun i j => by
    simpa using vectorCoefficient_K_eq hq (0 : Fin 2 → ℤ) i j
  simp only [LinearMap.convMul_apply, Uq.comul_apply, Uq.comul_E, map_add, TensorProduct.map_tmul,
    LinearMap.mul'_apply, vectorCoefficient_E, vectorCoefficient_K_eq, h1]
  simp [glLattice]

/-- Link. The coefficients are among the matrix coefficients of the tensor powers of the vector
representation, in the sense of `Bialgebra.tensorPowerCoefficientSpan`. -/
theorem vectorCoefficient_mem_tensorPowerCoefficientSpan (i j : Fin n) :
    (vectorCoefficient q hq i j).ofConv ∈ Bialgebra.tensorPowerCoefficientSpan
      (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (glVectorRep q n hq)) := by
  rw [Bialgebra.tensorPowerCoefficientSpan_eq_span_entries]
  refine Submodule.subset_span ⟨1, fun _ => i, fun _ => j, ?_⟩
  rw [← Bialgebra.FRT.wordMatrix_coordFun]
  simp [Bialgebra.FRT.wordMatrix_apply]
  rfl

end Published2.QuantumMatrix.VectorCoefficientSanity
