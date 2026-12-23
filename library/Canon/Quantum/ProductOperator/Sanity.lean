import Canon.Lemmas.Quantum.TensorMatrix
import Canon.Quantum.ProductOperator
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for product operators on a register of qubits

The tests identify `Quantum.tensorOp u` with the tensor product of the maps `u j` that Mathlib
provides: with `PiTensorProduct.map` in the tensor product of the standard bases for an arbitrary
register, with the Kronecker product for two qubits, and with the matrix itself for one qubit. They
prove that product operators multiply qubit by qubit, that the adjoint is taken qubit by qubit,
that a product of unitary matrices is unitary, and that the operator is linear in each factor.
They show that the Pauli operators on one qubit are the product operators of a Pauli matrix at that
qubit and identities elsewhere, that a product operator is the product of its one-qubit factors in
any order, compute the product of `σˣ` over all qubits, and show that a sum of two product
operators need not be a product operator.
-/

namespace Quantum

namespace TensorOpTest

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The tensor product of Mathlib -/

/-- The matrix of Mathlib's tensor product `PiTensorProduct.map` of the linear maps of the matrices
`u j`, in the tensor product of the standard bases, is the matrix of the product operator in the
basis of bit strings. -/
theorem toMatrix_piTensorProduct_map (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : ι => Pi.basisFun ℂ (ZMod 2))
        (Basis.piTensorProduct fun _ : ι => Pi.basisFun ℂ (ZMod 2))
        (PiTensorProduct.map fun j => Matrix.toLin' (u j)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (tensorOp u) := by
  ext x y
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  simp [tensorOp]

/-- On a register of two qubits the product operator is the operator of the Kronecker product of
the two matrices, the first qubit being the left factor. -/
theorem tensorOp_fin_two (u : Fin 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.reindex (finTwoArrowEquiv (ZMod 2)).symm (finTwoArrowEquiv (ZMod 2)).symm
        (Matrix.kroneckerMap (· * ·) (u 0) (u 1))) := by
  unfold tensorOp
  congr 1
  ext x y
  simp [Fin.prod_univ_two]

/-- On a register of one qubit the product operator is the operator of the matrix. -/
theorem tensorOp_unique [Unique ι] (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.reindex (Equiv.funUnique ι (ZMod 2)).symm (Equiv.funUnique ι (ZMod 2)).symm
        (u default)) := by
  unfold tensorOp
  congr 1
  ext x y
  simp

/-! ### Algebra -/

/-- Product operators multiply qubit by qubit: `(⊗ u_j) (⊗ v_j) = ⊗ (u_j v_j)`. -/
theorem tensorOp_mul (u v : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u * tensorOp v = tensorOp (fun j => u j * v j) := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix u) *
    Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix v) = Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix _)
  rw [← map_mul, tensorMatrix_mul]

/-- The product operator of the identity matrices is the identity. -/
theorem tensorOp_one : tensorOp (fun _ : ι => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix _) = 1
  rw [tensorMatrix_one, map_one]

/-- The adjoint of a product operator is the product operator of the adjoints. -/
theorem star_tensorOp (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    star (tensorOp u) = tensorOp (fun j => star (u j)) := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix u)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix _)
  rw [← map_star, Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose]
  rfl

/-- A product of unitary one-qubit matrices is a unitary operator. -/
theorem tensorOp_mem_unitary {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : ∀ j, u j ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    tensorOp u ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [star_tensorOp, tensorOp_mul]
    have : (fun j => star (u j) * u j) = fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) :=
      funext fun j => Unitary.star_mul_self_of_mem (hu j)
    rw [this, tensorOp_one]
  · rw [star_tensorOp, tensorOp_mul]
    have : (fun j => u j * star (u j)) = fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) :=
      funext fun j => Unitary.mul_star_self_of_mem (hu j)
    rw [this, tensorOp_one]

/-- The product operator is homogeneous in each factor. -/
theorem tensorOp_update_smul (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (j : ι) (c : ℂ)
    (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp (Function.update u j (c • m)) = c • tensorOp (Function.update u j m) := by
  unfold tensorOp
  rw [← map_smul]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The product operator is additive in each factor. -/
theorem tensorOp_update_add (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (j : ι)
    (a b : Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp (Function.update u j (a + b)) =
      tensorOp (Function.update u j a) + tensorOp (Function.update u j b) := by
  unfold tensorOp
  rw [← map_add]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Function.update_self, Function.update_self, Matrix.add_apply, add_mul]
  congr 2 <;>
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A product operator with a zero factor is zero. -/
theorem tensorOp_eq_zero (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (j : ι) (h : u j = 0) :
    tensorOp u = 0 := by
  have h0 : Function.update u j ((0 : ℂ) • u j) = u := by
    rw [zero_smul, ← h, Function.update_eq_self]
  have h1 := tensorOp_update_smul u j 0 (u j)
  rw [h0] at h1
  rw [h1]
  exact zero_smul ℂ (tensorOp (Function.update u j (u j)))

/-! ### One-qubit factors and the Pauli operators -/

/-- The product operator with `σˣ` at the qubit `e` and identities elsewhere is the Pauli operator
`σˣ` on the qubit `e`. -/
theorem tensorOp_update_one_sigmaX (e : ι) :
    tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = pauliX e :=
  (pauliX_eq_toEuclideanCLM_tensorMatrix e).symm

/-- The product operator with `σʸ` at the qubit `e` and identities elsewhere is the Pauli operator
`σʸ` on the qubit `e`. -/
theorem tensorOp_update_one_sigmaY (e : ι) :
    tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e
      (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = pauliY e :=
  (pauliY_eq_toEuclideanCLM_tensorMatrix e).symm

/-- The product operator with `σᶻ` at the qubit `e` and identities elsewhere is the Pauli operator
`σᶻ` on the qubit `e`. -/
theorem tensorOp_update_one_sigmaZ (e : ι) :
    tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) = pauliZ e :=
  (pauliZ_eq_toEuclideanCLM_tensorMatrix e).symm

/-- The product of the one-qubit factors over a list of distinct qubits is the product operator of
the family that is the identity off the list. -/
theorem list_prod_eq_tensorOp (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (l : List ι) (hl : l.Nodup) :
    (l.map fun j => tensorOp
        (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) j (u j))).prod =
      tensorOp (fun j => if j ∈ l then u j else 1) := by
  induction l with
  | nil => simp [tensorOp_one]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.mp hl).2, tensorOp_mul]
    congr 1
    funext j
    by_cases hj : j = a
    · subst hj
      simp [(List.nodup_cons.mp hl).1]
    · simp [hj]

/-- A product operator is the product of its one-qubit factors, the operators that act by `u j` on
the qubit `j` and as the identity on the other qubits, taken in any order. -/
theorem tensorOp_eq_list_prod (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (l : List ι) (hl : l.Nodup)
    (hmem : ∀ j, j ∈ l) :
    tensorOp u = (l.map fun j => tensorOp
      (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) j (u j))).prod := by
  rw [list_prod_eq_tensorOp u l hl]
  congr 1
  funext j
  rw [if_pos (hmem j)]

/-! ### Values -/

/-- The product of `σˣ` over all qubits flips every bit of a basis vector. -/
theorem tensorOp_sigmaX_single (y : ι → ZMod 2) :
    tensorOp (fun _ : ι => ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) :
        Matrix (ZMod 2) (ZMod 2) ℂ)) (EuclideanSpace.single y 1) =
      EuclideanSpace.single (y + 1) 1 := by
  ext x
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix fun _ : ι => sigmaX)
    (EuclideanSpace.single y 1)).ofLp x = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply,
    tensorMatrix_apply, sigmaX_apply, Finset.prod_ite_zero, Finset.prod_const_one, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => funext fun j => h j (Finset.mem_univ j), fun h j _ => congrFun h j⟩

/-- The sum of the identity and of the product of `σˣ` over two qubits, both product operators,
is not a product operator. -/
theorem tensorOp_ne_one_add (u : Fin 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u ≠ 1 + tensorOp (fun _ : Fin 2 => ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  intro h
  have h' : Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix u) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 + tensorMatrix fun _ : Fin 2 => sigmaX) := by
    rw [map_add, map_one]
    exact h
  have hM := (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective h'
  have e1 := congrFun (congrFun hM ![0, 0]) ![0, 0]
  have e2 := congrFun (congrFun hM ![0, 0]) ![1, 1]
  have e3 := congrFun (congrFun hM ![0, 0]) ![0, 1]
  simp [tensorMatrix_apply, Fin.prod_univ_two, sigmaX_apply] at e1 e2 e3
  rcases e3 with h0 | h0
  · rw [h0, zero_mul] at e1
    exact zero_ne_one e1
  · rw [h0, mul_zero] at e2
    exact zero_ne_one e2

end TensorOpTest

end Quantum
