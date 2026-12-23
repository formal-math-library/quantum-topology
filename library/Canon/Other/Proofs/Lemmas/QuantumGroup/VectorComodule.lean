import Canon.Other.Proofs.HopfAlgebra.Comodule.Degree
import Canon.Other.Proofs.QuantumGroup.CoordinateSL
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# The vector comodule of the quantum SL(n)

The space of column vectors, on which `O_q(SL(n))` coacts by the matrix of generators.
-/

noncomputable section

open TensorProduct

namespace Canon.CoordinateSL

universe u

variable {k : Type u} [Field k] (n : ℕ) (q : kˣ)

/-- The coaction `e j ↦ ∑ i, e i ⊗ x i j` on column vectors. -/
def vectorCoact : (Fin n → k) →ₗ[k] (Fin n → k) ⊗[k] CoordinateSL n q :=
  (Pi.basisFun k (Fin n)).constr k fun j => ∑ i, Pi.basisFun k (Fin n) i ⊗ₜ[k] gen n q i j

theorem vectorCoact_basis (j : Fin n) :
    vectorCoact n q (Pi.basisFun k (Fin n) j) = ∑ i, Pi.basisFun k (Fin n) i ⊗ₜ[k] gen n q i j :=
  (Pi.basisFun k (Fin n)).constr_basis k _ j

/-- The vector comodule. -/
def vectorComodule : FDComodule k (CoordinateSL n q) where
  carrier := FGModuleCat.of k (Fin n → k)
  coact := vectorCoact n q
  coassoc := (Pi.basisFun k (Fin n)).ext fun j => by
    change TensorProduct.assoc k _ _ _ ((vectorCoact n q).rTensor _
      (vectorCoact n q (Pi.basisFun k (Fin n) j))) =
      (Coalgebra.comul (R := k) (A := CoordinateSL n q)).lTensor _
        (vectorCoact n q (Pi.basisFun k (Fin n) j))
    rw [vectorCoact_basis]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, vectorCoact_basis,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← TensorProduct.tmul_sum, ← comul_gen]
    rfl
  counit := (Pi.basisFun k (Fin n)).ext fun j => by
    change TensorProduct.rid k _ ((Coalgebra.counit (R := k) (A := CoordinateSL n q)).lTensor _
      (vectorCoact n q (Pi.basisFun k (Fin n) j))) = Pi.basisFun k (Fin n) j
    rw [vectorCoact_basis]
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    have h : ∀ i, Coalgebra.counit (R := k) (gen n q i j) = if i = j then 1 else 0 := fun i =>
      counit_gen i j
    simp [h]

theorem act_vectorComodule (f : CoordinateSL n q →ₗ[k] k) (j : Fin n) :
    FDComodule.act f (vectorComodule n q) (Pi.basisFun k (Fin n) j) =
      ∑ i, f (gen n q i j) • Pi.basisFun k (Fin n) i := by
  change TensorProduct.rid k _ (f.lTensor _ (vectorCoact n q (Pi.basisFun k (Fin n) j))) = _
  rw [vectorCoact_basis]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

end Canon.CoordinateSL

end
