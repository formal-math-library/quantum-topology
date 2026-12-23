import Canon.Comodule.Basic
import Canon.QuantumGroup.OqSL

/-!
# The vector comodule of `O_q(SL_n)`

Over a field `k`, the quantized coordinate ring `QuantumGroup.OqSL k q n` coacts on `kⁿ` from the
right by its matrix of generators: the `j`-th standard basis vector `e j` goes to
`∑ i, e i ⊗ₜ x i j`. This is the quantum analogue of the vector representation of `SL_n`.

## Main definitions

* `QuantumGroup.OqSL.vectorCoact`: the coaction, a linear map `kⁿ → kⁿ ⊗ O_q(SL_n)`.
* `QuantumGroup.OqSL.vectorComodule`: the finite-dimensional right comodule `kⁿ`.
-/

open scoped TensorProduct

universe u

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The coaction of `O_q(SL_n)` on `kⁿ`: the linear map sending the `j`-th standard basis vector
`e j` to `∑ i, e i ⊗ₜ x i j`. -/
noncomputable def vectorCoact : (Fin n → k) →ₗ[k] (Fin n → k) ⊗[k] (OqSL k q n).1 :=
  (Pi.basisFun k (Fin n)).constr k fun j => ∑ i, Pi.single i (1 : k) ⊗ₜ[k] x i j

@[simp]
theorem vectorCoact_single (j : Fin n) :
    vectorCoact q n (Pi.single j 1) = ∑ i, Pi.single i (1 : k) ⊗ₜ[k] x i j := by
  have h := (Pi.basisFun k (Fin n)).constr_basis k
    (fun j => ∑ i, Pi.single i (1 : k) ⊗ₜ[k] (x i j : (OqSL k q n).1)) j
  rwa [Pi.basisFun_apply] at h

theorem vectorCoact_coassoc :
    (TensorProduct.assoc k (Fin n → k) (OqSL k q n).1 (OqSL k q n).1).toLinearMap ∘ₗ
        (vectorCoact q n).rTensor (OqSL k q n).1 ∘ₗ vectorCoact q n =
      (Coalgebra.comul (R := k) (A := (OqSL k q n).1)).lTensor (Fin n → k) ∘ₗ vectorCoact q n := by
  refine (Pi.basisFun k (Fin n)).ext fun j => ?_
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, vectorCoact_single, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, coalgebra_comul_x]
  exact Finset.sum_comm

theorem vectorCoact_counit :
    (Coalgebra.counit (R := k) (A := (OqSL k q n).1)).lTensor (Fin n → k) ∘ₗ vectorCoact q n =
      (TensorProduct.mk k (Fin n → k) k).flip 1 := by
  refine (Pi.basisFun k (Fin n)).ext fun j => ?_
  simp [coalgebra_counit_x, TensorProduct.tmul_ite]

/-- The vector comodule of `O_q(SL_n)`: the right comodule `kⁿ` whose coaction sends the `j`-th
standard basis vector `e j` to `∑ i, e i ⊗ₜ x i j`, so that the generators `x i j` are its matrix
coefficients.

See more: standard textbooks -/
@[reducible]
noncomputable def vectorComodule : FDComod k (OqSL k q n).1 where
  carrier := Fin n → k
  coact := vectorCoact q n
  coassoc := vectorCoact_coassoc q n
  counit := vectorCoact_counit q n

@[simp]
theorem vectorComodule_coact : (vectorComodule q n).coact = vectorCoact q n := rfl

end OqSL

end QuantumGroup
