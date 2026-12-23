/-
The integral lattice of a tensor product of integrable highest weight modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.QuantumGroup.IntegrableForm

/-!
# The integral tensor product lattice `V_λ^ℤ`

Let `C` be a Cartan datum, `W` a weight lattice for `C` and `λ = (λ₁, …, λ_ℓ)` a list of dominant
weights.  Each integrable highest weight module `V(λ_m)` over `ℚ(q)` contains Lusztig's integral
form `V_{λ_m}^ℤ`, a module over the ring `ℤ[q, q⁻¹]` of Laurent polynomials with integer
coefficients.  The lattice `V_λ^ℤ` of the list is the tensor product of these modules over
`ℤ[q, q⁻¹]`.

## Main definitions

* `QuantumGroup.IntegrableModule.TensorLattice W lam hlam`: the module `V_λ^ℤ` over `ℤ[q, q⁻¹]`.
* `QuantumGroup.IntegrableModule.TensorLattice.toPiTensor W lam hlam`: the natural map from
  `V_λ^ℤ` to the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over `ℚ(q)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The integral lattice `V_λ^ℤ = V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of a list `λ = (λ₁, …, λ_ℓ)` of
dominant weights `λ_m = lam m` of a weight lattice `W`: the tensor product, over the ring
`ℤ[q, q⁻¹]` of Laurent polynomials with integer coefficients, of Lusztig's integral forms
`V_{λ_m}^ℤ` of the integrable highest weight modules `V(λ_m)`.  It is a module over
`ℤ[q, q⁻¹]`.

See more: webster-knot-invariants-higher-rep p.6
See more: webster-knot-invariants-higher-rep p.6 -/
def TensorLattice : Type _ :=
  ModuleOver (laurentSubalgebra ℤ ℚ)
    (⨂[laurentSubalgebra ℤ ℚ] m, integralForm W (lam m) (hlam m))

namespace TensorLattice

noncomputable instance instAddCommGroup : AddCommGroup (TensorLattice W lam hlam) := by
  delta TensorLattice
  infer_instance

noncomputable instance instModule :
    Module (laurentSubalgebra ℤ ℚ) (TensorLattice W lam hlam) := by
  delta TensorLattice
  infer_instance

/-- The natural map from the lattice `V_λ^ℤ` to the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over
`ℚ(q)` of the modules: the map, linear over `ℤ[q, q⁻¹]`, that sends a pure tensor
`x₁ ⊗ ⋯ ⊗ x_ℓ` of vectors `x_m` of the integral forms to the pure tensor `x₁ ⊗ ⋯ ⊗ x_ℓ` over
`ℚ(q)`. -/
noncomputable def toPiTensor :
    TensorLattice W lam hlam →ₗ[laurentSubalgebra ℤ ℚ]
      ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m) :=
  PiTensorProduct.lift
    (((PiTensorProduct.tprod (RatFunc ℚ)).restrictScalars (laurentSubalgebra ℤ ℚ)).compLinearMap
      fun _ => Submodule.subtype _)

end TensorLattice

end IntegrableModule

end QuantumGroup
