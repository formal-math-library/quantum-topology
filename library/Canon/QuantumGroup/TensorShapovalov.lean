/-
The factor-wise q-Shapovalov form on a tensor product of integrable highest weight modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.TensorShapovalov

/-!
# The factor-wise q-Shapovalov form

Let `lam = (λ_1, …, λ_ℓ)` be dominant weights in a weight lattice `W` of a Cartan datum `C`, and
let `V(λ_m) = QuantumGroup.IntegrableModule W (lam m) (hlam m)`.  The tensor product
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` over `ℚ(q)` carries the factor-wise q-Shapovalov form, the product of the
q-Shapovalov forms of the factors:
`⟨x_1 ⊗ ⋯ ⊗ x_ℓ, y_1 ⊗ ⋯ ⊗ y_ℓ⟩ = ⟨x_1, y_1⟩ ⋯ ⟨x_ℓ, y_ℓ⟩`.  Like the forms of the factors it is
antilinear in the first variable, for the involution `q ↦ q⁻¹` of `ℚ(q)`, and linear in the
second.  There is exactly one such form, since the pure tensors span the tensor product.

## Main definitions

* `QuantumGroup.IntegrableModule.IsPiTensorShapovalov W lam hlam B`: the form `B` has these
  values on pure tensors.
* `QuantumGroup.IntegrableModule.piTensorShapovalov W lam hlam`: the factor-wise q-Shapovalov
  form.

## Main results

* `QuantumGroup.IntegrableModule.existsUnique_isPiTensorShapovalov`: exactly one form has these
  values on pure tensors.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The defining property of the factor-wise q-Shapovalov form, for a form `B` on
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` that is antilinear in the first variable, for the involution `q ↦ q⁻¹` of
`ℚ(q)`, and linear in the second: its value on pure tensors is the product of the q-Shapovalov
forms of the factors, `B (x_1 ⊗ ⋯ ⊗ x_ℓ, y_1 ⊗ ⋯ ⊗ y_ℓ) = ⟨x_1, y_1⟩ ⋯ ⟨x_ℓ, y_ℓ⟩`. -/
def IsPiTensorShapovalov
    (B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ) :
    Prop :=
  ∀ x y : ∀ m, IntegrableModule W (lam m) (hlam m),
    B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, shapovalov W (lam m) (hlam m) (x m) (y m)

/-- Exactly one form on `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`, antilinear in the first variable and linear in the
second, takes on pure tensors the product of the q-Shapovalov forms of the factors. -/
theorem existsUnique_isPiTensorShapovalov : ∃! B, IsPiTensorShapovalov W lam hlam B :=
  RootForm.existsUnique_piTensorShapovalov C fun m => labels W (lam m)

/-- The factor-wise q-Shapovalov form `⟨-, -⟩_Ш` on the tensor product `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`
over `ℚ(q)` of
integrable highest weight modules of a quantum group, for dominant weights `λ_m = lam m` of a
weight lattice `W`: the form, antilinear in the first variable for the involution `q ↦ q⁻¹` and
linear in the second, as the q-Shapovalov forms of the factors are, whose value on pure tensors
is the product of the q-Shapovalov forms of the factors,
`⟨x_1 ⊗ ⋯ ⊗ x_ℓ, y_1 ⊗ ⋯ ⊗ y_ℓ⟩ = ⟨x_1, y_1⟩ ⋯ ⟨x_ℓ, y_ℓ⟩`.  There is exactly one such form
(`existsUnique_isPiTensorShapovalov`).

See more: webster-knot-invariants-higher-rep p.44
Convention: this is the factor-wise form `⟨-, -⟩_Ш` named on the page, not its twist by `Θ^(ℓ)` defined there (`twistedShapovalov`); antilinear in the first variable and linear in the second, as the forms of the factors are; taken on the tensor product over `ℚ(q)`, which the integral forms span. -/
noncomputable def piTensorShapovalov :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (existsUnique_isPiTensorShapovalov W lam hlam).choose

end IntegrableModule

end QuantumGroup
