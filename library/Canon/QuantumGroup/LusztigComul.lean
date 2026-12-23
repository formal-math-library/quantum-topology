/-
The comultiplication of Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.QuantumGroup.LusztigFreeComul
import Canon.Lemmas.QuantumGroup.LusztigComul

/-!
# The comultiplication `r` of Lusztig's algebra `f`

Lusztig's map `r : f → f ⊗ f` is induced by the comultiplication of the free algebra `'f`, which
maps the radical of the form into the kernel of `'f ⊗ 'f → f ⊗ f`.  It is the algebra
homomorphism, for the twisted product `(x₁ ⊗ x₂)(y₁ ⊗ y₂) = q^(-|x₂|·|y₁|) x₁ y₁ ⊗ x₂ y₂` on
`f ⊗ f`, with `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`.

## Main definition

* `QuantumGroup.LusztigAlgebraB.comul C`: the map `r` on `f`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Lusztig's comultiplication `r : f → f ⊗ f`: the `ℚ(q)`-linear map induced by the
comultiplication of the free algebra `'f`.  It is the algebra homomorphism, for the twisted
product `(x₁ ⊗ x₂)(y₁ ⊗ y₂) = q^(-|x₂|·|y₁|) x₁ y₁ ⊗ x₂ y₂` on `f ⊗ f`, with
`r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`.

See more: khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`, so the twist of the product is `q^(-|x₂|·|y₁|)`, as in rule (3.1) of the source. -/
noncomputable def comul : LusztigAlgebraB C →ₗ[RatFunc ℚ]
    TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) :=
  liftLinear C
    (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap ∘ₗ LusztigFree.comul C)
    (fun _ hx => LusztigFree.map_mk_comul_eq_zero C hx)

end LusztigAlgebraB

end QuantumGroup
