/-
The comultiplication of the free algebra `'f` of a Cartan datum.
-/
import Mathlib.LinearAlgebra.TensorProduct.Map
import Canon.QuantumGroup.LusztigForm

/-!
# The comultiplication `r` of the free algebra `'f`

The tensor square `'f ⊗ 'f` of the free algebra on the `θ_i` carries the twisted product
`(x₁ ⊗ x₂)(y₁ ⊗ y₂) = q^(-|x₂|·|y₁|) x₁ y₁ ⊗ x₂ y₂` on homogeneous elements, and Lusztig's map
`r : 'f → 'f ⊗ 'f` is the algebra homomorphism for this product with
`r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`.  For the twisted product, left multiplication by `θ_i ⊗ 1` is
`x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and left multiplication by `1 ⊗ θ_i` is `x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`,
where `τ_i` multiplies an element of weight `ν` by `q^(-i·ν)`.  So `r` is the linear map with
`r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)`.

## Main definition

* `QuantumGroup.LusztigFree.comul C`: the map `r`.
-/

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The values of the comultiplication `r` on monomials: `r (1) = 1 ⊗ 1` and
`r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted product, that is, the sum of
the images of `r (x)` under `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂` and under `x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
noncomputable def comulWord : List I →
    TensorProduct (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
  | [] => TensorProduct.tmul (RatFunc ℚ) 1 1
  | i :: w =>
    TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (FreeAlgebra.ι (RatFunc ℚ) i)) LinearMap.id
        (comulWord w) +
      TensorProduct.map (twist C i).toLinearMap
        (LinearMap.mulLeft (RatFunc ℚ) (FreeAlgebra.ι (RatFunc ℚ) i)) (comulWord w)

/-- Lusztig's comultiplication `r : 'f → 'f ⊗ 'f` of the free algebra: the `ℚ(q)`-linear map
with `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i` that is an algebra homomorphism for the twisted product
`(x₁ ⊗ x₂)(y₁ ⊗ y₂) = q^(-|x₂|·|y₁|) x₁ y₁ ⊗ x₂ y₂` on `'f ⊗ 'f`.  It is given on monomials by
`r (1) = 1 ⊗ 1` and `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)`.

See more: khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`, so the twist of the product is `q^(-|x₂|·|y₁|)`, as in rule (3.1) of the source. -/
noncomputable def comul : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
    TensorProduct (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I) :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => comulWord C (FreeMonoid.toList w)

end LusztigFree

end QuantumGroup
