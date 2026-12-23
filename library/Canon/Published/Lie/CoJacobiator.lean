/-
The co-Jacobi expression of a cobracket.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The co-Jacobi expression of a cobracket

A Lie coalgebra is a module `L` with a linear map `δ` from `L` to `L ⊗ L`, the cobracket, that is
antisymmetric and satisfies the co-Jacobi identity, the dual of the Jacobi identity. The identity
says that a sum of three iterated cobrackets vanishes. The sum is defined for every linear map from
`L` to `L ⊗ L`, and it measures how far the map is from a cobracket.

## Main definition

* `Published.Lie.coJacobiator δ`: the sum of the cyclic permutations of `(δ ⊗ id) ∘ δ`.
-/

open TensorProduct

namespace Published.Lie

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The cyclic permutation `a ⊗ b ⊗ c ↦ c ⊗ a ⊗ b` of the third tensor power of a module. -/
def cyclicPerm : L ⊗[R] L ⊗[R] L →ₗ[R] L ⊗[R] L ⊗[R] L :=
  (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap

/-- The co-Jacobi expression of a linear map `δ` from a module `L` to `L ⊗ L`: the linear map
`(id + ξ + ξ²) ∘ (δ ⊗ id) ∘ δ` from `L` to `L ⊗ L ⊗ L`, where `ξ` is the cyclic permutation
`a ⊗ b ⊗ c ↦ c ⊗ a ⊗ b`. The map `δ` satisfies the co-Jacobi identity if and only if this map is
zero.

Convention: `δ` is any linear map on a module over a commutative ring, antisymmetric or not, and no product or bracket on `L` is used.

See more: standard textbooks -/
def coJacobiator (δ : L →ₗ[R] L ⊗[R] L) : L →ₗ[R] L ⊗[R] L ⊗[R] L :=
  (LinearMap.id + cyclicPerm + cyclicPerm ∘ₗ cyclicPerm) ∘ₗ δ.rTensor L ∘ₗ δ

end Published.Lie
