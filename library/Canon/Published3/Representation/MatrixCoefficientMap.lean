/-
The matrix coefficient map of a representation of a group.
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Basic

/-!
# The matrix coefficient map

The matrix coefficients of a representation of a group `G` on `V` are the functions `g ↦ f (g v)` on
`G`, for the vectors `v` and the covectors `f`. They are the values of a linear map on `V* ⊗ V`.

## Main definition

* `Published3.matrixCoefficientMap ρ`: the map from `V* ⊗ V` to the functions on `G`.
-/

open scoped TensorProduct

namespace Published3

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The **matrix coefficient map** of a representation `ρ` of `G` on `V`: the linear map from
`V* ⊗ V` to the functions on `G` that sends `f ⊗ v` to the matrix coefficient `g ↦ f (ρ(g) v)`.

See more: kirillov-jr-lie-groups-lie-algebras p.50
Convention: the coefficients are functions on any group or monoid `G`, with values in any commutative semiring `k`; for the source's continuous representations of a Lie group they are smooth. -/
noncomputable def matrixCoefficientMap (ρ : Representation k G V) :
    Module.Dual k V ⊗[k] V →ₗ[k] G → k :=
  LinearMap.pi fun g => contractLeft k V ∘ₗ (ρ g).lTensor (Module.Dual k V)

end Published3
