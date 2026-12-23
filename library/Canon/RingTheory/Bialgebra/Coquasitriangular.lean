/-
Coquasitriangular forms on a bialgebra.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Coquasitriangular forms

A bilinear form `r` on a bialgebra `H` is coquasitriangular when it is invertible for the
convolution product, is multiplicative in each argument up to the stated order and exchanges the
product with the opposite product.
-/

open TensorProduct Coalgebra

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]

/-- A coquasitriangular form on a bialgebra `H`, also called a universal R-form: a bilinear form
`r` that is invertible for the convolution product on `H ⊗ H → k`, with
`r h (l g) = ∑ r h₁ g * r h₂ l`, `r (g h) l = ∑ r g l₁ * r h l₂` and
`∑ r h₁ g₁ • h₂ g₂ = ∑ r h₂ g₂ • g₁ h₁`. No antipode is needed, so `H` is only a bialgebra.

See more: egno-tensor-categories p.218
Convention: a bialgebra over a commutative ring, where the book has a Hopf algebra over a field. -/
structure IsCoquasitriangular (r : H →ₗ[k] H →ₗ[k] k) : Prop where
  /-- Invertibility for the convolution product. -/
  isUnit : IsUnit (WithConv.toConv (lift r))
  /-- The rule for a product in the second argument. -/
  apply_mul_right (h g l : H) :
    r h (l * g) = LinearMap.mul' k k (map (r.flip g) (r.flip l) (comul h))
  /-- The rule for a product in the first argument. -/
  apply_mul_left (g h l : H) : r (g * h) l = LinearMap.mul' k k (map (r g) (r h) (comul l))
  /-- The exchange of the product with the opposite product. -/
  comm (h g : H) : TensorProduct.lid k H (map (lift r) (LinearMap.mul' k H)
      (tensorTensorTensorComm k H H H H (comul h ⊗ₜ comul g))) =
    TensorProduct.rid k H (map (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)
      (lift r) (tensorTensorTensorComm k H H H H (comul h ⊗ₜ comul g)))

end HopfAlgebra
