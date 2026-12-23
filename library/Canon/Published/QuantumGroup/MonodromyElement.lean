/-
The monodromy element of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Quasitriangular

/-!
# The monodromy element

Let `A` be a Hopf algebra over a commutative ring `k` with a universal R-matrix `R`. The square of
the braiding of two representations of `A` is the action of the element `R₂₁ R` of `A ⊗ A`, where
`R₂₁` is the flip of `R`.

## Main definitions

* `Published.QuantumGroup.monodromyElement k R`: the monodromy element `R₂₁ R`.
-/

open TensorProduct

namespace Published.QuantumGroup

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The monodromy element `R₂₁ R` of a quasitriangular Hopf algebra `A` with universal R-matrix
`R`: the product, in the algebra `A ⊗ A`, of the flip `R₂₁` of `R` and of `R` itself. For
`R = ∑ α ⊗ β = ∑ α' ⊗ β'` it is `∑ β α' ⊗ α β'`. The formula is read for every two-tensor `R`.

See more: muger-subfactors-categories-ii p.56
See more: egno-tensor-categories p.216
See more: egno-tensor-categories p.261 -/
def monodromyElement (R : A ⊗[k] A) : A ⊗[k] A :=
  TensorProduct.comm k A A R * R

end Published.QuantumGroup
