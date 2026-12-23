/-
The reverse of a universal R-matrix.
-/
import Canon.Hopf.Quasitriangular

/-!
# The reverse R-matrix

A universal R-matrix `R` of a Hopf algebra gives a second one, the inverse of its flip.  The
representations of the Hopf algebra are then braided by the inverse braiding.

## Main definition

* `Published3.reverseRMatrix k R`: the element `R₂₁⁻¹`.
-/

open TensorProduct

namespace Published3

/-- The **reverse** `R₂₁⁻¹` of a universal R-matrix `R` of a Hopf algebra `A` over `k`: the inverse,
in the algebra `A ⊗ A`, of the flip `R₂₁ = ∑ β ⊗ α` of `R = ∑ α ⊗ β`.  With it `A` is again a
quasitriangular Hopf algebra, whose representations are braided by the inverse braiding.

Convention: the inverse is `Ring.inverse`, which is `0` when `R` is not invertible; a universal R-matrix is invertible.

See more: egno-tensor-categories p.215 -/
noncomputable def reverseRMatrix (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (R : A ⊗[k] A) : A ⊗[k] A :=
  Ring.inverse (TensorProduct.comm k A A R)

end Published3
