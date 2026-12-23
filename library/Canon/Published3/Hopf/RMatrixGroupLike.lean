/-
The group-like element that a universal R-matrix makes of a character of a Hopf algebra.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The group-like element of a character

Let `A` be a Hopf algebra with universal R-matrix `R = ∑ xᵢ ⊗ yᵢ`.  A character `α` of `A`, which is
a group-like element of the dual, gives the group-like element `Published3.rMatrixGroupLike R α = ∑
α(yᵢ) xᵢ` of `A`.
-/

namespace Published3

open TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The element `g_α = ∑ α(yᵢ) xᵢ` of a Hopf algebra `A` with R-matrix `R = ∑ xᵢ ⊗ yᵢ`, for a
character `α` of `A`.  In the source `α` is the distinguished group-like element of the dual.

See more: szl-ribbon-elements-drinfeld p.7
Convention: α is any homomorphism of algebras from A to the ground ring; g_α is group-like if R is a universal R-matrix, and its inverse belongs to the character α ∘ S. -/
noncomputable def rMatrixGroupLike (R : A ⊗[k] A) (α : A →ₐ[k] k) : A :=
  TensorProduct.rid k A (α.toLinearMap.lTensor A R)

end Published3
