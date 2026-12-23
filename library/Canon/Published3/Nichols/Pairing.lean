/-
The canonical bilinear form on the tensor algebra of a diagonal braiding.
-/
import Canon.RingTheory.HopfAlgebra.Nichols.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The canonical bilinear form on the tensor algebra of a diagonal braiding

The tensor algebra of a vector space with a symmetric braiding of diagonal type carries a bilinear
form for which the product is dual to the braided coproduct. It is determined by its values at the
pairs of equal basis vectors, and its radical is the ideal of the Nichols algebra.

## Main definition

* `Published3.Nichols.IsCanonicalForm c x B F`: the form `F` has this property.
-/

namespace Published3.Nichols

open TensorAlgebra TensorProduct

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq I]

/-- Let `c` be a braiding of diagonal type on a vector space with the basis `x`, so that
`c (x i ⊗ x j) = q i j x j ⊗ x i`, with `q i j = q j i`. The bilinear form `F = (· | ·)` on the
tensor algebra is the **canonical form** with the values `(x i | x i) = B i`: it has `(1 | 1) = 1`
and `(x i | x j) = 0` for `i ≠ j`, and for the braided coproduct `a ↦ ∑ a₁ ⊗ a₂` it has
`(a | b b') = ∑ (a₁ | b) (a₂ | b')` and `(a a' | b) = ∑ (a | b₁) (a' | b₂)`.

See more: andruskiewitsch-schneider-pointed-hopf p.20; andruskiewitsch-schneider-pointed-hopf p.19
Convention: the basis `x` need not be finite. -/
def IsCanonicalForm (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (x : Module.Basis I k V) (B : I → kˣ)
    (F : LinearMap.BilinForm k (TensorAlgebra k V)) : Prop :=
  (∃ q : I → I → kˣ, (∀ i j, q i j = q j i) ∧
      ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) ∧
    F 1 1 = 1 ∧ (∀ i j, F (ι k (x i)) (ι k (x j)) = if i = j then (B i : k) else 0) ∧
    (∀ a b b', F a (b * b') =
      LinearMap.mul' k k (TensorProduct.map (F.flip b) (F.flip b') (braidedComul c a))) ∧
    ∀ a a' b, F (a * a') b = LinearMap.mul' k k (TensorProduct.map (F a) (F a') (braidedComul c b))

end Published3.Nichols
