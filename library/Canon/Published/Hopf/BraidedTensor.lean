/-
The product of the braided tensor product of two module algebras over a quasitriangular Hopf
algebra.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.Hopf.RepBraiding

/-!
# The braided tensor product of two module algebras

Let `(H, R)` be a quasitriangular Hopf algebra, with `R = ∑ α ⊗ β`, and let `A` and `B` be module
algebras over `H`. The modules over `H` form a braided category, with the braiding
`c(v ⊗ w) = ∑ β w ⊗ α v`, and `A` and `B` are algebras in it. So `A ⊗ B` is an algebra too, but
not with the usual product of a tensor product of algebras: a factor of `B` passes a factor of `A`
by the braiding.

For `A = B = H` with the adjoint action this is the algebra in which the comultiplication of the
transmuted Hopf algebra takes its values.

## Main definitions

* `Published.Hopf.braidedTensorMul R M N`: the product of `A ⊗ B`, as a bilinear map.
-/

namespace Published.Hopf

open TensorProduct

variable {k H A B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B]

/-- The product of the *braided tensor product* of two module algebras `A` and `B` over a
quasitriangular Hopf algebra `(H, R)`: the bilinear map `(m_A ⊗ m_B) ∘ (id ⊗ c ⊗ id)` on `A ⊗ B`,
where `c : B ⊗ A → A ⊗ B` is the braiding of the category of `H`-modules. For `R = ∑ α ⊗ β` it is
`(a ⊗ b) (a' ⊗ b') = ∑ a (β a') ⊗ (α b) b'`.

Convention: `R` may be any element of `H ⊗ H`. For a universal R-matrix the product is associative with unit `1 ⊗ 1`; the inverse braiding is obtained from the inverse of the flip of `R`.

See more: standard textbooks -/
noncomputable def braidedTensorMul (R : H ⊗[k] H) (M : Bialgebra.ModuleAlgebra k H A)
    (N : Bialgebra.ModuleAlgebra k H B) : A ⊗[k] B →ₗ[k] A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  TensorProduct.curry <|
    TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B) ∘ₗ
      (TensorProduct.tensorTensorTensorAssoc k A A B B).symm.toLinearMap ∘ₗ
        ((_root_.Hopf.braidMap R N.act M.act).lTensor A).rTensor B ∘ₗ
          (TensorProduct.tensorTensorTensorAssoc k A B A B).toLinearMap

end Published.Hopf
