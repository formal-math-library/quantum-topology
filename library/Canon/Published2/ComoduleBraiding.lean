import Canon.Comodule.Basic
import Canon.RingTheory.Bialgebra.Coquasitriangular

/-!
# The R-matrix and the monodromy of two comodules

A coquasitriangular form `r` on a bialgebra makes its comodules a braided category.  The braiding of
two comodules is an operator on their tensor product, the R-matrix, followed by the exchange of the
factors.

## Main definitions

* `Published2.ComoduleBraiding.rMatrix hr X Y`: the operator `x ⊗ y ↦ ∑ r(x₁, y₁) x₀ ⊗ y₀`.
* `Published2.ComoduleBraiding.monodromy hr X Y`: the double braiding of `X` and `Y`.
-/

open scoped TensorProduct

namespace Published2.ComoduleBraiding

universe u v w

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {r : A →ₗ[k] A →ₗ[k] k}

/-- The **R-matrix** of two right comodules `X` and `Y` over a bialgebra with the coquasitriangular
form `r`: the operator on `X ⊗ Y` that sends `x ⊗ y` to `∑ r(x₁, y₁) x₀ ⊗ y₀`, where `∑ x₀ ⊗ x₁` is
the coaction of `x` and `∑ y₀ ⊗ y₁` that of `y`.

See more: egno-tensor-categories p.218
Convention: right comodules; followed by the exchange of the factors it is the braiding of the source, for which `r` is a coquasitriangular form on a bialgebra. -/
noncomputable def rMatrix (_ : HopfAlgebra.IsCoquasitriangular r) (X Y : Comod.{u, v, w} k A) :
    Module.End k (X ⊗[k] Y) :=
  (TensorProduct.rid k (X ⊗[k] Y)).toLinearMap ∘ₗ (TensorProduct.lift r).lTensor (X ⊗[k] Y) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k X A Y A).toLinearMap ∘ₗ
      TensorProduct.map X.coact Y.coact

/-- The **monodromy** of two right comodules `X` and `Y` over a bialgebra with the coquasitriangular
form `r`: the operator on `X ⊗ Y` that is the composite of the braiding `X ⊗ Y → Y ⊗ X` and the
braiding `Y ⊗ X → X ⊗ Y`.

See more: muger-structure-modular-categories p.4 -/
noncomputable def monodromy (hr : HopfAlgebra.IsCoquasitriangular r) (X Y : Comod.{u, v, w} k A) :
    Module.End k (X ⊗[k] Y) :=
  ((TensorProduct.comm k Y X).toLinearMap ∘ₗ rMatrix hr Y X) ∘ₗ
    (TensorProduct.comm k X Y).toLinearMap ∘ₗ rMatrix hr X Y

end Published2.ComoduleBraiding
