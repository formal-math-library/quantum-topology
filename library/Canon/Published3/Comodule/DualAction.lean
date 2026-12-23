/-
The action of linear forms on a coalgebra on its comodules.
-/
import Canon.RingTheory.Coalgebra.Comodule

/-!
# The dual of a coalgebra acts on comodules

The linear forms on a coalgebra `C` form an algebra under convolution, and every right comodule over
`C` is a left module over it.

## Main definition

* `Published3.comoduleDualAction`: the action of a linear form on a comodule.
-/

noncomputable section

open TensorProduct

namespace Published3

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- The **action of a linear form** `f` on a coalgebra `C` on a right comodule `M` over `C`: a
vector with the coaction `∑ mᵢ ⊗ cᵢ` is sent to `∑ f(cᵢ) mᵢ`.  With these actions `M` is a left
module over the algebra `C*` of linear forms, whose product is the convolution
`(f * g)(c) = ∑ f(c₁) g(c₂)`.

See more: egno-tensor-categories p.29 -/
def comoduleDualAction (P : RightComodule R C M) (f : Module.Dual R C) : Module.End R M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ f.lTensor M ∘ₗ P.coact

end Published3
