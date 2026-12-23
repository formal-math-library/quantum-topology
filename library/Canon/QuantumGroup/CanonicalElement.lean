/-
The canonical element of Lusztig's form on a weight space of `f`.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.WeightForm
import Mathlib.LinearAlgebra.Contraction

/-!
# The canonical element of Lusztig's form

Lusztig's form is nondegenerate on each weight space `f_ν` of `f`, which has finite dimension.
The canonical element of `f_ν` is `∑ b* ⊗ b` in `f ⊗ f`, for any basis `b` of `f_ν` with dual
basis `b*`.  It is the coefficient of the quasi-R-matrix in weight `ν`.

## Main definition

* `QuantumGroup.LusztigAlgebraB.canonicalElement C ν`: the canonical element of `f_ν`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The canonical element of Lusztig's form on the weight space `f_ν`, in `f ⊗ f`: the sum of
the `b* ⊗ b` over a basis `b` of `f_ν`, with `b*` the dual basis for the form.  It is the image
of the identity of `f_ν` under `End (f_ν) ≃ f_ν* ⊗ f_ν ≃ f_ν ⊗ f_ν → f ⊗ f`, the second
isomorphism by the form, which is nondegenerate on `f_ν`. -/
noncomputable def canonicalElement (ν : I →₀ ℕ) :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  TensorProduct.map
    ((weightSpace C ν).subtype ∘ₗ
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap)
    (weightSpace C ν).subtype
    ((dualTensorHomEquiv (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν)).symm LinearMap.id)

end LusztigAlgebraB

end QuantumGroup
