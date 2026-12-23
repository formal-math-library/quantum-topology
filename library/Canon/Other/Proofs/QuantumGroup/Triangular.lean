import Canon.Other.Proofs.QuantumGroup.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The multiplication map of the triangular decomposition
-/

noncomputable section

open scoped TensorProduct

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]
  {k : Type*} [Field k] (R : RootDatum D X) (q : kˣ)

/-- The linear map `U⁻ ⊗ U⁰ ⊗ U⁺ → U` that multiplies the three factors in this order:
`x ⊗ y ⊗ z ↦ x * y * z`.




-/
def triangularMultiplication :
    (negativePart R q ⊗[k] zeroPart R q) ⊗[k] positivePart R q →ₗ[k] QuantumGroup R q :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map
    (LinearMap.mul' k _ ∘ₗ
      TensorProduct.map (negativePart R q).val.toLinearMap (zeroPart R q).val.toLinearMap)
    (positivePart R q).val.toLinearMap

end Canon.QuantumGroup

end
