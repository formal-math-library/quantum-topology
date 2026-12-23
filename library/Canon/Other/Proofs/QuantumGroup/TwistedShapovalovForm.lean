import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor
import Canon.Other.Proofs.QuantumGroup.QuasiRMatrix
import Canon.Other.Proofs.QuantumGroup.ShapovalovForm
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The factorwise form and the iterated quasi-R-matrix

On a tensor product of integrable highest weight modules the factorwise q-Shapovalov form, the
iterated quasi-R-matrix and the form twisted by it, through which the Shapovalov form of the
tensor product is computed.

## Main definitions

* `Canon.QuantumGroup.HighestWeightTensor.factorwiseForm`
* `Canon.QuantumGroup.HighestWeightTensor.iteratedQuasiRMatrix`
* `Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm`
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup.HighestWeightTensor

universe u

variable {I : Type u}

/-- The sesquilinear form `(a, b) ↦ ā b` on the empty product. -/
def emptyForm : ULift.{u} (RatFunc ℚ) →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
    ULift.{u} (RatFunc ℚ) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  LinearMap.mk₂'ₛₗ (barQ : RatFunc ℚ →+* RatFunc ℚ) (RingHom.id _)
    (fun a b => barQ a.down * b.down) (fun a a' b => by simp [add_mul])
    (fun c a b => by simp [mul_assoc]) (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm])

/-- The product of the q-Shapovalov forms of the factors, recursively on their number. -/
def factorwiseAux (D : CartanDatum I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    HighestWeightTensor D n →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
      HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ
  | 0, _ => emptyForm
  | m + 1, n => (LinearMap.compRight (RatFunc ℚ) (LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ))).comp
      (TensorProduct.map₂ (factorwiseAux D (Fin.init n)) (shapovalovForm D (n (Fin.last m))))

/-- The factorwise q-Shapovalov form: on products of vectors it is the product of the q-Shapovalov
forms of the factors, and `(a, b) ↦ ā b` for no factors.

-/
def factorwiseForm (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ) :
    HighestWeightTensor D n →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
      HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  factorwiseAux D n

/-- The `ℓ`-fold quasi-R-matrix `Θ^(ℓ)` as an operator on a product of `ℓ` modules: the identity
for no factors, and for one more the composite of `Θ` between the first `ℓ` factors, acting
through the comultiplication, and the last one, followed by `Θ^(ℓ)` on the first `ℓ`.


-/
def iteratedQuasiRMatrix (D : CartanDatum I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    Module.End (RatFunc ℚ) (HighestWeightTensor D n)
  | 0, _ => LinearMap.id
  | m + 1, n => (snoc D n).toLinearMap ∘ₗ
      (iteratedQuasiRMatrix D (Fin.init n)).rTensor (HighestWeightModule D (n (Fin.last m))) ∘ₗ
      quasiRMatrixAction (action D (Fin.init n)) (n (Fin.last m)) ∘ₗ (snoc D n).symm.toLinearMap

/-- The form `(v, w) ↦ ⟨v, Θ^(ℓ) w⟩_Ш`, the factorwise q-Shapovalov form twisted by the `ℓ`-fold
quasi-R-matrix in its linear argument. -/
def quasiRTwistedForm (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ) :
    HighestWeightTensor D n →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
      HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (LinearMap.lcomp (RatFunc ℚ) (RatFunc ℚ) (iteratedQuasiRMatrix D n)).comp (factorwiseForm D n)

end Canon.QuantumGroup.HighestWeightTensor

end
