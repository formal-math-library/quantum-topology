/-
The lowering operators on a tensor product of integrable modules, through the coproduct.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Operators on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: one factor, and `F_i` on the first factors

The tensor product of the integrable highest weight modules `V(λ_m)`, `m : Fin l`, is
`⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)`.  These are auxiliary constructions for the
quasi-R-matrix.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.factorEnd C lam m`: the operator of the tensor product
given by
  an operator of the factor `V(λ_m)` and the identity on the other factors.
* `QuantumGroup.IntegrableModule.RootForm.lowerGen C lam r i`: the generator `F_i` on the first `r`
  factors, through the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and the identity on the others.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` that applies an operator `g` of `V(λ_m)` to the factor
`m` and the identity to the other factors; it is linear in `g`. -/
noncomputable def factorEnd (m : Fin l) :
    Module.End (RatFunc ℚ) (Carrier C (lam m)) →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  (PiTensorProduct.mapMultilinear (RatFunc ℚ) (fun m : Fin l => Carrier C (lam m))
    (fun m : Fin l => Carrier C (lam m))).toLinearMap (fun _ => LinearMap.id) m

/-- The generator `F_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, through the iterated
coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and the identity on the other factors: it is `0` for
`r = 0`, and passing from `r` to `r + 1` factors composes the operator with `K_i⁻¹` on the new
factor and adds `F_i` on the new factor.  For `r ≥ l` it is `F_i` on the whole tensor product. -/
noncomputable def lowerGen :
    ℕ → I → Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m))
  | 0, _ => 0
  | r + 1, i =>
    if h : r < l then
      lowerGen r i * factorEnd C lam ⟨r, h⟩ (opKInv C (lam ⟨r, h⟩) i) +
        factorEnd C lam ⟨r, h⟩ (opF C (lam ⟨r, h⟩) i)
    else lowerGen r i

end IntegrableModule.RootForm

end QuantumGroup
