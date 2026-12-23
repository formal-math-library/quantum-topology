/-
The exchange of raising and lowering currents in quantum loop algebras.
-/
import Canon.Lemmas.Links2.QuantumLoop.Swap

/-!
# The exchange of raising and lowering currents

## Main definitions

* `Published2.QuantumLoop.swapEquiv C q`: the isomorphism of the quantum loop algebras with the
  parameters `q⁻¹` and `q` that exchanges the currents `x^+_i` and `x^-_i`.
-/

namespace Published2.QuantumLoop

open QuantumGroup QuantumGroup.QuantumAffine

/-- The isomorphism from the quantum loop algebra with the parameter `q⁻¹` to that with the
parameter `q` that exchanges the raising and the lowering currents: it takes `x^±_{i,r}` to
`x^∓_{i,r}` and `φ^±_{i,n}` to `φ^±_{i,n}`.  On the finite quantum group it exchanges `E_i` and
`F_i` and fixes `K_i`: it is the composite of the bar involution and the Chevalley involution.  A
module over the quantum loop algebra with the parameter `q` becomes one for `q⁻¹` along it.

See more: standard textbooks -/
noncomputable def swapEquiv {I : Type} (C : CartanDatum I) (q : ℂˣ) :
    QuantumLoop C q⁻¹ ≃ₐ[ℂ] QuantumLoop C q :=
  AlgEquiv.ofAlgHom (swapHom C (inv_mul_cancel q)) (swapHom C (mul_inv_cancel q))
    (swapHom_comp C _ _) (swapHom_comp C _ _)

end Published2.QuantumLoop
