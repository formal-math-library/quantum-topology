/-
The transposed representation of a quantum group.
-/
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Published3.QuantumGroup.Symmetries
import Mathlib.Data.Matrix.Basic

/-!
# The transposed representation

The quantum group `U` with the generators `E_i`, `F_i` and `K_μ` has an antiautomorphism that
exchanges `E_i` and `F_i` and fixes the `K_μ`.  Through it the dual space of a representation is a
representation with the same weights.

## Main definition

* `Published3.QuantumGroup.transposedRep`: this representation, by matrices.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **transposed representation** of a representation `ρ` of the quantum group `U` by matrices:
`x ↦ ρ (τ x)ᵀ`, where `τ` is the antiautomorphism of `U` with `τ (E_i) = F_i`, `τ (F_i) = E_i` and
`τ (K_μ) = K_μ`, the product of the Chevalley involution and of the antiinvolution `σ`.  So `E_i`,
`F_i` and `K_μ` act by the transposes of the matrices of `F_i`, `E_i` and `K_μ`.

See more: standard textbooks -/
def transposedRep {k : Type*} [Field k] {q : kˣ} {I Λ : Type*} [AddCommGroup Λ]
    {C : CartanDatum I} {R : LatticeDatum C Λ} {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Uq k q R →ₐ[k] Matrix n n k) : Uq k q R →ₐ[k] Matrix n n k :=
  AlgHom.ofLinearMap ((Matrix.transposeLinearEquiv n n k k).toLinearMap ∘ₗ ρ.toLinearMap ∘ₗ
      sigma k q R ∘ₗ (chevalleyInvolution k q R).toLinearMap)
    (by simp [sigma]) fun x y => by simp [sigma, Uq.sigma_mul]

end Published3.QuantumGroup

end
