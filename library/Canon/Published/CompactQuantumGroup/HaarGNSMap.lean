import Canon.Analysis.CStarAlgebra.Representation
import Canon.QuantumGroup.Woronowicz

/-!
# The GNS map of the Haar state

The GNS construction for the Haar state `h` of a compact quantum group `(A, Δ)` gives a Hilbert
space `H` and the map `Λ : A → H` with dense range and `⟪Λ a, Λ b⟫ = h (a* b)`.

## Main definitions

* `Published.CompactQuantumGroup.IsHaarGNSMap Δ h Λ`: `Λ` is the GNS map of the Haar state `h`.
-/

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The bounded linear map `Λ` from `A` to the Hilbert space `H` is the GNS map of the Haar state
`h` of `(A, Δ)`: it is `a ↦ π a Ω` for a GNS triple `(H, π, Ω)` of `h`.

See more: bdv-ergodic-coactions-with p.18 -/
def IsHaarGNSMap (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (h : A →ₗ[ℂ] ℂ) (Λ : A →L[ℂ] H) : Prop :=
  CompactMatrixQuantumGroup.IsHaarState Δ h ∧
    ∃ (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple h Ω ∧ ∀ a, Λ a = π a Ω

end Published.CompactQuantumGroup
