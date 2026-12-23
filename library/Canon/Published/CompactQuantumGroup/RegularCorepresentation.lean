import Canon.Lemmas.Links.CompactQuantumGroup.RegularUnitary
import Canon.Published.CompactQuantumGroup.HaarGNSMap

/-!
# The right regular corepresentation of a compact quantum group

Let `Λ : A → H` be the GNS map of the Haar state of a compact quantum group `(A, Δ)`.  The right
regular corepresentation is the unitary `V` in the multipliers of `K(H) ⊗ A` with
`V (Λ a ⊗ 1) = (Λ ⊗ id) (Δ a)`.

## Main definitions

* `regularCorepresentation hΔ hΛ`: the right regular corepresentation `V`.
* `regularCoeff hΔ hΛ ξ η`: its matrix coefficient `⟪ξ, V η⟫`.
-/

noncomputable section

open CompactMatrixQuantumGroup CStarMinTensor MultiplierAlgebra StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}

/-- One multiplier of `K(H) ⊗ A` has the matrix coefficient `(⟪ξ, Λ ·⟫ ⊗ id) (Δ a)` at `ξ` and
`Λ a`. -/
theorem existsUnique_isMatrixCoefficient (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) :
    ∃! V : 𝓜(ℂ, compactTensor H A), ∀ ξ a,
      IsMatrixCoefficient V ξ (Λ a) (leftConv Δ ((innerSL ℂ ξ).comp Λ) a) :=
  let ⟨hh, _, _, hπ, h⟩ := hΛ
  (Links.RegularUnitary.existsUnique_isMatrixCoefficient hΔ hh hπ h).1

/-- The **right regular corepresentation** `V` of a compact quantum group `(A, Δ)` on the space `H`
of the GNS map `Λ` of its Haar state, a unitary in the multipliers of `K(H) ⊗ A`.  It is determined
by `V (Λ a ⊗ 1) = (Λ ⊗ id) (Δ a)`: the matrix coefficient of `V` at `ξ` and `Λ a` is
`(⟪ξ, Λ ·⟫ ⊗ id) (Δ a)`.

See more: bdv-ergodic-coactions-with p.18
See more: banica-principles-operator-algebras p.286 -/
def regularCorepresentation (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) :
    𝓜(ℂ, compactTensor H A) :=
  (existsUnique_isMatrixCoefficient hΔ hΛ).choose

/-- The matrix coefficients `⟪ξ, V η⟫` of the right regular corepresentation `V` of `(A, Δ)` on the
space `H` of the GNS map `Λ` of the Haar state.

See more: bdv-ergodic-coactions-with p.6
See more: bdv-ergodic-coactions-with p.18
See more: banica-principles-operator-algebras p.286
Convention: the coefficient is conjugate linear in ξ. -/
def regularCoeff (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) : H →L⋆[ℂ] H →L[ℂ] A :=
  QuantumCorep.coeff (Λ 1) (regularCorepresentation hΔ hΛ)

end Published.CompactQuantumGroup

end
