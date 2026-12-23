import Canon.Analysis.CStarAlgebra.CompactTensor

/-!
# Unitary corepresentations on arbitrary Hilbert spaces

A unitary corepresentation of `(A, Δ)` on a Hilbert space `H` is a unitary multiplier `v` of
`K(H) ⊗ A` with `(id ⊗ Δ) v = v₁₂ v₁₃`.

## Main definitions

* `CompactMatrixQuantumGroup.IsUnitaryCorepresentation Δ v`: the defining property.
* `CompactMatrixQuantumGroup.IsMatrixCoefficient v ξ η c`: `c` is the coefficient `⟪ξ, v η⟫`.
* `CompactMatrixQuantumGroup.IsIntertwiner v w S`: `(S ⊗ 1) v = w (S ⊗ 1)`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor

universe u

namespace CompactMatrixQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A unitary corepresentation of `(A, Δ)` on `H`: a unitary `v` in the multiplier algebra of
`K(H) ⊗ A` whose image under `id ⊗ Δ` is `v₁₂ v₁₃`, these being its images under the extensions
of `id ⊗ (a ↦ a ⊗ 1)` and `id ⊗ (a ↦ 1 ⊗ a)`.

See more: bdv-ergodic-coactions-with p.5
Convention: K(H) ⊗ A ⊗ A is read as K(H) ⊗ (A ⊗ A), and the extensions to multipliers by their defining property. -/
def IsUnitaryCorepresentation (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (v : 𝓜(ℂ, compactTensor H A)) : Prop :=
  v ∈ unitary (𝓜(ℂ, compactTensor H A)) ∧
    ∃ v₁₂ v₁₃ : 𝓜(ℂ, compactTensor H (CStarMinTensor A A)),
      IsMultiplierExtension (CStarMinTensor.inl A A) v v₁₂ ∧
      IsMultiplierExtension (CStarMinTensor.inr A A) v v₁₃ ∧
      IsMultiplierExtension Δ v (v₁₂ * v₁₃)

/-- The element `c` of `A` is the matrix coefficient `⟪ξ, v η⟫` of a multiplier `v` of `K(H) ⊗ A`:
`(|e⟩⟨ξ| ⊗ 1) v (|η⟩⟨e| ⊗ 1) = |e⟩⟨e| ⊗ c` for every `e`, and `c` is `0` when `ξ` is, which
follows from the first condition except on the zero space.

See more: bdv-ergodic-coactions-with p.6
Convention: the coefficient is conjugate linear in ξ and linear in η. -/
def IsMatrixCoefficient (v : 𝓜(ℂ, compactTensor H A)) (ξ η : H) (c : A) : Prop :=
  (∀ e : H, rankOneTmul e ξ 1 * v.fst (rankOneTmul η e 1) = rankOneTmul e e c) ∧
    (ξ = 0 → c = 0)

/-- A bounded operator `S : H → K` belongs to `Mor(v, w)`, the intertwiners of the multipliers `v`
of `K(H) ⊗ A` and `w` of `K(K) ⊗ A`, when `(S ⊗ 1) v = w (S ⊗ 1)`: both sides have the same
coefficient at all `ξ` in `K` and `η` in `H`, namely that of `v` at `S* ξ`, `η` and that of `w` at
`ξ`, `S η`.

See more: bdv-ergodic-coactions-with p.6
Convention: as the two sides act between different spaces, their equality is read on matrix coefficients, which determine them. -/
def IsIntertwiner {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : 𝓜(ℂ, compactTensor H A)) (w : 𝓜(ℂ, compactTensor K A)) (S : H →L[ℂ] K) : Prop :=
  ∀ (ξ : K) (η : H) (c : A),
    IsMatrixCoefficient v (ContinuousLinearMap.adjoint S ξ) η c ↔ IsMatrixCoefficient w ξ (S η) c

end CompactMatrixQuantumGroup

end
