import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Compression of a multiplier to a subspace

For a closed subspace `K` of `H` with orthogonal projection `P`, the compression of a multiplier
`v` of `K(H) ⊗ A` is `(P ⊗ 1) v (P ⊗ 1)` seen as a multiplier of `K(K) ⊗ A`.

## Main definitions

* `StandardForms.CompactQuantumGroup.IsCompression v K w`: `w` is the compression of `v` to `K`.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The multiplier `w` of `K(K) ⊗ A` is the compression of the multiplier `v` of `K(H) ⊗ A` to the
closed subspace `K`, that is `(P ⊗ 1) v (P ⊗ 1)` seen on `K` for the orthogonal projection `P` onto
`K`: at every two vectors of `K` it has the same coefficient as `v`.

See more: bdv-ergodic-coactions-with p.6
Convention: as w and (P ⊗ 1) v (P ⊗ 1) act on different spaces, their equality is read on matrix coefficients, which determine w; K need not be invariant under v, so the compression of a unitary need not be unitary. -/
def IsCompression (v : 𝓜(ℂ, compactTensor H A)) (K : Submodule ℂ H) [CompleteSpace K]
    (w : 𝓜(ℂ, compactTensor K A)) : Prop :=
  ∀ (ξ η : K) (c : A), IsMatrixCoefficient w ξ η c ↔ IsMatrixCoefficient v (ξ : H) (η : H) c

end StandardForms.CompactQuantumGroup

end
