import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Invariant subspaces of a corepresentation

Let `v` be a unitary corepresentation of `(A, Δ)` on a Hilbert space `H` and `P` the orthogonal
projection onto a closed subspace `K`.  The subspace is invariant when `P ⊗ 1` commutes with `v`;
then `v` restricts to a unitary corepresentation on `K`, which is irreducible when `K` is minimal.

## Main definitions

* `IsInvariant v K`: `(P ⊗ 1) v = v (P ⊗ 1)`.
* `IsMinimalInvariant v K`: `K` is invariant, not zero, and contains no other such subspace.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The closed subspace `K` of `H` is invariant under the multiplier `v` of `K(H) ⊗ A` when the
orthogonal projection onto `K` is an intertwiner of `v` with itself.

See more: standard textbooks
Convention: the orthogonal complement of K is then invariant too; for a unitary corepresentation of a compact quantum group this is no further condition. -/
def IsInvariant (v : 𝓜(ℂ, compactTensor H A)) (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    Prop :=
  IsIntertwiner v v K.starProjection

/-- The closed subspace `K` of `H` is minimal among the nonzero invariant subspaces of the
multiplier `v` of `K(H) ⊗ A`.  For a unitary corepresentation `v` these are the subspaces on which
`v` restricts to an irreducible one.

See more: standard textbooks -/
def IsMinimalInvariant (v : 𝓜(ℂ, compactTensor H A)) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : Prop :=
  IsInvariant v K ∧ K ≠ ⊥ ∧
    ∀ (L : Submodule ℂ H) [L.HasOrthogonalProjection], L ≤ K → IsInvariant v L → L = ⊥ ∨ L = K

end Published.CompactQuantumGroup

end
