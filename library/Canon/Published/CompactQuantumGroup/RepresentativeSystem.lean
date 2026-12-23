import Canon.Published.QuantumGroup.CorepresentationFamily

/-!
# Representatives of the irreducible corepresentations of a compact quantum group

One chooses an irreducible unitary corepresentation from every class of equivalent ones.

## Main definitions

* `Published.CompactQuantumGroup.IsRepresentativeSystem Δ u`: the family `u` is such a choice.
-/

noncomputable section

open CompactMatrixQuantumGroup Published.QuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {ι : Type*} {d : ι → ℕ}

/-- The family `u` is a *choice of representatives* for the equivalence classes of the irreducible
unitary corepresentations of `(A, Δ)`: its members are irreducible, no two of them are unitarily
equivalent, and every irreducible corepresentation is unitarily equivalent to a member.

See more: bdv-ergodic-coactions-with p.6
Convention: irreducible corepresentations of a compact quantum group are finite-dimensional, so they are given by matrices in orthonormal bases. -/
structure IsRepresentativeSystem (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A) : Prop extends IsInequivalentIrreducible Δ u where
  /-- Every irreducible unitary corepresentation is equivalent to a member. -/
  exists_isUnitarilyEquivalent : ∀ {m : ℕ} {v : Matrix (Fin m) (Fin m) A},
    IsUnitaryCorepMatrix Δ v → IsIrreducibleMatrix v → ∃ x, IsUnitarilyEquivalent v (u x)

end Published.CompactQuantumGroup

end
