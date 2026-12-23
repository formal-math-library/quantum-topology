import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Irreducible corepresentations on Hilbert spaces

A unitary corepresentation is irreducible when its space is not zero and its intertwiners with
itself are the scalars.

## Main definitions

* `StandardForms.CompactQuantumGroup.IsIrreducibleCorepresentation v`.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A multiplier `v` of `K(H) ⊗ A` is irreducible when `H` is not zero and `Mor(v, v) = ℂ 1`:
every self-intertwiner of `v` is a multiple of the identity.

See more: bdv-ergodic-coactions-with p.6
Convention: the zero-dimensional corepresentation is not irreducible; the predicate is used for unitary corepresentations, where it is the source's. -/
def IsIrreducibleCorepresentation (v : 𝓜(ℂ, compactTensor H A)) : Prop :=
  Nontrivial H ∧ ∀ S : H →L[ℂ] H, IsIntertwiner v v S → ∃ c : ℂ, S = c • 1

end StandardForms.CompactQuantumGroup

end
