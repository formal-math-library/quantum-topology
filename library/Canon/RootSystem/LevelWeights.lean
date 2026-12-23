/-
The dominant integral weights of a given level of the Cartan datum of a simple Lie algebra.
-/
import Canon.RootSystem.Alcove

/-!
# Dominant weights of level `K`

For the Cartan datum `C` of a simple Lie algebra with highest root `θ`, and a natural number
`K`, the level, this file defines the set `P_K` of the dominant integral weights `x` of level at
most `K`: those with `0 ≤ (θ, x) ≤ K` in the invariant form in which `(θ, θ) = 2`.  In that
form `(θ, x)` is the pairing `⟨x, θ^∨⟩` of `x` with the coroot of `θ`.

These weights label the integrable highest weight modules of level `K` of the affine Lie algebra
and the simple objects of the fusion category of the quantum group at level `K`.  The condition
`⟨x, θ^∨⟩ ≤ K` is the bound `⟨x + ρ, θ^∨⟩ < K + h^∨` of the alcove of the highest root, for the
dual Coxeter number `h^∨ = ⟨ρ, θ^∨⟩ + 1`.

## Main definitions

* `CartanDatum.levelWeights C K`: the set `P_K`, for weights in fundamental weight coordinates.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The dominant integral weights of level `K` of the Cartan datum of a simple Lie algebra, the
set `P_K`: the dominant weights `x` with `0 ≤ ⟨x, θ^∨⟩ ≤ K`, where `θ` is the highest root and
`⟨x, θ^∨⟩ = 2 (θ, x) / (θ, θ)` is the pairing of `x` with its coroot, which is the product
`(θ, x)` in the invariant form with `(θ, θ) = 2`.  For `sl₂` these are the weights `0, …, K`.

See more: andersen-ueno-rt-from-cft p.22
See more: andersen-ueno-rt-from-cft p.23
See more: andersen-ueno-rt-from-cft p.22
Convention: a weight is the vector of its coordinates `x i = ⟨x, α_i^∨⟩` in the fundamental weights; the level `K` is any natural number, `0` included; the set is empty unless the datum is of finite type and indecomposable, the datum of a simple Lie algebra, since only such a datum has a highest root. -/
def levelWeights (K : ℕ) : Set (I → ℤ) :=
  {x | C.IsFiniteType ∧ C.IsIndecomposable ∧ C.IsDominant x ∧
    0 ≤ C.corootPairing C.highestRoot x ∧ C.corootPairing C.highestRoot x ≤ K}

end CartanDatum

end QuantumGroup
