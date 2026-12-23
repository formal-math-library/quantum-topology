import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hyperfinite von Neumann algebras

A von Neumann algebra on a Hilbert space `H` is *hyperfinite* when it is the closure, in the weak
operator topology, of the union of an increasing sequence of finite-dimensional `*`-algebras of
operators on `H`.

## Main definition

* `VonNeumannAlgebra.IsHyperfiniteB M`: the predicate, for Mathlib's concrete
  `M : VonNeumannAlgebra H`.

The weak operator topology is the one Mathlib puts on the type `H →WOT[ℂ] H`, a copy of the
bounded operators, so the closure is taken there, after the identification
`ContinuousLinearMapWOT.ofCLM`.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra `M` on `H` is *hyperfinite* when there is an increasing sequence
`A 0 ≤ A 1 ≤ ⋯` of finite-dimensional `*`-subalgebras of the bounded operators on `H` such that
`M` is the closure of the union `⋃ n, A n` in the weak operator topology.

Convention: the increasing family is a sequence indexed by `ℕ`, and each `A n` contains the identity operator of `H`.

See more: banica-principles-operator-algebras p.273 -/
def IsHyperfiniteB (M : VonNeumannAlgebra H) : Prop :=
  ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
    ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)))

end VonNeumannAlgebra
