/-
The quasi-local algebra of a quantum lattice system, its limit states and its ground states.
-/
import Canon.Analysis.CStarAlgebra.State
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Quasi-local algebras

The algebras of the finite volumes of a quantum lattice system include in one another by
`A ↦ A ⊗ 1`, and the quasi-local algebra is the completion of their union. It is described here by
its universal data: compatible embeddings of the local algebras with dense union.

## Main definitions

* `Quantum.Lattice.IsQuasiLocalAlgebra d ι`: the embeddings `ι` make a quasi-local algebra.
* `Quantum.Lattice.limitStates`: the limits of states of the spectral subspaces of finite volumes.
* `Quantum.Lattice.IsGroundState`: the ground states of an interaction in infinite volume.
-/

open Filter Topology ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]

/-- The embeddings `ι` present `A` as the quasi-local algebra of the local spaces `ℂ ^ d x`: they
are injective unital star homomorphisms of the local algebras, compatible with `a ↦ a ⊗ 1`, and
their images have dense union.

See more: bmns-automorphic-equivalence-within p.23
Convention: the completion of the union of the local algebras is described up to isomorphism by these properties, an injective star homomorphism of C*-algebras preserving norms; all local spaces are finite-dimensional and in use not zero. -/
structure IsQuasiLocalAlgebra (d : V → ℕ) (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) : Prop where
  injective : ∀ X, Function.Injective (ι X)
  apply_includeOp : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X),
    ι Λ (includeOp h a) = ι X a
  dense : Dense (⋃ X, Set.range (ι X))

/-- The limit points, along the volumes `Λ n`, of the states of the Hamiltonian of `Φ` with
energy in `I n`: the functionals on the quasi-local algebra that are pointwise limits of states
`η k` of value one on the spectral projection of `H_{Λ (n k)}` on `I (n k)`, for indices `n k`
tending to infinity.

See more: bmns-automorphic-equivalence-within p.30
Convention: a mixture of eigenstates with energy in the interval is read as any state of value one on the spectral projection, extended to the whole algebra; the set of energies may vary with the volume; weak-* limit points are taken along sequences, as in the source, the same thing over countably many sites. -/
def limitStates {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (_hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : ℕ → Finset V) (I : ℕ → Set ℝ) :
    Set (A →ₗ[ℂ] ℂ) :=
  {ω | ∃ (n : ℕ → ℕ) (η : ℕ → A →ₗ[ℂ] ℂ), Tendsto n atTop atTop ∧
    (∀ k, CStarAlgebra.IsState (η k) ∧ η k (ι (Λ (n k))
      (SpectralFlow.spectralProjection (volumeHamiltonian Φ (Λ (n k))) (I (n k)))) = 1) ∧
    ∀ a, Tendsto (fun k => η k a) atTop (𝓝 (ω a))}

/-- The state `ω` is a ground state of the interaction `Φ` on the quasi-local algebra of the
embeddings `ι`: the terms are self-adjoint, and for every local `a` the commutators `[H_Λ, a]`
converge along the finite volumes to an element `δ a` with `ω (a* δ a)` real and at least `0`.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Definition
3.4.1, Theorem 3.4.3)
Convention: `δ` is `-i` times the derivation of the dynamics, read on local elements as the norm limit of the finite-volume commutators; `atTop` orders the volumes by inclusion; an interaction without these limits has no ground states, and neither has a family of maps that gives no quasi-local algebra. -/
structure IsGroundState (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (ω : A →ₗ[ℂ] ℂ) : Prop where
  isQuasiLocalAlgebra : IsQuasiLocalAlgebra d ι
  isState : CStarAlgebra.IsState ω
  isSelfAdjoint : ∀ X, IsSelfAdjoint (Φ X)
  nonneg : ∀ (X : Finset V) (a : VolumeOp d X), ∃ b,
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 b) ∧ 0 ≤ ω (star (ι X a) * b)

end Quantum.Lattice
