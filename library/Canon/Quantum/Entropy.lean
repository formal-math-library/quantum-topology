import Canon.Quantum.PartialTrace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Von Neumann entropy and reduced states

A state of a system of sites is a vector `ψ` of its Hilbert space. Its reduced state on a set `A`
of sites is the partial trace of the operator `|ψ⟩⟨ψ|` over the sites outside `A`. The von Neumann
entropy of such a matrix measures the entanglement between `A` and the other sites.

## Main definitions

* `Quantum.reducedState`: the reduced density matrix of a vector on a set of sites.
* `Quantum.vonNeumannEntropy`: the entropy `-Tr (ρ log ρ)` of a Hermitian matrix.
-/

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The reduced density matrix of the vector `ψ` on the set `A` of sites: the partial trace of
`|ψ⟩⟨ψ|` over the sites outside `A`, as a matrix in the configurations on `A`. For a unit vector it
is positive with trace `1`.

See more: standard textbooks -/
noncomputable def reducedState (A : Finset X) (ψ : EuclideanSpace ℂ (∀ x, L x)) :
    Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ :=
  partialTraceOut A (InnerProductSpace.rankOne ℂ ψ ψ)

/-- The von Neumann entropy `S(ρ) = -Tr (ρ log ρ)` of a Hermitian matrix `ρ`, with the natural
logarithm: the sum, over the eigenvalues `p` counted with multiplicity, of `-p log p`, with
`0 log 0 = 0`.

See more: standard textbooks
Convention: natural logarithm, `0 log 0 = 0`; the source's domain is the density matrices. Off that domain the values are defaults: `0` for a matrix that is not Hermitian, and for a Hermitian matrix that is not a density matrix the same sum over the eigenvalues, with `-p log |p|` at a negative eigenvalue `p`. -/
noncomputable def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

end Quantum
