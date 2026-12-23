import Canon.Quantum.LocalOperator
import Canon.Quantum.PauliString
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.InformationTheory.Hamming

/-!
# Local Hamiltonians and stabilizer Hamiltonians of qubits

A `k`-local Hamiltonian of qubits is a sum of finitely many bounded terms, each acting on at most
`k` qubits, wherever they lie. The stabilizer Hamiltonians of CSS type are those whose terms are
the projections `(1 - g) / 2` for commuting checks `g` of `X` or `Z` type with a common fixed
state.

## Main definitions

* `Quantum.IsQubitLocalHamiltonian`: the `k`-local Hamiltonians with `m` terms.
* `Quantum.IsStabilizerHamiltonian`: the stabilizer Hamiltonians of `X` and `Z` checks.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `H` is a `k`-local Hamiltonian with `m` terms: it is a sum of `m` Hermitian
operators `h` with `0 ≤ h ≤ 1`, each acting as the identity outside some set of at most `k` qubits.
For `m = 0` it is the zero operator, the empty sum.

See more: abn-nlts-hamiltonians-good p.3
Convention: the particles are qubits, the terms are normalised to `0 ≤ h ≤ 1`, and locality asks nothing of the positions of the qubits. -/
def IsQubitLocalHamiltonian (k m : ℕ)
    (H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) : Prop :=
  ∃ h : Fin m → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
    (∀ j, (h j).IsPositive ∧ (1 - h j).IsPositive ∧
      ∃ S : Finset ι, S.card ≤ k ∧ SupportedOn S (h j)) ∧
    H = ∑ j, h j

/-- The operator `H` is a stabilizer Hamiltonian of locality `k` with `m` terms: it is the sum of
the `(1 - g) / 2` over `m` checks `g`, each a product of `σˣ` or a product of `σᶻ` over at most
`k` qubits, which commute pairwise and have a common nonzero fixed vector, the zero-energy ground
state.

See more: abn-nlts-hamiltonians-good p.4
Convention: only checks of `X` or `Z` type with sign `+1`, as in the Hamiltonian of a CSS code; a check may be repeated or trivial. -/
def IsStabilizerHamiltonian (k m : ℕ)
    (H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) : Prop :=
  ∃ g : Fin m → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
    (∀ j, ∃ c : ι → ZMod 2, hammingNorm c ≤ k ∧ (g j = pauliXString c ∨ g j = pauliZString c)) ∧
    (∀ i j, Commute (g i) (g j)) ∧
    (∃ ψ : EuclideanSpace ℂ (ι → ZMod 2), ψ ≠ 0 ∧ ∀ j, g j ψ = ψ) ∧
    H = ∑ j, (2⁻¹ : ℂ) • (1 - g j)

end Quantum
