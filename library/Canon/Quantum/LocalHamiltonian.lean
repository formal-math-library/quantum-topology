import Canon.Quantum.GraphLocal

/-!
# Local Hamiltonians of a many-body quantum system on a graph

A many-body quantum system on a graph `Γ` has a finite family of sites, each a vertex or an edge
of `Γ`, with the local space `ℂ ^ L i` at the site `i`; its Hilbert space
`EuclideanSpace ℂ (∀ i, L i)` is the tensor product of the local spaces. Its Hamiltonian is
`k`-local when it is a sum of `k`-local operators, each of which acts only on the tensor factors
of the sites in a disk of radius `k` about some vertex (`Quantum.IsGraphLocal`). The summands
may act on different disks, and their sum need not be a `k`-local operator.

## Main definitions

* `Quantum.IsLocalHamiltonian`: the `k`-local Hamiltonians.
-/

namespace Quantum

variable {V : Type*} (Γ : SimpleGraph V) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : ι → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- The Hamiltonian `H` of a many-body quantum system on the graph `Γ` is `k`-local: it is the
sum `∑ j, h j` of finitely many operators `h j` on the Hilbert space of the system, each of them
a `k`-local operator. The system has the finite set `L i` of basis states at the site `pos i`, a
vertex or an edge of `Γ`, and its Hilbert space `EuclideanSpace ℂ (∀ i, L i)` is the tensor
product of the local spaces `ℂ ^ L i`. An operator is `k`-local (`Quantum.IsGraphLocal`) when it
is `A ⊗ Id` for an operator `A` on the tensor factors of the sites in the disk of radius `k`
about some vertex, in the metric in which every edge has length `1`. The vertex may change from
one summand to the next, so that `H` itself need not be a `k`-local operator.

See more: rowell-wang-math-tqc p.27
See more: rowell-wang-math-tqc p.26
See more: rowell-wang-math-tqc p.27
Convention: the sum is finite and may be empty; `H` may be any operator of the system, the source's Hamiltonian being a Hermitian one; `k = 0` is allowed, the source taking `k > 0`; the sites, the local spaces and the disks are those of `Quantum.IsGraphLocal`. -/
def IsLocalHamiltonian (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ)
    (H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) : Prop :=
  ∃ (n : ℕ) (h : Fin n → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)),
    (∀ j, IsGraphLocal Γ pos k (h j)) ∧ H = ∑ j, h j

end Quantum
