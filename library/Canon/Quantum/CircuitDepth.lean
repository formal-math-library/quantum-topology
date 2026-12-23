import Canon.Quantum.Entropy
import Canon.Quantum.LocalOperator
import Canon.Quantum.QubitSpace
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.ENat.Lattice

/-!
# Circuit depth of mixed states

A circuit of two-qubit gates is a product of layers, each applying unitary gates to disjoint sets
of one or two qubits, with any pairing of the qubits allowed. A mixed state on some qubits has
depth at most `d` when it is what remains of the output of a circuit of depth `d` on these qubits
and some ancillas, all started in `|0⟩`, after the ancillas are discarded.

## Main definitions

* `Quantum.IsTwoQubitCircuit`: the circuits of two-qubit gates of a given depth.
* `Quantum.IsPreparableInDepth`: the states that such circuits prepare.
* `Quantum.circuitDepth`: the least depth of a circuit that prepares a state.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One layer of gates: a product of unitary operators, each supported on at most two qubits, on
pairwise disjoint sets of qubits, so that the product is their tensor product. -/
def IsTwoQubitLayer (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : Prop :=
  ∃ (m : ℕ) (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (A : Fin m → Finset ι),
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (∀ i, (A i).card ≤ 2) ∧
      (∀ i, SupportedOn (A i) (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
      U = (List.ofFn g).prod

/-- The unitary operator `U` is a circuit of depth `d` of two-qubit gates: a product
`L_d ⋯ L_1` of `d` layers, `L_1` acting first, each layer being a tensor product of arbitrary
unitaries on pairwise disjoint sets of at most two qubits. Any two qubits may share a gate.

See more: standard textbooks
Convention: a layer may be the identity, so the depth is an upper bound; there is no geometric restriction on the gates. -/
def IsTwoQubitCircuit (d : ℕ) (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : Prop :=
  ∃ L : Fin d → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
    (∀ j, IsTwoQubitLayer (L j)) ∧ U = (List.ofFn L).reverse.prod

/-- The matrix `ρ` on the qubits `ι` can be prepared in depth `d`: for some number `a` of ancillas
and some circuit `U` of two-qubit gates of depth `d` on the qubits `ι` and the ancillas, it is the
reduced density matrix of the state `U |0…0⟩` on the qubits `ι`, the ancillas being traced out. A
bit string `x` on `ι` is read as the configuration that gives the qubit `i` the bit `x i`.

See more: standard textbooks
Convention: any number of ancillas, each starting in `|0⟩`. -/
def IsPreparableInDepth (d : ℕ) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  ∃ (a : ℕ) (U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))),
    IsTwoQubitCircuit d U ∧
      ρ = (reducedState (L := fun _ => ZMod 2) (Finset.univ.map Function.Embedding.inl)
          ((U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))
            (EuclideanSpace.single 0 1))).submatrix
        (fun x q => Sum.elim x 0 q.1) (fun x q => Sum.elim x 0 q.1)

/-- The circuit depth of a state: the least `d` such that it can be prepared in depth `d`.

See more: abn-nlts-hamiltonians-good p.3
Convention: circuit complexity is the least depth of a circuit of one- and two-qubit gates with ancillas; the depth is `⊤` for a matrix that no circuit prepares. -/
noncomputable def circuitDepth (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : IsPreparableInDepth d ρ), (d : ℕ∞)

end Quantum
