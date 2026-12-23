import Canon.Quantum.LocalOperator
import Canon.Quantum.QubitSpace
import Mathlib.Algebra.Star.Unitary

/-!
# Circuits of bounded depth and range

A circuit is a product of layers, each of which applies unitary gates to pairwise disjoint sets of
qubits at the same time. Its depth is the number of layers, and the range of a gate is the diameter
of the set of qubits that it acts on, measured by a distance between the qubits.

## Main definitions

* `Quantum.IsCircuitLayer`: one layer of gates of bounded range.
* `Quantum.IsLocalCircuit`: the circuits of bounded depth and range.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One layer of a circuit whose gates have range at most `w`: a product of unitary operators, each
supported on a set of qubits of diameter at most `w`, these sets being pairwise disjoint, so that
the factors commute and the product is their tensor product. -/
def IsCircuitLayer (dist : ι → ι → ℕ) (w : ℕ)
    (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : Prop :=
  ∃ (m : ℕ) (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (A : Fin m → Finset ι),
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, SupportedOn (A i) (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
      (∀ i, ∀ a ∈ A i, ∀ b ∈ A i, dist a b ≤ w) ∧
      U = (List.ofFn g).prod

/-- The unitary operator `U` on a register of qubits is implemented by a circuit of depth `t` with
gates of range `w`, for the function `dist` that gives the distance between two qubits: it is a
product `U = V_t ⋯ V_1` of `t` layers, the layer `V_1` acting first, each layer being a tensor
product of unitary operators that act on pairwise disjoint sets of qubits of diameter at most `w`.
A layer may be the identity, so a circuit of smaller depth counts, and so do gates of smaller range.

See more: bravyi-konig-classification-topologically-protected p.3
Convention: depth and range are upper bounds; the gates are any unitary operators; the range of a gate is the largest distance between two of the qubits of a set that it acts on. -/
def IsLocalCircuit (dist : ι → ι → ℕ) (w t : ℕ)
    (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : Prop :=
  ∃ V : Fin t → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
    (∀ j, IsCircuitLayer dist w (V j)) ∧ U = (List.ofFn V).reverse.prod

end Quantum
