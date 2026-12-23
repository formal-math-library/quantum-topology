import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# The Hilbert space of a register of qubits

A qubit is the Hilbert space `ℂ²` with its preferred basis `|0⟩, |1⟩`. A register of qubits, one
for each element of a finite type `ι`, has the tensor product of these spaces as its Hilbert
space. Its product basis is indexed by the bit strings `x : ι → ZMod 2`, so the space is written
as the space of the coefficient functions on the bit strings.

## Main definitions

* `Quantum.QubitSpace`: the Hilbert space of the register of qubits indexed by `ι`.
-/

namespace Quantum

/-- The Hilbert space of a register of qubits indexed by a finite type `ι`, one qubit for each
`i : ι`: the tensor product of one copy of `ℂ²` for each `i`, written in its product basis. A bit
string `x : ι → ZMod 2` is a basis state, and a vector is the function of its coefficients on the
bit strings, with the inner product for which the basis states are orthonormal. For `n` qubits
the dimension is `2 ^ n`. When the qubits sit on the edges of a graph or of a cell decomposition
of a surface, `ι` is the set of edges and the basis states are the labellings of the edges by
`0` and `1`.

See more: rowell-wang-math-tqc p.21 ; rowell-wang-math-tqc p.2 ; rowell-wang-math-tqc p.26
Convention: the qubits are indexed by any finite type, `n` qubits being the case `Fin n`; the factor of each qubit has its preferred basis labelled by `ZMod 2`; a vector is given by its coefficients in the basis of bit strings. -/
abbrev QubitSpace (ι : Type*) [Fintype ι] : Type _ :=
  EuclideanSpace ℂ (ι → ZMod 2)

end Quantum
