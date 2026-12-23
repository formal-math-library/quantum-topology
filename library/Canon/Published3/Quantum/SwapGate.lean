import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The swap gate

## Main definition

* `Published3.swapGate R i j`: the matrix that exchanges the qubits `i` and `j` of a register.
-/

namespace Published3

/-- The **swap gate** on the qubits `i` and `j` of a register whose qubits are indexed by `ι`: the
permutation matrix, in the basis of bit strings, that exchanges the bits `i` and `j` and leaves the
others as they are. It sends the basis vector of a bit string `x` to that of the string with the two
bits exchanged. For two neighbouring qubits of a row it is the usual two-qubit gate, tensored with
the identity on the other qubits.

See more: standard textbooks
Convention: the entries `0` and `1` are taken in any semiring `R`, which is `ℂ` for a quantum register; for `i = j` it is the identity matrix. -/
def swapGate (R : Type*) [Zero R] [One R] {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix (ι → Bool) (ι → Bool) R :=
  Equiv.Perm.permMatrix R ((Equiv.swap i j).arrowCongr (Equiv.refl Bool))

end Published3
