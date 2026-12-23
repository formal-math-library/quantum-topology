import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The commutation form of Pauli operators up to phase

A Pauli operator acting on finitely many of the qubits indexed by `ι`, taken up to a phase, is
recorded by a finitely supported function `P : ι →₀ ZMod 2 × ZMod 2`: at the qubit `i` the pair
`(1, 0)` stands for `σˣ`, `(0, 1)` for `σᶻ`, `(1, 1)` for `σʸ` and `(0, 0)` for the identity.
Multiplication of operators becomes addition, and whether two operators commute or anticommute
is a bilinear form with values in `ZMod 2`.

## Main definitions

* `Quantum.pauliForm`: the commutation form.
-/

namespace Quantum

variable {ι : Type*}

/-- The commutation form of two finitely supported Pauli operators up to phase, each given by its
`x`-bit and `z`-bit at every qubit: the number, modulo 2, of qubits at which the two operators
carry anticommuting Pauli matrices. It is `1` exactly when the operators anticommute and `0`
exactly when they commute.

See more: haah-local-stabilizer-codes p.2
Convention: the pair at a qubit is (x-bit, z-bit): (1, 0) is σˣ, (0, 1) is σᶻ, (1, 1) is σʸ and (0, 0) the identity. -/
def pauliForm (P Q : ι →₀ ZMod 2 × ZMod 2) : ZMod 2 :=
  P.sum fun i a => a.1 * (Q i).2 + a.2 * (Q i).1

end Quantum
