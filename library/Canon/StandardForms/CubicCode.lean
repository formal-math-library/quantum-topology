import Canon.Quantum.CubicCode.Lattice

/-!
# Pauli operators of infinite support against the cubic code

On `ℤ³` a Pauli operator that may act on infinitely many qubits is, up to phase, a choice of a
pair of bits at every qubit. As the generators of the cubic code act on finitely many qubits,
whether such an operator anticommutes with a given generator is still a finite sum.

## Main definitions

* `StandardForms.CubicCode.PauliVector`: Pauli operators up to phase, of any support.
* `StandardForms.CubicCode.CommutesWithStabilizer`: the operator commutes with every generator.
-/

namespace StandardForms

namespace CubicCode

open Quantum Quantum.CubicCode

/-- A Pauli operator on the qubits indexed by `ι`, taken up to phase and possibly of infinite
support, as a binary symplectic vector: an x-bit and a z-bit at every qubit, `(1, 0)` for `σˣ`,
`(0, 1)` for `σᶻ`, `(1, 1)` for `σʸ` and `(0, 0)` for the identity. The product of two operators
is the sum of their vectors, and the zero vector is the identity up to phase.

See more: haah-local-stabilizer-codes p.2 ; haah-local-stabilizer-codes p.3
Convention: the pair at a qubit is (x-bit, z-bit), as for `Quantum.pauliForm`, whose finitely supported vectors are the operators of finite support; nothing is asked of the support. -/
abbrev PauliVector (ι : Type*) : Type _ :=
  ι → ZMod 2 × ZMod 2

/-- The Pauli operator `l` on `ℤ³`, taken up to phase and possibly of infinite support, commutes
with the stabilizer group of the cubic code: it commutes with each of the generators `A_v` and
`B_v`. As a generator has finite support, the number modulo 2 of the qubits at which the two
carry anticommuting Pauli matrices is a finite sum, and it is required to be `0`.

See more: haah-local-stabilizer-codes p.3 ; haah-local-stabilizer-codes p.2 ; haah-local-stabilizer-codes p.4
Convention: an operator is a `PauliVector`, pairs (x-bit, z-bit) as for `Quantum.pauliForm`, with no condition on its support; commuting with the group means commuting with each generator, which is the same as commuting with every element of the group. -/
def CommutesWithStabilizer (l : PauliVector (Qubit ℤ)) : Prop :=
  ∀ t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ),
    ((generator t).sum fun q a => a.1 * (l q).2 + a.2 * (l q).1) = 0

end CubicCode

end StandardForms
