import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.ZMod.Basic

/-!
# Products of Pauli operators on a register of qubits

In a register of qubits indexed by `ι`, with Hilbert space `EuclideanSpace ℂ (ι → ZMod 2)`, the
Pauli operators `σˣ` on different qubits commute, and so do the operators `σᶻ`. A function
`c : ι → ZMod 2` therefore defines the product `X(c)` of the `σˣ` over the qubits `i` with
`c i = 1`, and the product `Z(c)` of the `σᶻ` over the same qubits. Since the operators square to
the identity, a product in which a qubit occurs several times depends only on the parities.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product `X(c)` of the Pauli operators `σˣ` over the qubits `i` with `c i = 1`, in a
register of qubits indexed by `ι`: it sends the basis vector of a bit string `y` to the basis
vector of `y + c`, flipping the bits at which `c` is `1`. Its matrix in the basis of bit strings
has the entry `1` at `(x, y)` when `x = y + c` and `0` elsewhere.

See more: standard textbooks -/
noncomputable def pauliXString (c : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ι → ZMod 2 => if x = y + c then 1 else 0)

/-- The product `Z(c)` of the Pauli operators `σᶻ` over the qubits `i` with `c i = 1`, in a
register of qubits indexed by `ι`: it is diagonal in the basis of bit strings, with eigenvalue `1`
on the bit strings `x` that have an even number of bits `1` among the qubits where `c` is `1`, and
`-1` on the others: the sign is given by the dot product of `c` and `x` modulo 2.

See more: standard textbooks -/
noncomputable def pauliZString (c : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : ι → ZMod 2 => if c ⬝ᵥ x = 0 then 1 else -1)

end Quantum
