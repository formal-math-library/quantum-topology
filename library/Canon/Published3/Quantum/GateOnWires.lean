/-
A gate applied to chosen wires of a register of qubits.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Gates on chosen wires

The states of a register of qubits indexed by `ι` have the basis of bit strings `x : ι → Bool`, and
an operator on the register is a matrix indexed by bit strings.

## Main definition

* `Published3.Quantum.gateOnWires w g`: the matrix `g` applied to the wires `w j` of a register.
-/

namespace Published3.Quantum

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The operator on a register of qubits that applies the matrix `g` to the **wires** `w j`, the
`j`-th qubit of `g` being the wire `w j`, and leaves the other wires alone.  The wires need not be
next to each other, nor in their order in the register.  The entry at the bit strings `x`, `y` is
that of `g` at the strings read off on the wires when `x` and `y` agree on all the other wires, and
zero otherwise.

See more: standard notion (a gate applied to chosen qubits in the quantum circuit model)
Convention: the wires of the register and of the gate are indexed by any finite types; the wires to which the gate is applied are different. -/
def gateOnWires (w : κ ↪ ι) (g : Matrix (κ → Bool) (κ → Bool) ℂ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun x y =>
    if ∀ i, (∀ j, w j ≠ i) → x i = y i then g (fun j => x (w j)) fun j => y (w j) else 0

end Published3.Quantum
